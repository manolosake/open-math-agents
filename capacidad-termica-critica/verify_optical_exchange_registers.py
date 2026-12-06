"""Check projections of independent optical number sectors onto one symmetric register."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod, sqrt
import numpy as np


@lru_cache(None)
def numbers(d, m):
    if d==1:
        return [(m,)]
    return [(i,)+tail for i in range(m+1) for tail in numbers(d-1,m-i)]


def generators(d, m):
    basis = numbers(d,m)
    index = {x:i for i,x in enumerate(basis)}
    out = np.zeros((d,d,len(basis),len(basis)))
    for v,state in enumerate(basis):
        for j,count in enumerate(state):
            if not count:
                continue
            for i in range(d):
                target = list(state)
                target[j]-=1
                coefficient = sqrt(count*(target[i]+1))
                target[i]+=1
                out[i,j,index[tuple(target)],v]=coefficient
    return out


def exchange(d,m,transpose=False):
    # Before the partial transpose these blocks are the particle swaps.
    ops=generators(d,m)
    return np.block([[(ops[i,j] if transpose else ops[j,i]) for j in range(d)]
                     for i in range(d)])


def hodge(d):
    wedge = np.zeros((d**(d-1),d))
    for perm in permutations(range(d)):
        v=perm[0]
        row=sum(x*d**(d-2-i) for i,x in enumerate(perm[1:]))
        sign=sum(perm[i]>perm[j] for j in range(d) for i in range(j))
        wedge[row,v]=(-1)**sign/sqrt(factorial(d-1))
    return wedge


def multinomial(row):
    return factorial(sum(row))//prod(factorial(i) for i in row)


def merge_slots(d, groups):
    full=numbers(d,sum(groups))
    lookup={v:i for i,v in enumerate(full)}
    per_group=[numbers(d,b) for b in groups]
    merge=np.zeros((prod(map(len,per_group)),len(full)))
    for i,rows in enumerate(product(*per_group)):
        total=tuple(map(sum,zip(*rows)))
        merge[i,lookup[total]]=sqrt(prod(map(multinomial,rows))/multinomial(total))
    return merge


def optical_test(d, photons, coefficients):
    m=sum(photons)
    ds=[len(numbers(d,b)) for b in photons]
    wedge=hodge(d)
    merge=merge_slots(d,photons)
    embedding=np.kron(wedge,merge)
    shape=(d,)*len(photons)+tuple(ds)+(embedding.shape[1],)
    state=embedding.reshape(shape)
    for i,(b,z) in enumerate(zip(photons,coefficients)):
        first=np.moveaxis(state,(i,len(photons)+i),(0,1))
        matrix=np.eye(d*ds[i])+z*exchange(d,b,transpose=True)
        updated=(matrix@first.reshape(d*ds[i],-1)).reshape(first.shape)
        state=np.moveaxis(updated,(0,1),(i,len(photons)+i))
    reduced=embedding.T@state.reshape(embedding.shape)
    eye=np.eye(reduced.shape[0])
    mean=sum(v*b for v,b in zip(coefficients,photons))/m
    g=exchange(d,m)
    expected=eye+mean*(m*eye-g)/(d-1)
    np.testing.assert_allclose(reduced,expected,rtol=0,atol=2e-12)
    np.testing.assert_allclose(np.trace(reduced),len(numbers(d,m))*(d+mean*m))
    f=np.trace(reduced@g)/(m*np.trace(reduced))
    np.testing.assert_allclose(f,(1-mean)/(d+mean*m),atol=5e-14)


def geometry_test(d,m,c):
    # The target marginal swap expectation is -c/m.
    f=-c/m
    h=(1-d*f)/(m+d-1-m*f)
    dm=len(numbers(d,m))
    pt=np.eye(d*dm)-h*exchange(d,m,transpose=True)
    eig=np.linalg.eigvalsh(pt)
    rank=len(numbers(d,m-1))
    np.testing.assert_allclose(eig[:rank],1-h*(m+d-1),atol=3e-13)
    np.testing.assert_allclose(eig[rank:],1,atol=3e-13)
    basis=numbers(d,m)
    c0=basis.index((m,)+(0,)*(d-1))
    c1=basis.index((m-1,1)+(0,)*(d-2))
    rows=[c0,dm+c0,c1,dm+c1]
    block=pt[np.ix_(rows,rows)].reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
    expected=np.array([[1-m*h,0,0,0],[0,1,-sqrt(m)*h,0],
                       [0,-sqrt(m)*h,1-(m-1)*h,0],[0,0,0,1-h]])
    np.testing.assert_allclose(block,expected,atol=3e-13)
    criterion=(m+1)*h>1+1e-10
    assert criterion == (c/m>(d-2)/(d+(d-1)*m)+1e-10)


def exact_thresholds():
    count=0
    for d in range(2,9):
        for m in range(1,38):
            for z in (Q(1),Q(101,100),Q(d-1),Q(2*d-1,2)):
                f=(1-z)/(d+z*m)
                assert (-f>Q(d-2,d+(d-1)*m))==(z>d-1)
                assert -1<=m*f<=0
                count+=1
    return count


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    sectors=[(2,(3,)),(3,(1,1)),(3,(1,2)),(3,(2,2)),(4,(1,1,1))]
    for d,b in sectors:
        for offset in (0.,.02,1.5):
            optical_test(d,b,[1+offset*(i+1) for i in range(d-1)])
    tests=0
    for d,m in ((2,2),(2,9),(3,1),(3,2),(3,4),(3,9),(4,3),(4,5)):
        for c in (.02,.4,.8,1.):
            geometry_test(d,m,c)
            tests+=1
    print(f"{3*len(sectors)} optical projections, {tests} exchange matrices and {exact_thresholds()} exact thresholds passed.")
