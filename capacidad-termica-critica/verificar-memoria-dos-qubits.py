"""Exact checks of Haar moments, branch contrasts and finite-state stopping."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def sphere(indices):
    counts = tuple(indices.count(i) for i in range(1,4))
    if any(c % 2 for c in counts):
        return Q(0)
    degree = sum(counts)
    if degree==0:
        return Q(1)
    if degree==2:
        return Q(1,3)
    assert degree==4
    return Q(1,5) if 4 in counts else Q(1,15)


def moment_matrix(a,b):
    # Bloch vectors (a,0,b),(-a,0,b), in coordinates 1,x,y,z.
    n=(Q(1),a,Q(0),b)
    m=(Q(1),-a,Q(0),b)
    return [[sum(n[k]*m[l]*sphere([i,j,k,l]) for k,l in product(range(4),repeat=2))
             for j in range(4)] for i in range(4)]


def check_haar():
    for h in [Q(i,30) for i in range(31)]:
        a=2*h/(1+h*h)
        b=(1-h*h)/(1+h*h)
        t=b*b-a*a
        G=moment_matrix(a,b)
        assert G[0][0]==1+t/3
        assert G[3][3]==Q(6+2*t,15)
        assert G[1][1]==Q(4+2*t,15)
        assert G[2][2]==Q(5+t,15)
        assert G[0][3]==2*b/3 and G[0][3]**2==Q(2,9)*(1+t)
        others={(i,j) for i,j in product(range(4),repeat=2) if i!=j}-{(0,3),(3,0)}
        assert all(G[i][j]==0 for i,j in others)
        det=(G[0][0]-Q(2,15))*(G[3][3]-Q(2,15))-G[0][3]**2
        assert det==Q(10*t*t-4*t+2,225)>0
    assert moment_matrix(Q(1),Q(0))[1][1] / 8 == Q(1,60)
    print("Momentos de Haar: 31 geometrías exactas y un caso de igualdad.")


BELL = (
    ((1,0),(0,1)),
    ((0,1),(1,0)),
    ((0,-1),(1,0)),
    ((1,0),(0,-1)),
)


def filtered(a,b,i,j):
    left,right=BELL[i],BELL[j]
    big=tuple(tuple(left[s//2][t//2]*right[s%2][t%2] for t in range(4)) for s in range(4))
    out=[[sum(Q(b[i][s]*big[s][t]*a[j][t],2) for s,t in product(range(4),repeat=2))
          for j in range(2)] for i in range(2)]
    p=sum(v*v for row in out for v in row)
    w=(out[0][0]+out[1][1])**2-p
    return p,w


def check_filters():
    rng=Random(82077)
    for k in range(90):
        A=[[rng.randrange(-2,3) for _ in range(4)] for _ in range(2)]
        B=[[rng.randrange(-2,3) for _ in range(4)] for _ in range(2)]
        if k==0:
            A=B=[[1,0,0,0],[0,0,1,0]]
        y=Q((1,20,65)[k%3],100)
        epsilon=y/(y+4*(1+y)*360)
        mem=[Q(1+y,2),Q(0),Q(0),Q(1-y,2)]
        diag=[Q(1,2),Q(0),Q(0),Q(1,2)]
        aux=[Q(1+epsilon,2),*[Q(1-epsilon,6)]*3]
        table=[[filtered(A,B,i,j) for j in range(4)] for i in range(4)]
        P=sum(table[i][j][0]*mem[i]*aux[j] for i,j in product(range(4),repeat=2))
        W=sum(table[i][j][1]*mem[i]*aux[j] for i,j in product(range(4),repeat=2))
        D=sum(table[i][j][1]*diag[i]*aux[j] for i,j in product(range(4),repeat=2))
        assert W-y*P <= (1-y*y)*D
        assert W-y*P <= 0
        if k==0:
            assert P>0 and W-y*P==0
    print("Filtros: 90 verificaciones racionales del contraste, incluida igualdad.")


def first_roots(forest,n):
    result=[]
    for i in range(n):
        seen=set()
        while i<n and i not in seen:
            seen.add(i)
            i=forest[i]
        if i<n:
            return None
        result.append(i)
    return result


def forest_weights(P):
    n=len(P)
    weights=[Q(),Q()]
    for edges in product(*[[j for j in range(n+2) if j!=i] for i in range(n)]):
        roots=first_roots(edges,n)
        if roots is None:
            continue
        p=Q(1)
        for i,j in enumerate(edges):
            p*=P[i][j]
        weights[roots[0]-n]+=p
    assert sum(weights)>0
    return weights


def solve(P):
    n=len(P)
    A=[[Q(i==j)-P[i][j] for j in range(n)]+[P[i][n]] for i in range(n)]
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i])
        A[i],A[j]=A[j],A[i]
        q=A[i][i]
        A[i]=[x/q for x in A[i]]
        for j in range(n):
            if j!=i:
                q=A[j][i]
                A[j]=[a-q*b for a,b in zip(A[j],A[i])]
    return A[0][-1]


def check_absorption():
    random=Random(506307)
    for n in range(1,6):
        for _ in range(9):
            kernels=[]
            for _ in range(2):
                rows=[[random.randrange(1,8) for _ in range(n+2)] for _ in range(n)]
                kernels.append([[Q(r,sum(row)) for r in row] for row in rows])
            x=Q(1,n+3)
            P0=[[(a+b)/2 for a,b in zip(c,d)] for c,d in zip(*kernels)]
            P1=[[(a*(1-x)+b*(1+x))/2 for a,b in zip(c,d)] for c,d in zip(*kernels)]
            v0=forest_weights(P0)
            v1=forest_weights(P1)
            assert v0[0]/sum(v0)==solve(P0)
            assert v1[0]/sum(v1)==solve(P1)
            assert v1[0]*v0[1]<=v1[1]*v0[0]*((1+x)/(1-x))**n
    print("Absorción: 45 cadenas y sus referencias, bosques contra eliminación exacta.")


def check_matching():
    for n in range(1,13):
        d=2**n
        f=Q(7,12)**n
        noise=(1-f)/(d*d-1)
        success=f+(2*d-1)*noise
        numerator=f+(Q(d,2)-1)*noise
        assert 0<numerator<=success<=1
        assert numerator- Q(1,2)*success == Q(1,2)*(d*f-1)/(d-1)
    print("Proyección por coincidencia: 12 bloques binarios.")


if __name__=="__main__":
    check_haar()
    check_filters()
    check_absorption()
    check_matching()
