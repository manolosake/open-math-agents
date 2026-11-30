"""Control matricial independiente de las ramas de espín del canal real."""
from math import comb, sqrt
from itertools import combinations
import numpy as np

I = np.eye(2)
axes=(np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]))


def tens(mats):
    a=np.ones((1,1))
    for m in mats:
        a=np.kron(a,m)
    return a


def spin(n):
    dim=2**n
    c=3*n*np.eye(dim,dtype=complex)/4
    for i,j in combinations(range(n),2):
        for op in axes:
            ops=[I]*n
            ops[i]=ops[j]=op
            c+=tens(ops)/2
    return np.linalg.eigh(c)


def real_channel(n,x):
    ref=n+1
    dim=2**n
    c=np.zeros((ref,dim),dtype=complex)
    for index in range(dim):
        w=index.bit_count()
        c[w,index]=1/sqrt(ref*comb(n,w))
    psi=c.ravel()
    rho=np.outer(psi,psi.conj())
    for i in range(n):
        out=(1+x)*rho/2
        for op in axes:
            ops=[I]*n
            ops[i]=op
            u=np.kron(np.eye(ref),tens(ops))
            out+=(1-x)/6*(u@rho@u.conj().T)
        rho=out
    return rho.reshape(ref,dim,ref,dim)


def compare():
    good=other=0
    negative=0
    for n in (1,2,3,4,5):
        ref=n+1
        spectrum,basis=spin(n)
        for x in (0,.08,.24):
            a=(2+x)/3
            q=(1-x)/3
            rho=real_channel(n,x)
            for l in range(n//2+1):
                j=n/2-l
                v=basis[:,np.isclose(spectrum,j*(j+1))]
                block=np.einsum('iu,risj,jv->rusv',v.conj(),rho,v,optimize=True)
                d=ref*v.shape[1]
                observed=np.trace(block.reshape(d,d)).real
                mult=comb(n,l)-(comb(n,l-1) if l else 0)
                expected=mult*sum(a**(n-k)*q**k for k in range(l,n-l+1))
                assert abs(observed-expected)<2e-13
                eig=np.linalg.eigvalsh(block.transpose(2,1,0,3).reshape(d,d))
                if 4*j<=n:
                    assert min(eig)>-1e-13
                    good+=1
                else:
                    other+=1
                    negative+=int(min(eig)<-1e-10)
    assert negative>0
    return good,other,negative


if __name__=='__main__':
    g,o,h=compare()
    print(g,'ramas separables previstas con transpuesta positiva;',o,
          'ramas restantes,',h,'con transpuesta negativa.')
