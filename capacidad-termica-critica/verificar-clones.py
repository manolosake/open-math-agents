"""Clonador universal y proyecciones de peso por dos cálculos matriciales."""
from itertools import product
from math import comb, pi
import numpy as np


def eta(k, x):
    d=2**k
    sim=np.zeros((d, d))
    for i in range(d):
        for j in range(d):
            w=i.bit_count()
            if w==j.bit_count():
                sim[i,j]=1/comb(k,w)
    choi=np.zeros((2*d,2*d))
    for a,b in product(range(2),repeat=2):
        base=np.zeros((2,2))
        base[a,b]=1
        choi[a*d:(a+1)*d,b*d:(b+1)*d]=sim@np.kron(base,np.eye(d//2))@sim/(k+1)
    lam=(1+2*x)/(1+2/k)
    e=lam*choi+(1-lam)*np.eye(2*d)/(2*d)
    assert np.isclose(np.trace(e),1) and np.linalg.eigvalsh(e)[0]>0
    return e


def bloques(k, x):
    e=eta(k,x)
    d=2**(k-1)
    p=e.reshape(4,d,4,d)
    bs=[p[:,i,:,i] for i in range(d)]
    rho=sum(bs)
    phi=np.array([1,0,0,1])/np.sqrt(2)
    assert np.allclose(rho,(1-x)*np.eye(4)/6+(1+2*x)*np.outer(phi,phi)/3)
    d1=sum(bs[i] for i in range(d) if i & 1)
    h=np.diag(d1)/np.diag(rho)
    assert np.isclose(h[0]+h[3],h[1]+h[2])
    H=np.diag(h)
    for j in range(k-1):
        ds=sum(bs[i] for i in range(d) if i & (1<<j))
        assert np.allclose(ds,(H@rho+rho@H)/2)
    return bs,rho,h


def pot(a,n):
    out=np.ones((1,1),dtype=a.dtype)
    for _ in range(n):
        out=np.kron(out,a)
    return out


def proyectar(k,n,wa,wb):
    bs,rho,h=bloques(k,.10)
    sel=[]
    for word in product(range(4),repeat=n):
        if sum(i//2 for i in word)==wa and sum(i%2 for i in word)==wb:
            idx=0
            for i in word:
                idx=4*idx+i
            sel.append(idx)
    ix=np.ix_(sel,sel)
    # Producto de los bloques locales, sumando palabras de pesos exactos.
    directo=np.zeros((len(sel),len(sel)))
    for env in product(range(len(bs)),repeat=n):
        if all(sum(bool(e & (1<<j)) for e in env)==wb for j in range(k-1)):
            mat=np.ones((1,1))
            for i in env:
                mat=np.kron(mat,bs[i])
            directo+=mat[ix]
    # Integral exacta para el polinomio por cuadratura de Fourier discreta.
    fourier=np.zeros_like(directo,dtype=complex)
    for m in product(range(n+1),repeat=k-1):
        t=np.array(m)*2*pi/(n+1)
        sig=sum(np.exp(1j*sum(t[j]*((i>>j)&1) for j in range(k-1)))*b
                for i,b in enumerate(bs))
        fourier+=np.exp(-1j*wb*sum(t))*pot(sig,n)[ix]/(n+1)**(k-1)
    assert np.allclose(directo,fourier,atol=1e-13,rtol=1e-11)
    assert np.linalg.eigvalsh(directo)[0]>=-1e-14
    return np.trace(directo)


if __name__=='__main__':
    for k in (2,3,4,5):
        for x in (0,1/(4*k),1/(2*k)):
            bs,rho,h=bloques(k,x)
            # El residuo después de retirar la fase local debe ser de orden t².
            ts=np.arange(1,k)*.001
            def residuo(ts):
                a=sum(np.exp(1j*sum(ts[j]*((i>>j)&1) for j in range(k-1)))*b
                      for i,b in enumerate(bs))
                u=np.diag(np.exp(-1j*sum(ts)*h/2))
                aa=u@a@u
                return np.linalg.norm(aa/np.trace(aa)-rho)
            r1,r2=residuo(ts),residuo(ts/2)
            assert r1 < 4.02*r2 and r2 < .255*r1
    total=0
    for k,n in ((2,2),(2,3),(3,2),(3,3)):
        for wa,wb in product(range(n+1),repeat=2):
            assert proyectar(k,n,wa,wb)>0
            total+=1
    print('12 clones/parámetros y',total,'sectores. Identidades matriciales y proyecciones verificadas.')
