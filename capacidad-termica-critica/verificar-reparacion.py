"""Comparación gaussiana en presencia de datos clásicos y reparación separable."""
import numpy as np
from math import log


def omega(m):
    return np.kron(np.eye(m),np.array([[0,1],[-1,0]]))


def raiz(a):
    w,u=np.linalg.eigh((a+a.conj().T)/2)
    return (u*np.sqrt(np.maximum(w,0)))@u.conj().T


def minimo(a):
    return np.linalg.eigvalsh((a+a.conj().T)/2)[0]


def diagonal(a,b):
    out=np.zeros((len(a)+len(b),len(a)+len(b)),dtype=complex)
    out[:len(a),:len(a)]=a
    out[len(a):,len(a):]=b
    return out


def hermitiana_reparada(v, extra, h):
    # extra es definida positiva en esta comprobación. El manuscrito trata
    # también núcleos mediante límite. Calculamos un proyector real de rango bajo.
    b=raiz(extra)
    bi=np.linalg.inv(b)
    w,u=np.linalg.eigh(bi@(h-v)@bi)
    pos=u[:,w>2e-10]
    real=np.column_stack((pos.real,pos.imag))
    if not real.size:
        return np.zeros_like(v),0
    q,s,_=np.linalg.svd(real,full_matrices=False)
    q=q[:,s>1e-9]
    return b@q@q.T@b,len(q.T)


def posterior(rng,n,r,t):
    h=rng.normal(size=(n+3,n))
    noise=np.diag(rng.uniform(.2,3,n+3))
    l=rng.normal(size=(r,n))
    q=h.T@np.linalg.solve(noise,h)
    p=lambda s: np.linalg.inv(np.eye(n)/s+q)
    c=l@p(t)@l.T
    a=l@p(1)@l.T
    assert minimo(c-t*a)>-2e-10 and minimo(a-c)>-2e-10
    # Condicionamiento por Schur, etiquetado de la misma trayectoria.
    for s in (t,1):
        direct=s*np.eye(n)-s*s*h.T@np.linalg.solve(noise+s*h@h.T,h)
        assert np.allclose(direct,p(s),atol=2e-11)
    return 1


def ejemplo(rng,ma,mb,t,rep):
    m=ma+mb
    # Estado puro base con pares comprimidos entre ambos laboratorios.
    v=np.eye(2*m)/2
    for j in range(min(ma,mb)):
        squeeze=rng.uniform(.12,1.25)
        a=slice(2*j,2*j+2)
        b=slice(2*(ma+j),2*(ma+j)+2)
        v[a,a]=v[b,b]=np.eye(2)*np.cosh(2*squeeze)/2
        v[a,b]=v[b,a]=np.diag([1.,-1.])*np.sinh(2*squeeze)/2
    assert minimo(v-1j*omega(m)/2)>-1e-10
    w,u=np.linalg.eigh(np.eye(2*m)/2-v)
    r0=(u*np.maximum(w,0))@u.T
    # Una perturbación pequeña rompe las simetrías sin perder separabilidad.
    e=rng.normal(size=(2*m,2*m))
    r0+=(.00005/(4*m))*(np.eye(2*m)+e@e.T)
    c0=raiz(r0)
    orient,_=np.linalg.qr(rng.normal(size=(2*m,2*m)))
    ratios=rng.uniform(t,(t+1)/2,size=2*m)
    r=c0@(orient*ratios)@orient.T@c0
    actual=v+r
    target=diagonal(1j*omega(ma)/2,np.eye(2*mb)/2)
    extra,k=hermitiana_reparada(actual,r0-r,target)
    assert k<=2*mb
    assert minimo(extra)>-2e-10 and minimo(r0-r-extra)>-2e-10
    assert minimo(actual+extra-target)>-2e-9
    assert minimo(r-t/(1-t)*extra)>-2e-9
    # Extraemos un testigo separable real por el complemento de Schur.
    size=2*ma
    u=actual+extra
    ab=u[:size,size:]
    bb=u[size:,size:]-np.eye(2*mb)/2
    witness=u[:size,:size]-ab@np.linalg.pinv(bb,hermitian=True)@ab.T
    assert minimo(witness-1j*omega(ma)/2)>-5e-8
    # Divergencia clásica del comparador, ambos en la misma orientación.
    ratio=np.linalg.solve(r+extra,r)
    div=(np.trace(ratio)-len(r)-np.linalg.slogdet(ratio)[1])/2
    assert -1e-9<=div<=mb*(t-1-log(t))+1e-8
    return k


if __name__=='__main__':
    rng=np.random.default_rng(20261129)
    num=sum(posterior(rng,n,r,t) for n in (3,8,17) for r in (2,4,6)
            for t in (.65,.9,.97))
    ncases=0
    nonzero=0
    for ma,mb in ((1,1),(3,1),(6,1),(3,2),(5,3)):
        for t in (.5,.85,.95):
            for j in range(4):
                nonzero+=int(ejemplo(rng,ma,mb,t,j)>0)
                ncases+=1
    print(num,'comparaciones de posteriores por dos fórmulas.')
    print(ncases,'reparaciones; rango positivo en',nonzero,'casos.')
