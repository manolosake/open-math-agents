"""Formas cuadráticas gaussianas y el cociente del filtro para dos palabras. Usa NumPy."""
import itertools
import math
import numpy as np

def gram(words, theta):
    dif=words[:,None,:]-words[None,:,:]
    return np.exp(-theta*np.sum(dif*dif,axis=-1)/2)

def verify_gram():
    checked=0
    for n in range(1,8):
        words=np.array(list(itertools.product((0,1),repeat=n)),dtype=float)
        for size in sorted({1, min(len(words),2),min(len(words),5),min(len(words),9)}):
            rng=np.random.default_rng(731*n+size)
            for _ in range(12):
                w=words[rng.choice(len(words),size,replace=False)]
                w=w*rng.uniform(.25,2.2,size=(1,n))
                rank=np.linalg.matrix_rank(w-w[0],tol=1e-11)
                for t in (.74,.93,.999,.999999):
                    g=gram(w,t);g0=gram(w,1/t)
                    lo=2**(-31*size*(1-t*t))
                    hi=t**(-rank)
                    assert np.linalg.eigvalsh(g-lo*g0)[0]>=-1e-10
                    assert np.linalg.eigvalsh(hi*g0-g)[0]>=-1e-10
                    checked+=1
    print("Parejas de matrices Gram comprobadas",checked)

def verify_pair():
    count=0
    for t in (.71,.74,.85,.9,.97,.999):
        for j in range(1,340):
            L=j/47
            l=math.exp(-L*L/(2*t));c=math.exp(-t*L*L/2)
            M=(1+c)/(1+l)
            m=-math.expm1(-t*L*L/2)/(-math.expm1(-L*L/(2*t)))
            assert (M-m)/(M+m)<=(1-t*t)/(1+t*t)+1e-12
            count+=1
    print("Cotas numéricas de dos palabras",count)
if __name__=="__main__":
    verify_gram()
    verify_pair()
