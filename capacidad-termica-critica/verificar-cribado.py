"""Cribados con selección adaptativa. Cotejo de la cota de divergencia en qubits."""
from fractions import Fraction as F
from itertools import product
from math import prod,log

def probar(x,n,m):
    # Los dos sitios vecinos pueden usar lecturas de distinta calidad según
    # los signos anteriores. Dada la transcripción el núcleo sigue siendo producto.
    informes=list(product(range(2),repeat=n))
    total,rel,mayorante=0.,0.,0.
    for b in informes:
        post=[];p_hist=F(1)
        for i,bit in enumerate(b):
            tasa=F(1,6) if i and b[i-1] else F(1,3)
            def kernel(s):
                return 1-tasa if s==bit else tasa
            a=[(1+x*(2*s-1))*kernel(s)/2 for s in (0,1)]
            d=[kernel(s)/2 for s in (0,1)]
            p_hist*=sum(a)
            post.append(([y/sum(a) for y in a],[y/sum(d) for y in d]))
        dvals=[sum(float(t)*log(t/q) for t,q in zip(P,Q)) for P,Q in post]
        elegidos=sorted(range(n),key=dvals.__getitem__,reverse=True)[:m]
        total+=float(p_hist)
        rel+=float(p_hist)*sum(dvals[i] for i in elegidos)
        for i in elegidos:
            P,_=post[i]
            inv=[1/(1+x*(2*s-1)) for s in (0,1)]
            mayorante+=float(p_hist)*sum(float(t)*(float(y)-1-log(y)) for t,y in zip(P,inv))
    assert abs(total-1)<1e-12 and rel<=mayorante+1e-13 and mayorante<=4*m*float(x*x)
    return rel
for n,x,m in product((2,4,6),(F(1,2),F(1,8),F(1,32)),(1,2)):
    probar(x,n,m)
print("18 cribados adaptativos cotejados con los posteriores exactos y su divergencia.")
