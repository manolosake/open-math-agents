"""Controles independientes del proceso de lotes y de la compresión simpléctica."""
from fractions import Fraction as F
from functools import lru_cache
import sys

def verificar_lotes():
    # R es un registro de entrada, H uno que aún debe emparejarse. Una hoja
    # es una salida terminal. Los pesos son exponenciales de los potenciales.
    # Se conserva la esperanza de su producto aun si cambia el orden de trabajo.
    for vr,vh,vl in [(F(9,8),F(5,4),F(2)),(F(7,8),F(4,5),F(1,2))]:
        # Dos R dan H o una hoja; dos H dan una hoja o un descarte.
        a = (vr**2-vl)/(vh-vl)
        b = (vh**2-1)/(vl-1)
        assert 0 <= a <= 1 and 0 <= b <= 1
        for prioridad in (0,1,2):
            @lru_cache(None)
            def futuro(r,h,l):
                if h>=2 and (r<2 or prioridad==1 or (prioridad==2 and (r+l)%3==0)):
                    return b*futuro(r,h-2,l+1)+(1-b)*futuro(r,h-2,l)
                if r>=2:
                    return a*futuro(r-2,h+1,l)+(1-a)*futuro(r-2,h,l+1)
                return vr**r*vh**h*vl**l
            for r in range(34):
                assert futuro(r,0,0) == vr**r
    print("204 leyes finales de lotes cotejadas exactamente con la identidad exponencial")

def sp(a,b,n):
    mask = (1<<n)-1
    return (((a & mask)&(b>>n)) ^ ((b & mask)&(a>>n))).bit_count()%2

def espacios(n,m):
    todos={frozenset({0})}
    for _ in range(m):
        nuevos=set()
        for s in todos:
            for v in range(1,4**n):
                if v in s or any(sp(v,w,n) for w in s):continue
                nuevos.add(frozenset(set(s)|{v^w for w in s}))
        todos=nuevos
    return todos

def fuente(n,x):
    mask=(1<<n)-1
    p=[]
    for e in range(4**n):
        w=((e&mask)|(e>>n)).bit_count()
        p.append(((1+x)/2)**(n-w)*((1-x)/6)**w)
    return p

def cotejar_hash():
    cuenta=0
    for n,m in ((2,0),(2,1),(2,2),(3,2),(3,3)):
        estados=4**n
        codigos=espacios(n,m)
        p=fuente(n,F(1,20))
        ajenos=[sum(e in s for s in codigos) for e in range(1,estados)]
        assert len(set(ajenos))==1
        assert F(ajenos[0],len(codigos))==F(2**m-1,estados-1)
        K=estados//2**m
        pesado={e for e in range(estados) if p[e] > F(1,K)}
        # Segundo momento exacto del hash de la subdistribución ligera.
        lig=[F(0) if i in pesado else v for i,v in enumerate(p)]
        mtot,msq=sum(lig),sum(v*v for v in lig)
        pred=msq+F(2**m-1,estados-1)*(mtot**2-msq)-mtot**2/K
        suma=F(0)
        for s in codigos:
            ids=[min(e^z for z in s) for e in range(estados)]
            bins=set(ids)
            assert len(bins)==K
            val={h:F(0) for h in bins}
            actual={h:F(0) for h in bins}
            for i,h in enumerate(ids):
                val[h]+=lig[i]
                actual[h]+=p[i]
            suma+=sum((v-mtot/K)**2 for v in val.values())
            tv=sum(abs(v-F(1,K)) for v in actual.values())/2
            assert tv >= sum(p[e] for e in pesado)-F(len(pesado),K)
            cuenta+=1
        assert suma/len(codigos)==pred
    print(cuenta,"subespacios: colisiones, segundo momento y cota de masa pesada")

def cotejar_marginal():
    """Matrices complejas de tres pares. Se lee el sitio cero, se traza el uno
    y se conserva el dos; T por sí solo no distingue todas las traslaciones."""
    import numpy as np
    from itertools import product
    I=np.eye(2); X=np.array([[0.,1.],[1.,0.]])
    Z=np.diag([1.,-1.]); Y=1j*X@Z
    def pauli(e):
        mat=np.ones((1,1))
        for i in (2,1,0):
            letter=((e>>i)&1)+2*((e>>(i+3))&1)
            mat=np.kron(mat,(I,X,Z,Y)[letter])
        return mat
    def bell(e):
        a,b=e%8,e//8
        v=np.zeros(64)
        for i in range(8):
            v[8*i+(i^a)]=(-1)**((b&i).bit_count()%2)/np.sqrt(8)
        return v
    small=np.zeros((4,4))
    for a,b in product(range(2),repeat=2):
        small[a,a+2*b]=2**-.5
        small[2+(1^a),a+2*b]=(-1)**b*2**-.5
    p=fuente(3,F(1,17))
    rho=sum(float(m)*np.outer(bell(e),bell(e)) for e,m in enumerate(p))
    cuenta=0
    for gen in ((5,16),(37,2),(9,6,48)):
        assert all(not sp(g,h,3) for g in gen for h in gen)
        masks=[0]
        for v in gen:
            masks += [v^z for z in masks]
        assert len({(v&1,(v>>1)&1,(v>>4)&1) for v in masks})==len(masks)
        M=1<<len(gen)
        pred=np.zeros((M,2,4))
        for e,mass in enumerate(p):
            y=sum(sp(e,v,3)<<j for j,v in enumerate(gen))
            for v in masks:
                err=e^v
                pred[y,err&1,((err>>2)&1)+2*((err>>5)&1)]+=float(mass)/M
        projectors=[]
        for a in range(M):
            A=np.eye(8,dtype=complex)
            for j,g in enumerate(gen):
                A=A@((np.eye(8)+(-1)**((a>>j)&1)*pauli(g))/2)
            projectors.append(A)
        for a,b,oA,oB in product(range(M),range(M),range(2),range(2)):
            MA=projectors[a].conjugate()[oA::2]
            MB=projectors[b][oB::2]
            V=np.kron(MA,MB)
            out=(V@rho@V.conjugate().T).reshape(2,2,2,2,2,2,2,2)
            # Orden local superviviente, trazado. Las dos trazas eliminan los dos U.
            marginal=np.einsum("aibjcidj->abcd",out).reshape(4,4)
            expected=np.diag(pred[a^b,oA^oB]/(M*2))
            assert np.max(np.abs(small.T@marginal@small-expected))<1e-12
            cuenta+=1
    print(cuenta,"marginales con banderas contrastadas mediante proyectores en Hilbert")

def cotejar_reduccion_de_rama():
    """Compara la inversión de Fourier truncada con los protocolos físicos
    de una comprobación, sumando por separado la masa original de cada error."""
    from itertools import product
    assert sum(sp(g,h,1) for g,h in product(range(4), repeat=2)) == 6
    assert 2**3 * 5**5 < 8**5
    assert 2**8 * 19**25 < 25**25
    n, T = 3, 3  # T es la máscara de los dos sitios leídos.
    x = F(1,61)
    beta, lam = (1-x)/3, (1+2*x)/(2+x)
    p = fuente(n,x)
    un_par = fuente(1,x)
    def local(e):
        return ((e>>2)&1) + 2*((e>>5)&1)
    cuenta = 0
    # Selección determinista de códigos con X_T inyectivo.
    codigos = sorted(tuple(sorted(s)) for s in espacios(n,2)
                     if len({g & T for g in s}) == 4)
    for codigo in codigos[::7]:
        for h in codigo[1:]:
            v0 = next(z for z in codigo if z not in (0,h))
            for o,y in product(range(4),range(2)):
                pred = [F(0)]*4
                directa = [F(0)]*4
                for v in codigo:
                    d = o^(v&T)
                    prob_d = beta**d.bit_count()*(1-beta)**(2-d.bit_count())
                    for ej,prob_ej in enumerate(un_par):
                        signo = y ^ (((h>>n)&d).bit_count()%2) ^ sp(local(h),ej,1)
                        chi = F(0) if d & h & T else (-1)**signo * lam**(h&T).bit_count()
                        pred[ej^local(v)] += prob_ej*prob_d*(1+chi)/2
                # Para cada clase, ejecutar de cero la medición única h;
                # sólo al final trasladar la etiqueta del superviviente.
                for rep in (0,v0):
                    obs = o^(rep&T)
                    for e,masa in enumerate(p):
                        if sp(e,h,n) != y:
                            continue
                        for mascara in (0,h):
                            if ((e^mascara)&T) == obs:
                                directa[local(e^mascara)^local(rep)] += masa
                assert pred == directa
                cuenta += 1
    print(cuenta,"pesos de ramas y filtros de una comprobación por enumeración racional")

if __name__=="__main__":
    verificar_lotes()
    cotejar_hash()
    cotejar_reduccion_de_rama()
    if "--hilbert" in sys.argv:
        cotejar_marginal()

