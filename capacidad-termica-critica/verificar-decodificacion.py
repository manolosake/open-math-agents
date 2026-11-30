"""Cuentas exactas de las ramas y del ejemplo de 255 pares. Python 3.10+."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import comb, log, prod
from random import Random

def par(a):
    return a.bit_count() % 2

def mapa(filas, v):
    res = 0
    for j, a in enumerate(filas):
        if (v >> j) & 1:
            res ^= a
    return res

def forma(filas, v):
    return sum(par(a & v) << j for j, a in enumerate(filas))

def dimensiones(filas):
    return len({mapa(filas,v) for v in range(1 << len(filas))}).bit_length()-1

def datos(n, generadores, x, r, y):
    """Pesos de las cuatro etiquetas del último par. Los primeros n−1 se leen en Z.
    Se usan generadores cuyas partes X en los pares leídos son independientes."""
    m = len(generadores)
    es_t = (1 << (n-1))-1
    ax = [a & es_t for a,b in generadores]
    bz = [b & es_t for a,b in generadores]
    axj = sum(((a >> (n-1)) & 1) << j for j,(a,b) in enumerate(generadores))
    bzj = sum(((b >> (n-1)) & 1) << j for j,(a,b) in enumerate(generadores))
    assert dimensiones(ax)==m
    for a,b in generadores:
        assert all(par((a & d) ^ (b & c)) == 0 for c,d in generadores)
    a0, err, flip = (1+x)/2, (1-x)/6, (1-x)/3
    theta = (1+2*x)/(2+x)
    pesos = [F(0)]*4
    brutos = [F(0)]*4
    for v in range(1<<m):
        bit = r ^ mapa(ax,v)
        bwt = bit.bit_count()
        pb = flip**bwt * (1-flip)**(n-1-bwt)
        for et in range(4):
            be,ze = et & 1, et >> 1
            log = et ^ (par(axj&v)+2*par(bzj&v))
            d = y ^ forma(bz,bit) ^ (bzj if be else 0) ^ (axj if ze else 0)
            # Transformada de Walsh de la ley de fase condicionada a los bits.
            fourier=F(0)
            for u in range(1<<m):
                s=mapa(ax,u)
                if (s & bit)==0:
                    fourier+=(-1)**par(u&d)*theta**s.bit_count()
            pesos[log]+=(a0 if et==0 else err)*pb*fourier/(1<<m)
            # Enumeración de las fases físicas antes de proyectar el síndrome.
            for phase in range(1<<(n-1)):
                if forma(ax,phase)==d:
                    zeros=(n-1)-(bit|phase).bit_count()
                    brutos[log]+=(a0 if et==0 else err)*a0**zeros*err**(n-1-zeros)
    assert pesos == brutos and min(pesos)>0
    return pesos

def test_fases():
    x=F(1,17)
    # (máscara X, máscara Z). El último bit corresponde al par de salida.
    examples=[(3,[(5,2)]),(4,[(9,2),(6,1)]),(5,[(17,6),(10,5)])]
    rng=Random(2941)
    for n in range(3,7):
        gs=[]
        while len(gs)<min(3,n-1):
            a,b=rng.randrange(1,1<<n),rng.randrange(1<<n)
            cand=gs+[(a,b)]
            if all(not par((a&v)^(b&u)) for u,v in gs) and dimensiones([u & ((1<<(n-1))-1) for u,v in cand])==len(cand):
                gs=cand
        examples.append((n,gs))
    count=0
    for n,gs in examples:
        for r,y in product(range(1<<(n-1)),range(1<<len(gs))):
            datos(n,gs,x,r,y)
            count+=1
    print(count,"transcripciones verificadas por transformada y enumeración exactas")

def prueba_pares(w,p):
    k=w//2
    total=sum(F(comb(w,j))*p**j*(1-p)**(w-j) for j in range(k+1,w+1))
    if w%2==0:
        total+=F(comb(w,k),2)*p**k*(1-p)**k
    return total

def simplex():
    x=F(1,100); r=(1-x)/3; alpha=(1+2*x)/3; lam=(1+2*x)/(2+x)
    R=set(range(1,32)); T=set(range(1,256))-R
    words={v:sum(par(v&i) for i in T) for v in range(1,256)}
    assert min(words.values())==112
    assert all([words[v] for v in words if par(v&j)].count(112)==128 for j in R)
    e=128*prueba_pares(112,r); eps=255*lam**112
    f=(1+x)/2-alpha*e-eps/(1-eps)
    assert e<F(1374,100000) and f>F(50032868,100000000)
    print("255 pares y x = 0,01: 31 salidas, cada fidelidad > 0,50032868")

def muestra_haar():
    for d in (2,4,8,16,64):
        for f in (F(1,d),F(1,d)+F(1,10*d),F(1,2),F(1)):
            b=(1-f)/(d*d-1)
            p=f+(2*d-1)*b
            n=f+(F(d,2)-1)*b
            assert 2*n-p == (d*f-1)/(d-1) and p<=1 and n<=p
    print("Identidad del filtro en subespacios comunes verificada")

def prueba_columnas_activas():
    """Deriva exactamente por dos vías la probabilidad de cada síndrome."""
    pruebas = 0
    x = F(1, 13)
    tau, dtau = (1-x)/(2+x), -3/(2+x)**2
    for columnas, fijos in [([1, 2, 3, 0, 1], {3}), ([1, 2, 4, 5, 3, 6], {0, 5}),
                            ([1, 2, 4, 8, 7, 11, 15], set())]:
        rango = dimensiones(columnas)
        n = len(columnas)
        for w in range(1 << rango):
            def valor(activos):
                elegidos = [a for i, a in enumerate(columnas) if i in activos]
                span = {mapa(elegidos, u) for u in range(1 << len(elegidos))}
                return F(int(w in span), len(span))
            prob, directa, retirando = F(0), F(0), F(0)
            for mascara in range(1 << n):
                activos = {i for i in range(n) if mascara & (1 << i)}
                if not fijos <= activos:
                    continue
                na, ni = len(activos-fijos), n-len(activos)
                peso = tau**na * (1-tau)**ni
                v = valor(activos)
                prob += peso * v
                directa += peso * v * dtau * (na/tau-ni/(1-tau))
                diferencias = [v-valor(activos-{i}) for i in activos-fijos]
                assert sum(abs(a) for a in diferencias) <= rango*v
                retirando += peso*(dtau/tau)*sum(diferencias)
            assert directa == retirando
            assert abs(directa) <= F(5,3)*rango*prob
            pruebas += 1
    print(pruebas, "síndromes con dos derivadas exactas y cota de rango")

def prueba_consultas_adaptativas():
    """Coteja todas las hojas de un árbol que puede cambiar de máscara o detenerse."""
    n = 5
    x = F(1, 20)
    tau = (1-x)/(2+x)
    def consulta(hist):
        if len(hist) == 0:
            return 0b10101
        if len(hist) == 1:
            return (0b10101, 0b01110)[hist[0]]
        if len(hist) == 2:
            return 0b11011 if hist[-1] else 0b00011
        if len(hist) == 3 and hist[-1]:
            return 0b10001
        return None

    def enumerar(d, q):
        ley = defaultdict(F)
        for fase in range(1 << n):
            prob = F(1)
            for i in range(n):
                uno = F(1,2) if d & (1 << i) else q/2
                prob *= uno if fase & (1 << i) else 1-uno
            hist = ()
            while (a := consulta(hist)) is not None:
                hist += (par(a & fase),)
            ley[hist] += prob
        return ley

    def simular(d, q):
        ley = defaultdict(F)
        sondeos = F(0)
        rango_medio = F(0)
        def caminar(hist, pivotes, inactivos, sondeados, prob):
            nonlocal sondeos, rango_medio
            a = consulta(hist)
            if a is None:
                ley[hist] += prob
                sondeos += prob*sondeados
                rango_medio += prob*dimensiones([consulta(hist[:j]) for j in range(len(hist))])
                return
            res, base = a, 0
            for pivote, fila, resultado in pivotes:
                if res & pivote:
                    res ^= fila
                    base ^= resultado
            def buscar(inactivos, sondeados, peso):
                candidatos = res & ~inactivos
                if not candidatos:
                    caminar(hist+(base,), pivotes, inactivos, sondeados, peso)
                    return
                pivote = candidatos & -candidatos
                cierto = bool(d & pivote)
                activar = F(1) if cierto else q
                coste = sondeados + int(not cierto)
                if not cierto:
                    buscar(inactivos|pivote, coste, peso*(1-activar))
                for resultado in (0, 1):
                    caminar(hist+(base^resultado,), pivotes+[(pivote,res,resultado)],
                            inactivos, coste, peso*activar/2)
            buscar(inactivos, sondeados, prob)
        caminar((), [], 0, 0, F(1))
        assert q*sondeos <= rango_medio
        return ley, sondeos, rango_medio

    hojas = 0
    for d in range(1 << n):
        real, sondeos, rango = simular(d, tau)
        sep, _, _ = simular(d, 1-tau)
        assert real == enumerar(d, tau) and sep == enumerar(d, 1-tau)
        kl = sum(float(p)*log(float(p/sep[h])) for h,p in real.items())
        paso = float(1-2*tau)*log(float((1-tau)/tau))
        assert kl <= float(sondeos)*paso+1e-12
        assert float(sondeos)*paso <= float(rango/tau)*paso+1e-12
        hojas += len(real)
    print(hojas, "hojas condicionadas: las leyes exactas coinciden para ambas fuentes")

if __name__=="__main__":
    test_fases()
    simplex()
    muestra_haar()
    prueba_columnas_activas()
    prueba_consultas_adaptativas()
