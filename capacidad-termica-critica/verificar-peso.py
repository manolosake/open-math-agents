"""Momentos de Dicke, pilotos ruidosos y errores dispersos. Biblioteca estándar."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, sqrt


def elegir(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def dicke(n, k, nx, ny):
    w = nx+ny
    if w > n or w % 2 or ny % 2:
        return F(0)
    signos = sum((-1)**j * elegir(ny, j)*elegir(nx, w//2-j)
                 for j in range(ny+1))
    return F((-1)**(ny//2)*elegir(n-w, k-w//2)*signos, comb(n, k))


def directo(n, k, nx, ny):
    w = nx+ny
    if w > n or ny % 2:
        return F(0)
    flip = (1 << w)-1
    ys = (1 << ny)-1
    s = 0
    for b in range(1 << n):
        if bin(b).count('1') == k and bin(b ^ flip).count('1') == k:
            s += (-1)**(bin(b & ys).count('1')+ny//2)
    return F(s, comb(n, k))


def piloto(n, k, ejes, signos, alpha, adicional=''):
    m = len(signos)
    v = F(0)
    for mask in range(1 << m):
        nx, ny, producto = int(adicional=='X'), int(adicional=='Y'), 1
        for i, e in enumerate(ejes):
            if mask & (1 << i):
                nx += int(e=='X')
                ny += int(e=='Y')
                producto *= signos[i]*alpha
        v += producto*dicke(n, k, nx, ny)
    return v/2**m


def estimacion(n, k, nx, ny, alpha):
    ejes = 'X'*nx+'Y'*ny
    total = correl = segundo = radio2 = F(0)
    radio = 0.0
    for sig in product((-1, 1), repeat=nx+ny):
        p = piloto(n, k, ejes, sig, alpha)
        vx, vy = (piloto(n, k, ejes, sig, alpha, op)/p for op in 'XY')
        zx, zy = F(sum(sig[:nx]), nx)/alpha, F(sum(sig[nx:]), ny)/alpha
        total += p
        correl += p*(zx*vx+zy*vy)
        segundo += p*(zx*zx+zy*zy)
        radio2 += p*(vx*vx+vy*vy)
        radio += float(p)*sqrt(float(vx*vx+vy*vy))
    a = F(4*k*(n-k), n*(n-1))
    costo = (1/alpha**2 - a/2)*(F(1, nx)+F(1, ny))
    assert total==1 and correl==a and segundo==a+costo
    assert 1 >= radio2 >= a-costo and 1-radio <= 1-float(a-costo)+1e-13
    return radio


def reemplazos():
    # Segundo momento para las mezclas de sustituciones uniformes.
    pruebas = 0
    for n in range(1, 9):
        for j in range(n+1):
            listas = [frozenset(s) for s in combinations(range(n), j)]
            for c in (F(1, 3), F(2)):
                directo2 = sum((1+c)**len(listas[0] & t) for t in listas)/len(listas)
                hip = sum(F(comb(j, v)*elegir(n-j, j-v), comb(n, j))*(1+c)**v
                          for v in range(j+1))
                assert directo2==hip and hip <= (1+c*F(j, n))**j
                pruebas += 1
    return pruebas


if __name__=='__main__':
    casos=0
    for n in range(2, 10):
        for k in range(n+1):
            for w in range(n+1):
                for ny in range(w+1):
                    assert dicke(n, k, w-ny, ny)==directo(n, k, w-ny, ny)
                    casos += 1
    print(casos, 'momentos comparados con enumeración de cadenas.')
    ensayos=0
    for n in (5, 7, 8, 11):
        for k in sorted({1, n//2, n-1}):
            for nx, ny in ((1, 1), (2, 2), (2, 3)):
                if nx+ny >= n:
                    continue
                for alpha in (F(1,3), F(5,9), F(3,4)):
                    estimacion(n, k, nx, ny, alpha)
                    ensayos+=1
    print(ensayos, 'experimentos de pilotos ruidosos verificados con fracciones.')
    print(reemplazos(), 'segundos momentos hipergeométricos y sus cotas.')
