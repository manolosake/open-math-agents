"""Comprobaciones de caso-general.tex. Ejecutar con python3 verificar-general.py."""
from fractions import Fraction as F
from itertools import product
from statistics import NormalDist


def comprobar(condicion, descripcion):
    if not condicion:
        raise ArithmeticError(descripcion)


def ramas(p, q):
    """Enumera errores (bit, fase) y propaga cada par de Pauli por la CNOT bilateral."""
    salida = [[F(0) for _ in range(4)] for _ in range(2)]
    for i, prob1 in enumerate(p):
        for j, prob2 in enumerate(q):
            bit1, fase1 = divmod(i, 2)
            bit2, fase2 = divmod(j, 2)
            salida[bit1 ^ bit2][2*bit1+(fase1 ^ fase2)] += prob1*prob2
    return salida


def bell(datos):
    x, u, v, w = datos
    return ((1+x)/2, u/2, v/2, w/2)


def reticula(n):
    for x in range(n+1):
        for u in range(n+1-x):
            for v in range(n+1-x-u):
                yield tuple(F(i,n) for i in (x,u,v,n-x-u-v))


def concurso_ponderado(pesos):
    return max(0, 2*max(pesos)-sum(pesos))


def verificar_dos_ramas():
    puntos = list(reticula(6))
    for p,q in product(puntos,repeat=2):
        x,u,v,w = p
        X,U,V,W = q
        pares = ramas(bell(p),bell(q))
        medido = sum(concurso_ponderado(z) for z in pares)
        A = (1-U)*x+(1-u)*X
        B = 2*x-(U+min(V,W))*(1-u+x)
        C = 2*X-(u+min(v,w))*(1-U+X)
        comprobar(2*medido == max(A,B,C), "Identidad de ambas ramas")
        comprobar(medido <= max(x,X), "Cota de la concurrencia")
    print(f"Identidad de paridad y cota en {len(puntos)**2} parejas de estados racionales.")


def verificar_preparacion():
    auxiliar = (F(1,2), F(0), F(1,2), F(0))
    for j in range(1,100):
        x = F(j,100)
        p = ((1+x)/2, (1-x)/6, (1-x)/6, (1-x)/6)
        q = tuple((1-x)*z+x*y for z,y in zip(auxiliar,p))
        iguales, distintas = ramas(p,q)
        k = x*(1+2*x)**2/9
        comprobar(2*sum(iguales)==1+k and 2*sum(distintas)==1-k, "Probabilidades")
        xi = concurso_ponderado(iguales)/sum(iguales)
        xd = concurso_ponderado(distintas)/sum(distintas)
        comprobar(xi==(x+x*x*(1+2*x)/3)/(1+k), "Fidelidad para paridad igual")
        comprobar(xd==x*(1-x)*(5-2*x)/(9*(1-k)) and xd>0, "Entrelazamiento reciclado")
    print("Ambas ramas físicamente preparadas: 99 valores de x entre 0 y 1.")


def verificar_canal():
    for eta, delta, energia in product((F(1,5), F(1,2), F(4,5)),
                                      (F(0), F(1,20), F(1,2), F(1)),
                                      (F(1,8), F(1), F(19,3))):
        s = energia/(1+energia)
        # Amplificador ideal, canal ruidoso y atenuación ideal en ese orden.
        ganancia = 1/s
        ruido = ganancia-1
        ganancia *= eta
        ruido = eta*ruido+eta*(1-delta)
        ganancia *= s
        ruido *= s
        comprobar(ganancia==eta and ruido==eta*(1-s*delta), "Simulación exacta")
    print("36 composiciones de canales comprobadas en aritmética racional.")


def frontera_np(b, delta, ebits):
    """Cota de fidelidad por el umbral de Neyman–Pearson. Toda la suma es racional."""
    talla = F(1, 2**ebits)
    nula, real = F(1), 1-delta
    pn, pr = (1/(1+nula))**b, (1/(1+real))**b
    cn, cr = F(0), F(0)
    k = 0
    while cn+pn < talla:
        cn, cr = cn+pn, cr+pr
        pn *= F(k+b,k+1)*nula/(1+nula)
        pr *= F(k+b,k+1)*real/(1+real)
        k += 1
    theta = (talla-cn)/pn
    comprobar(0<=theta<=1 and cn+theta*pn==talla, "Aleatorización del umbral")
    return k, theta, cr+theta*pr


def verificar_eje_fijo():
    cuenta = 0
    for x in (F(1,20), F(1,8), F(1,4)):
        for u in (F(0), x/2, 2*x):
            v, w = (1-x-u)/3, 2*(1-x-u)/3
            inicial = bell((x, u, v, w))
            r, sesgo = (1-x-u)/(1+x+u), (1+x-u)/(1+x+u)
            ac = F(1)
            estado = inicial
            for k in range(1,6):
                igual, _ = ramas(estado,estado)
                prob = sum(igual)
                ac *= prob/2
                estado = tuple(v/prob for v in igual)
                longitud = 2**k
                z = (1-r**longitud)/(1+r**longitud)
                predicho = (sesgo**longitud-r**longitud)/(1+r**longitud)
                comprobar(2*estado[0]-1==predicho and 2*(estado[0]+estado[1])-1==z,
                           "Exceso y sesgo tras varias rondas")
                comprobar(ac==(x+u)/(longitud*z), "Rendimiento tras reagrupar supervivientes")
                cuenta += 1
    print(f"Recurrencia de eje fijo: {cuenta} comparaciones exactas a diversas profundidades.")


def verificar_parada():
    """Experimento clásico de control: terminar ante el primer recuento cero o tras b usos."""
    from decimal import Decimal as D, localcontext

    with localcontext() as ctx:
        ctx.prec = 65
        for delta in (D("0.02"),D("0.1"),D("0.25")):
            for b in (1, 4, 19):
                p, q = 1/(2-delta), D("0.5")
                coste = sum((1-p)**i for i in range(b))
                d_uso = p*(p/q).ln()+(1-p)*((1-p)/(1-q)).ln()
                historiales = [(p*(1-p)**i,q*(1-q)**i) for i in range(b)]
                historiales.append(((1-p)**b,(1-q)**b))
                relativo = sum(pp*(pp/qq).ln() for pp,qq in historiales)
                comprobar(abs(relativo-d_uso*coste) < D("1e-57"), "Wald hasta la parada")
                for pp,qq in historiales:
                    y, lam = pp/qq, (pp/qq).ln()
                    phi = (y-1)*lam-2*(y-1)**2/(y+1)
                    comprobar(-D("1e-59") <= phi <= (1+y)*lam**4/24+D("1e-59"),
                              "Divergencia dominada por el cuarto momento")
    print("Tiempo de parada y desigualdad de cuarto orden en nueve experimentos clásicos.")



def verificar_probabilidad():
    normal = NormalDist()
    constante = 2*normal.inv_cdf(.90)**2
    print(f"Un ebit determinista al 90 %: b por delta² asintótico al menos {constante:.9f}.")
    for b in (50,100,200,300,400):
        k,theta,fidelidad = frontera_np(b,F(1,10),1)
        comprobar(k==b-1 and theta==1, "Punto medio binomial negativo simétrico")
        print(f"delta=0.1, b={b:3d}: cota de fidelidad {float(fidelidad):.6f}")
    techo296 = frontera_np(296,F(1,10),1)[2]
    techo297 = frontera_np(297,F(1,10),1)[2]
    comprobar(techo296<F(9,10)<=techo297, "Cruce exacto del techo del 90 %")
    print(f"Cruce entre 296 y 297 usos: {float(techo296):.9f}, {float(techo297):.9f}.")
    for d in (F(1,50),F(1,5),F(1,3)):
        a,t = 2/(2-d),2*(1-d)/(2-d)
        for b in (1,8,25):
            def momento(j):
                return (a**j/(2-t**j))**b
            comprobar(momento(0)==momento(1)==1, "Momento de normalización")
            comprobar(momento(2)>=1 and momento(-1)>=1, "Momentos del cambio de ley")
            comprobar(momento(2)==(1/(1-d*d/2))**b, "Segundo momento directo")
            comprobar(momento(-1)==((2-d)*(1-d)/(2-3*d))**b, "Segundo momento inverso")


if __name__ == "__main__":
    verificar_dos_ramas()
    verificar_preparacion()
    verificar_canal()
    verificar_eje_fijo()
    verificar_parada()
    verificar_probabilidad()

