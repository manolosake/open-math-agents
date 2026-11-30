"""Comprobaciones de la nota. Ejecutar con Python 3.11 o posterior, sin dependencias."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product


def exigir(verdadero, mensaje):
    if not verdadero:
        raise ArithmeticError(mensaje)


def estados(malla):
    """Coordenadas escaladas ordenadas como (x,u,v,w), sin ordenar los errores."""
    for x in range(malla + 1):
        for u in range(malla - x + 1):
            for v in range(malla - x - u + 1):
                yield tuple(Fraction(i, malla) for i in (x, u, v, malla-x-u-v))


def bell(coordenadas):
    x, u, v, w = coordenadas
    return ((1+x)/2, u/2, v/2, w/2)


def ramas_enumeradas(primero, segundo):
    """Etiquetas 00,01,10,11 (bit, fase). Propagación de Pauli bajo CNOT bilateral."""
    ramas = [[Fraction(0) for _ in range(4)] for _ in range(2)]
    for i, p in enumerate(primero):
        bit1, fase1 = divmod(i, 2)
        for j, q in enumerate(segundo):
            bit2, fase2 = divmod(j, 2)
            sindrome = bit1 ^ bit2
            etiqueta = 2 * bit1 + (fase1 ^ fase2)
            ramas[sindrome][etiqueta] += p*q
    return tuple(map(tuple, ramas))


def ramas_formula(primero, segundo):
    a, b, c, d = primero
    A, B, C, D = segundo
    return ((a*A+b*B, a*B+b*A, c*C+d*D, c*D+d*C),
            (a*C+b*D, a*D+b*C, c*A+d*B, c*B+d*A))


def potencial_ponderado(pesos):
    """Si los pesos suman P, devuelve P por el potencial de la rama normalizada."""
    total = sum(pesos)
    exceso = max(0, 2*max(pesos)-total)
    if exceso == 0:
        return Fraction(0)
    return exceso**3 / (total * (exceso + 2*min(pesos)))


def verificar_paridad():
    entradas = [(coor, bell(coor)) for coor in estados(6)]
    for (x, u, v, w), probabilidades in entradas:
        pureza = sum(valor**2 for valor in probabilidades)
        cruz = u*v + v*w + w*u
        exigir(2*pureza == 1+x**2-cruz, "Pureza del par de Bell")
        if pureza > Fraction(1, 2):
            exigir(3*min(u,v,w)**2 < x**2, "Condición necesaria de la sección 8")
    for (coord1, p), (coord2, q) in product(entradas, repeat=2):
        igual, distinta = ramas_enumeradas(p, q)
        exigir((igual, distinta) == ramas_formula(p, q), "Tabla de errores")
        exigir(sum(igual)+sum(distinta) == 1, "Las probabilidades deben sumar uno")
        x, u, v, w = coord1
        X, U, V, W = coord2
        K = 1+(x+u)*(X+U)
        S = (1-U)*x+(1-u)*X
        M = min((1+x)*U+(1+X)*u, v*V+w*W, v*W+w*V)
        presupuesto = (1-U)**3*(min(u,v,w)+x) + (1-u)**3*(min(U,V,W)+X)
        exigir(2*sum(igual) == K and 4*igual[0]-K == S, "K o S")
        exigir(4*min(igual[1:]) == M and M+S >= presupuesto, "M o denominador")
        exigir(potencial_ponderado(igual) <= potencial_ponderado(p)+potencial_ponderado(q),
               "Cota del potencial en la rama aceptada")
    print(f"Paridad y cota cúbica: {len(entradas)**2} entradas dobles racionales.")


def verificar_contraejemplo():
    p = tuple(Fraction(i, 12) for i in (8, 1, 2, 1))
    q = tuple(Fraction(i, 100) for i in (51, 0, 49, 0))
    igual, distinta = ramas_enumeradas(p, q)
    diferencia = (potencial_ponderado(igual)+potencial_ponderado(distinta)
                  -potencial_ponderado(p)-potencial_ponderado(q))
    exigir(diferencia == Fraction(18509467, 64793520000), "Contraejemplo de reciclaje")
    print(f"Exceso al reciclar la otra rama: {diferencia}.")


def verificar_optica():
    eta = Fraction(1, 2)
    for delta in (Fraction(i, 100) for i in range(101)):
        s = (1-delta)/2
        G = 1+s
        transmitido = (eta/G)/G**3
        termico = (1-eta/G)*2*s/G**3
        probabilidad = transmitido + termico
        F = (transmitido+termico/4)/probabilidad
        x = delta*(3-delta)/(2*(3-3*delta+delta**2))
        exigir(probabilidad == (eta+2*s*(G-eta))/G**4 and 2*F-1 == x,
               "Preparación óptica")
        if not delta:
            exigir(probabilidad/2 == Fraction(4, 27), "Coste óptico en el umbral")
    for eta, delta in product((Fraction(i, 9) for i in range(1, 9)),
                              (Fraction(j, 20) for j in range(21))):
        s = eta*(1-delta)
        G = 1+s
        optica = (eta/G)/G**3
        termica = (1-eta/G)*2*s/G**3
        z = (1-delta)*(1-eta*delta)
        exceso = 2*(optica+termica/4)/(optica+termica)-1
        exigir(exceso == (1-z)/(1+2*z), "Distancia relativa para otras transmisividades")
        if not delta:
            exigir(optica+termica == 3*eta/(1+eta)**4, "Normalización en el umbral")
    print("Preparación óptica: 101 pruebas con eta=1/2 y 168 con otras transmisividades.")


def raiz_positiva():
    r = Decimal(1)/4
    for _ in range(10):
        r -= (r**4 + 4*r - 1)/(4*r**3+4)
    return r


def paso(x, u, v, w):
    L = 1+(x+u)**2
    return (2*(1-u)*x/L, 2*v*w/L, (v*v+w*w)/L, 2*(1+x)*u/L), L/4


def cola_isotropica(umbral):
    """Se homogeneiza la fidelidad en el primer cruce, como en la prueba."""
    F = (1+umbral)/2
    factor = Decimal(1)
    while F < Decimal("0.90"):
        b = (1-F)/3
        probabilidad = (F+b)**2 + 4*b*b
        factor *= probabilidad/2
        F = (F**2+b**2)/probabilidad
    b = (1-F)/3
    entropia = -(F*F.ln()+3*b*b.ln())/Decimal(2).ln()
    return factor*(1-entropia)


def tasa(delta, r, v_estrella, w_estrella, umbral, factor_cola):
    s = (1-delta)/2
    G = 1+s
    eta = Decimal(1)/2
    rendimiento = (eta+2*s*(G-eta))/(2*G**4)
    x = delta*(3-delta)/(4*(3-3*delta+delta**2))
    coordenadas = (x, r-x/3, v_estrella-x/3, w_estrella-x/3)
    pasos = 0
    while coordenadas[0] < umbral and pasos < 2000:
        coordenadas, factor = paso(*coordenadas)
        rendimiento *= factor
        pasos += 1
    exigir(coordenadas[0] >= umbral, "Primer cruce del umbral ilustrativo")
    return pasos, rendimiento * factor_cola


def verificar_dinamica():
    with localcontext() as ctx:
        ctx.prec = 90
        r = raiz_positiva()
        raiz2 = Decimal(2).sqrt()
        v = (1-r)**2/2
        w = (1-r**2)/2
        inicial = (Decimal(0), r, v, w)
        final, y = paso(*inicial)
        tolerancia = Decimal("1e-85")
        exigir(max(abs(b-a) for a,b in zip(inicial, final)) < tolerancia, "Punto fijo")
        exigir(abs(2*(1-r)/(1+r*r)-raiz2) < tolerancia, "Multiplicador transversal")
        L = 1+r*r
        # Derivadas calculadas desde u'=2(1-u-w)w/L y w'=2u/L en x=0.
        j11 = (-2*w*L-4*r*v*w)/L**2
        j12 = 2*(v-w)/L
        j21 = 2*(1-r*r)/L**2
        exigir(abs(j11+1) < tolerancia and abs(-j12*j21-(2-raiz2)) < tolerancia,
               "Traza y determinante tangenciales")
        alpha = -(y.ln())/raiz2.ln()
        print(f"Punto fijo r = {r:.14f}; exponente = {alpha:.14f}.")
        umbral = Decimal("0.01")
        cola = cola_isotropica(umbral)
        print("Tasa del protocolo concreto con umbral 0.01; ebit por uso del canal.")
        print("delta       rondas      tasa             tasa/delta**alpha")
        for k in (5, 10, 20, 40, 60):
            delta = Decimal(10)**(-k)
            rondas, rendimiento = tasa(delta, r, v, w, umbral, cola)
            print(f"1e-{k:<3}      {rondas:>3}       {rendimiento:.5E}      "
                  f"{rendimiento/(delta**alpha):.5E}")


if __name__ == "__main__":
    verificar_optica()
    verificar_paridad()
    verificar_contraejemplo()
    verificar_dinamica()

