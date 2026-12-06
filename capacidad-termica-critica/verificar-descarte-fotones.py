"""Verifica las transiciones con matrices exactas y reproduce la tabla numérica."""
from fractions import Fraction
from math import exp, factorial, lgamma, log1p, sqrt
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).with_name("verificar-sectores-iguales.py")))


def bajar(d, propio, otro, h):
    A = d + propio + otro - 1
    return Fraction(h * (A - h - propio), propio * (A - 2 * h))


def subir(d, propio, otro, h):
    A = d + propio + otro - 1
    return Fraction(otro - h, A - 2 * h)


def coef(A, h, j):
    return base["falling"](h, j) * base["falling"](A - h, j)


def serie(A, h, u):
    return sum(Fraction(coef(A, h, j), factorial(j) * base["falling"](A, j))
               * u**j for j in range(h + 1))


def derivada(A, h, u):
    return sum(Fraction(coef(A, h, j), factorial(j - 1) * base["falling"](A, j))
               * u**(j - 1) for j in range(1, h + 1))


def caso_exacto(d, m, r, lado):
    propio, otro = (m, r) if lado == "A" else (r, m)
    descarta_a, descarta_b = (1, 0) if lado == "A" else (0, 1)
    p, q = m - descarta_a, r - descarta_b
    arriba = base["basis"](d, m, r)
    abajo = base["basis"](d, p, q)
    _, _, c, P = base["projectors"](d, m, r, arriba)
    _, _, cc, PP = base["projectors"](d, p, q, abajo)
    tr, mul = base["trace"], base["mul"]
    pi = [base["weight"](d, m, r, h) * tr(proj) for h, proj in enumerate(P)]
    ppi = [base["weight"](d, p, q, h) * tr(proj) for h, proj in enumerate(PP)]

    paso = []
    for h, proj in enumerate(P):
        res = base["reduce_sector"](proj, arriba, abajo, descarta_a, descarta_b)
        v = [tr(mul(res, pp)) / tr(proj) for pp in PP]
        prob = bajar(d, propio, otro, h)
        expect = [sum(value for pos, value in ((h, 1 - prob), (h - 1, prob))
                      if pos == j) for j in range(len(PP))]
        assert v == expect and sum(v) == 1, (d, m, r, lado, h)
        paso.append(v)

    A = d + p + q - 1
    u = Fraction(3, 19)
    for h in range(len(PP)):
        posterior = [pi[j] * row[h] / ppi[h] for j, row in enumerate(paso)]
        prob = subir(d, propio - 1, otro, h)
        e = [sum(val for pos, val in ((h, 1 - prob), (h + 1, prob))
                 if pos == j) for j in range(len(P))]
        assert posterior == e and sum(posterior) == 1
        y = cc[h] - p * q
        increments = [x - m * r - y for x in c]
        assert sum(w * x for w, x in zip(posterior, increments)) == 0
        assert sum(w * x**2 for w, x in zip(posterior, increments)) == otro * (d-1) - y
        for j in range(1, len(P)):
            moment = sum(w * coef(A+1, ell, j) for ell, w in enumerate(posterior))
            assert moment == coef(A, h, j) + j * (otro-j+1) * coef(A, h, j-1)
        for j in range(len(P)):
            norm = base["falling"](propio, j) * base["falling"](otro, j)
            value = sum(w * coef(A+1, ell, j) for ell, w in enumerate(posterior)) / norm
            keep = (1 - Fraction(j, propio)) * Fraction(
                coef(A, h, j), base["falling"](propio-1, j) * base["falling"](otro, j)
            ) if j < propio else 0
            fall = Fraction(j, propio) * Fraction(
                coef(A, h, j-1), base["falling"](propio-1, j-1) * base["falling"](otro, j-1)
            ) if j else 0
            assert value == keep + fall
        gen = sum(w * serie(A+1, ell, u) for ell, w in enumerate(posterior))
        f = serie(A, h, u)
        assert gen == ((A+1+u*otro)*f - u*(1+u)*derivada(A,h,u))/(A+1)
    return len(P), len(PP)


def null_probs(d, m, r):
    A = d+m+r-1
    choose = base["logchoose"]
    logp = [
        choose(d+m-h-1, m-h) + choose(d+r-h-1, r-h)
        - lgamma(h+1) - lgamma(A-h+1)
        + log1p(-((m-h)*(r-h))/((d+m-h-1)*(d+r-h-1)))
        for h in range(min(m,r)+1)
    ]
    top = max(logp)
    weights = [exp(v - top) for v in logp]
    scale = sum(weights)
    return [v/scale for v in weights]


def rho_probs(d, m, r, u):
    A = d+m+r-1
    poly = base["likelihood_polynomial"]
    normalizer = poly(m, r, A, u)
    p = [w*poly(h, A-h, A, u)/normalizer
         for h, w in enumerate(null_probs(d, m, r))]
    assert abs(sum(p)-1) < 2e-8, (d, m, r, u, sum(p))
    return p


def transfer(probs, d, m, r, p, q):
    for side, final in [("A", p), ("B", q)]:
        original, other = (m, r) if side == "A" else (r, m)
        for own in range(original, final, -1):
            A = d+own+other-1
            after = [0.] * (min(own-1, other) + 1)
            for h, prob in enumerate(probs):
                down = h*(A-h-own)/(own*(A-2*h))
                if h > 0:
                    after[h-1] += prob*down
                if h < len(after):
                    after[h] += prob*(1-down)
            probs = after
        if side == "A":
            m = final
    assert abs(sum(probs)-1) < 2e-8
    return probs


def l1(p, q):
    assert len(p) == len(q)
    return sum(abs(x-y) for x,y in zip(p,q))


def main():
    for d, m, r in [(2,1,0), (2,0,2), (2,1,1), (2,3,4), (3,2,3), (3,3,3), (3,4,2)]:
        for lado, count in [("A", m), ("B", r)]:
            if count:
                print("Exacto", d, m, r, lado, "número de escaleras", *caso_exacto(d,m,r,lado))

    print("d      calibrado       mismo_u    q_sublineal_vs_sigma    sqrt_d_calibrado")
    for d in (32, 64, 128, 256, 512, 1024, 2048):
        m = r = d
        p, q = (3*d)//4, d//2
        u = 3/sqrt(d)
        A, B = d+m+r-1, d+p+q-1
        seed = rho_probs(d,m,r,u)
        out = transfer(seed,d,m,r,p,q)
        scaled = l1(out,rho_probs(d,p,q,u*B/A))
        naive = l1(out,rho_probs(d,p,q,u))
        few = int(sqrt(d))
        loss = l1(transfer(seed,d,m,r,p,few),null_probs(d,p,few))
        print(f"{d:4d}  {scaled:13.8f}  {naive:13.8f}  {loss:21.8f}  {sqrt(d)*scaled:18.8f}")


if __name__ == "__main__":
    main()
