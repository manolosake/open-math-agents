"""Cuadratura del éxito y la pendiente de dos cosets en dos copias."""

from itertools import product
from math import pi

import numpy as np
from numpy.polynomial.hermite import hermgauss


def calcular(G, paso, orden):
    inversa = np.linalg.inv(G).round().astype(int)
    assert np.allclose(G @ inversa, np.eye(2))
    a = np.array(list(product(range(-9, 10), repeat=2)))
    k = np.array(list(product(range(-9, 10), repeat=2)))
    fisicas = k @ inversa
    residues = np.array(list(product(range(3), repeat=2)))
    cosets = np.stack(((residues[:, 0]-residues[:, 1]) % 3 == 0,
                       (residues[:, 0]-residues[:, 1]) % 3 == 1), axis=1)
    mascara = (k[:, 0]-k[:, 1]) % 3
    bcoef = np.exp(-pi*np.einsum("ni,ij,nj->n", fisicas, G, fisicas)/3)
    bcoef = bcoef[:, None] * np.column_stack((mascara == 0, mascara == 1))
    acoef = np.exp(-pi*np.einsum("ni,ij,nj->n", a, G, a)/3)
    acoef = acoef[:, None] * (np.exp(-2j*pi*(a @ residues.T)/3) @ cosets)

    factores = []
    for pts, coef in ((a, acoef), (fisicas, bcoef)):
        base = np.einsum("ni,ij,nj->n", pts, G, pts)
        gaussian = np.exp(-pi*base/12)
        gaussian /= np.linalg.norm(gaussian)
        post = coef.T * (np.exp(paso*paso*np.sum(pts*pts, axis=1)/2)/gaussian)
        factores.append(np.linalg.eigvalsh(post @ post.conj().T)[-1])

    nodes, weights = hermgauss(orden)
    n4 = np.array(list(product(range(orden), repeat=4)))
    z = nodes[n4[:, :2]]+1j*nodes[n4[:, 2:]]
    weights = np.prod(weights[n4], axis=1)/pi**2
    logw = (3*paso**2/(2*pi))*np.einsum("ni,ij,nj->n", z, inversa, z).real
    weights *= np.exp(logw)
    derivadas = [bcoef*coordenada[:, None] for coordenada in fisicas.T]
    gradient_coef = np.column_stack([bcoef, *derivadas])

    p0 = slope = 0.
    for start in range(0, len(z), 1600):
        idx = slice(start, start+1600)
        evaluaciones = np.exp(-1j*paso*(z[idx] @ fisicas.T)) @ gradient_coef
        vals = evaluaciones[:, :2]
        precision = np.sum(np.abs(vals)**2, axis=1)**2
        g1 = evaluaciones[:, (2, 4)]
        g2 = evaluaciones[:, (3, 5)]
        determinant = g1*vals[:, 1, None]-g2*vals[:, 0, None]
        p0 += weights[idx] @ precision
        slope += weights[idx] @ np.sum(np.abs(determinant)**2, axis=1)
    ratio = 2*paso**2*slope/p0
    p0 = (3**2/np.linalg.det(G))*p0/(factores[0]*factores[1])
    return float(p0), float(ratio), float(p0*ratio)


if __name__ == "__main__":
    acoplada = np.array(((2., -1.), (-1., 2.)))/3
    for nombre, forma in (("producto", np.eye(2)), ("acoplada", acoplada)):
        temprano = calcular(forma, .32, 8)
        valor = calcular(forma, .32, 10)
        assert np.allclose(temprano, valor, atol=1e-9, rtol=1e-7)
        p, pendiente, ponderada = valor
        print(f"{nombre}, P={p:.10f}, pendiente={pendiente:.10f}, ponderada={ponderada:.10f}")
