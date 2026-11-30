"""Reconstrucción numérica de la mezcla LOCC del lema de síntesis."""

from pathlib import Path
from runpy import run_path

import numpy as np
from numpy.polynomial.hermite import hermgauss

base = run_path(str(Path(__file__).with_name("verificar-residuos-ternarios.py")))
preparar, bases_paridad = base["preparar"], base["bases_paridad"]


def producto(a, b):
    return (a[:, :, None]*b[:, None, :]).reshape(len(a), -1)


def outer(a, b):
    return a[:, :, None]*b[:, None, :].conj()


def a_real(m):
    z = m.reshape(len(m), -1)
    return np.concatenate((z.real, z.imag), axis=1)


def hermitiano(m):
    diag = np.diagonal(m, axis1=-2, axis2=-1).real
    filas, columnas = np.triu_indices(6, 1)
    off = m[..., filas, columnas]
    return np.concatenate((diag, off.real, off.imag), axis=-1)


def prueba():
    H, delta, x = .60, 2e-7, .10
    zeta, w = hermgauss(22)
    z = (zeta[:, None]+1j*zeta).ravel()
    pesos = np.outer(w, w).ravel()/np.pi
    k = np.arange(-12, 13)
    b = np.exp(-np.pi*k*k/3) * np.exp(-1j*H*z[:, None]*k)
    v = np.stack([b[:, k % 3 == j].sum(axis=1) for j in range(3)], axis=1).conj()
    norma = np.linalg.norm(v, axis=1)
    pesos *= np.exp(3*H*H/(2*np.pi)*(z*z).real)*norma**4
    pesos /= pesos.sum()
    v /= norma[:, None]
    sim, anti = bases_paridad()
    sim = sim.astype(complex)
    anti = anti.astype(complex)
    r0 = producto(v, v) @ sim
    rr = outer(r0, r0)
    target = transponer_bob(preparar(H, 1-delta, 9))
    rho0 = transponer_bob(preparar(H, 1, 9))
    ref = sim @ (pesos[:, None, None]*rr).sum(axis=0) @ sim.T
    error_integral = np.linalg.norm(ref-rho0)
    assert error_integral < 1e-12
    print(f"Residuo de la cuadratura al borde: {error_integral:.4g}")

    r = np.repeat(v, 6, axis=0)
    u = np.tile(np.concatenate((np.eye(3), 1j*np.eye(3)), axis=0), (len(v), 1))
    ww = np.repeat(pesos/12, 6)
    s0 = producto(r, r) @ sim
    s2 = producto(u, u) @ sim
    a1 = (producto(u, r)-producto(r, u)) @ anti
    c = a_real(outer(a1, s0))
    d = a_real(outer(a1, s2))
    rhs = a_real((anti.T @ target @ sim)[None])[0]

    d0 = np.zeros(len(ww))
    for _ in range(4):
        res = rhs - (ww*d0)@c + (ww*d0**3)@d
        jac = (ww[:, None]*(c-3*d0[:, None]**2*d)).T
        d0 += np.linalg.lstsq(jac, res, rcond=None)[0]
    print(f"Perturbación local máxima: {np.abs(d0).max():.4g}")
    ss = s0-d0[:, None]**2*s2
    aa = d0[:, None]*a1
    basis_out = ss @ sim.T + aa @ anti.T
    product_states = (ww[:, None, None]*outer(basis_out, basis_out)).sum(axis=0)
    remainder = target-product_states
    anti_residue = -(anti.T @ remainder @ anti)
    lambdas, vectors = np.linalg.eigh(anti_residue)
    assert lambdas[0]>0
    embeddings = np.zeros((9, 9), dtype=complex)
    for weight, psi in zip(lambdas, vectors.T):
        wedge = anti @ psi
        as_matrix = wedge.reshape(3, 3)
        plane = 2*as_matrix @ as_matrix.conj().T
        on_plane = np.kron(plane, plane)
        embedded = (2+x)/6 * on_plane @ sim @ sim.T - x/2 * np.outer(wedge, wedge.conj())
        embeddings += (2*weight/x)*embedded
    sym_remainder = sim.T @ (remainder-embeddings) @ sim
    half = pesos/2
    change = sym_remainder - (half[:, None, None]*rr).sum(axis=0)
    correction = np.linalg.lstsq((half[:, None]*hermitiano(rr)).T, hermitiano(change), rcond=None)[0]
    new_weights = half*(1+correction)
    assert new_weights.min() > 0
    print(f"Peso mínimo de la parte separable restante: {new_weights.min():.4g}")
    synthesized = product_states + embeddings + sim @ (new_weights[:, None, None]*rr).sum(axis=0) @ sim.T
    residuo = np.linalg.norm(synthesized-target)
    assert residuo < 1e-12
    assert abs(np.trace(synthesized)-1) < 1e-12
    print(f"Residuo de la mezcla: {residuo:.4g}")
    print(f"Probabilidad de usar la rama con el par binario: {sum(2*lambdas/x):.4g}")


def transponer_bob(matriz):
    return matriz.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)


if __name__ == "__main__":
    prueba()
