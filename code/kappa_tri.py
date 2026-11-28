"""Reduced problem on the triangular lattice, nearest-neighbour hopping.

kappa = (a P / (pi l^2)) * min_q  integral |d_z (q/p)|^2 d^2k
with p >= 0 vanishing only at k = 0, Hess p(0) = a I, q(0) = 0, d_z q(0) = l,
d_zbar q(0) = 0. For this lattice isotropy forces
    p_t = sum_i (1 - cos t_i) + t (sin t1 - sin t2 + sin t3),  t3 = t2 - t1,
so a = 3/2 and P = max p_t >= 9/2: P/a >= 3 and kappa >= 3 sqrt(3)/(2 pi).
J is quadratic in q, so for each t the minimum over q is linear least squares.
"""
import math
import sys

import numpy as np

S3 = math.sqrt(3) / 2
HARM = [(1, 0), (0, 1), (-1, 1)]


def reduced(t, L):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    t1, t2 = np.meshgrid(k, k, indexing="ij")
    f, d1, d2 = [np.ones_like(t1)], [np.zeros_like(t1)], [np.zeros_like(t1)]
    for r1, r2 in HARM:
        ph = t1 * r1 + t2 * r2
        f += [np.cos(ph), np.sin(ph)]
        d1 += [-r1 * np.sin(ph), r1 * np.cos(ph)]
        d2 += [-r2 * np.sin(ph), r2 * np.cos(ph)]
    f, d1, d2 = np.array(f), np.array(d1), np.array(d2)
    dz = lambda a1, a2: ((a1 + a2 / 2) - 1j * S3 * a2) / 2      # d_z from d/dt1, d/dt2
    cp = np.array([3, -1, 0, -1, 0, -1, 0]) + t * np.array([0, 0, 1, 0, -1, 0, 1])
    p = np.tensordot(cp, f, 1)
    pz = dz(np.tensordot(cp, d1, 1), np.tensordot(cp, d2, 1))
    G = (dz(d1, d2) * p - f * pz) / p**2                         # d_z(phi_m / p), shape (7, L, L)
    w = (2 * math.pi / L) ** 2 / S3
    A = G.reshape(7, -1).T * math.sqrt(w)                        # J = |A c|^2
    # constraints at k = 0 on c (complex): q = 0, d_z q = 1, d_zbar q = 0
    f0 = np.array([1, 1, 0, 1, 0, 1, 0], dtype=complex)
    g1 = np.array([0, 0, 1, 0, 0, 0, -1], dtype=complex)         # d/dt1 of basis at 0
    g2 = np.array([0, 0, 0, 0, 1, 0, 1], dtype=complex)
    Cm = np.array([f0, dz(g1, g2), np.conj(dz(g1.real, g2.real))])
    rhs = np.array([0, 1, 0], dtype=complex)
    c0 = np.linalg.lstsq(Cm, rhs, rcond=None)[0]
    _, s, Vh = np.linalg.svd(Cm)
    Z = Vh[3:].conj().T                                          # null space
    y = np.linalg.lstsq(A @ Z, -A @ c0, rcond=None)[0]
    c = c0 + Z @ y
    J = np.linalg.norm(A @ c) ** 2
    return J, p.max(), p.min(), c


if __name__ == "__main__":
    print("bound 3 sqrt(3)/(2 pi) =", 3 * math.sqrt(3) / (2 * math.pi), " J bound sqrt(3)/2 =", S3)
    for t in (0.0, 0.05, 0.1, 0.2):
        vals = []
        for L in (256, 512, 1024):
            J, P, pmin, c = reduced(t, L)
            vals.append(J)
        Jr = vals[2] + (vals[2] - vals[1]) / 3                   # Richardson, error ~ 1/L^2
        print(f"t={t:.2f} P={P:.5f} min p={pmin:.2e} J={vals} J_extrap={Jr:.8f} kappa={1.5 * P / math.pi * Jr:.8f}", flush=True)
        if t == 0.0:
            print("  optimal q coefficients [1, cos1, sin1, cos2, sin2, cos3, sin3]:", np.round(c, 6))
