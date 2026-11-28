"""J_m = min over odd q of range m of  integral |d_z(q/p)|^2,  p = 2 - (1+cos x)(1+cos y)/2,
with d_z q(0) = 1, d_zbar q(0) = 0.  J_1 = 31 pi/96; Cauchy Schwarz gives J_m >= 1.

Why it matters: h = s_D(c) (rho q, p - rho^2/2) has range d = m + D - 1, max -> 2/D^2, so
    kappa_d <= (2 J_m / pi) / (d - m + 1)^2    for every 1 <= m <= d.

Usage: python jm_range.py [mmax]
"""
import math
import sys

import numpy as np


def gram(m, L, chunk=64):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    modes = [(r, s) for r in range(-m, m + 1) for s in range(-m, m + 1) if (r > 0) or (r == 0 and s > 0)]
    R = np.array([a for a, _ in modes], float)[:, None, None]
    S = np.array([b for _, b in modes], float)[:, None, None]
    M = np.zeros((len(modes), len(modes)), complex)
    for i0 in range(0, L, chunk):
        x = k[i0:i0 + chunk][None, :, None]
        y = k[None, None, :]
        p = 2 - (1 + np.cos(x)) * (1 + np.cos(y)) / 2
        pz = (np.sin(x) * (1 + np.cos(y)) / 2 - 1j * (1 + np.cos(x)) * np.sin(y) / 2) / 2
        ph = R * x + S * y
        G = ((R - 1j * S) / 2 * np.cos(ph) * p - np.sin(ph) * pz) / p**2
        G = G.reshape(len(modes), -1)
        M += G.conj() @ G.T
    M *= (2 * math.pi / L) ** 2
    C = np.array([[(a - 1j * b) / 2 for a, b in modes], [(a + 1j * b) / 2 for a, b in modes]])
    return M, C


def Jm(m, L):
    M, C = gram(m, L)
    X = np.linalg.solve(M, C.conj().T)
    K = C @ X
    b = np.array([1, 0], complex)
    return float((b.conj() @ np.linalg.solve(K, b)).real)


if __name__ == "__main__":
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    print("31 pi/96 =", 31 * math.pi / 96)
    for m in range(1, mmax + 1):
        a, b = Jm(m, 384), Jm(m, 768)
        J = b + (b - a) / 3
        print(f"m={m}: J(384)={a:.8f} J(768)={b:.8f} extrap={J:.8f}  2J/pi={2 * J / math.pi:.6f}", flush=True)
