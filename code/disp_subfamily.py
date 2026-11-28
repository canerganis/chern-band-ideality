"""Finite-r optimum inside the C4 and parity symmetric tilted family (upper bounds on T*(r)).

h0 = (rho Re q_b, rho Im q_b, p_A - mu), h = R_y(90 deg) h0, delta chosen as the exact minimiser
of the quadratic T(delta) (delta = -int j / int (n1^2+n2^2)). At fixed gap ratio r0 the free
parameters are (rho, A, b); mu is fixed by r0 = mu/(4A - mu) (checked a posteriori on a grid).
This reaches much smaller r than the 27-parameter optimiser (offset_cont.py stops at r = 0.0028)
and shows from which side T/r approaches kappa_disp = 0.000972705.

Usage: python disp_subfamily.py        (about 5 minutes, writes out_disp_subfamily.txt)
"""
import math

import numpy as np
from scipy.optimize import minimize

from disp_family import pq, A_STAR, B_STAR

KAPPA = 0.000972704996761711


def measure(rho, A, b, mu, L=None, rows=256):
    """theta = 90 degrees. Returns T minimised over delta, the optimal delta, r."""
    if L is None:
        L = int(max(512, 2 * math.ceil(14 / rho)))
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    dA = (2 * math.pi / L) ** 2
    Ep = Em = perp = jx = jy = 0.0
    for i0 in range(0, L, rows):
        x, y = np.meshgrid(k[i0:i0 + rows], k, indexing="ij")
        p, px, py, q1, q2, q1x, q1y, q2x, q2y = pq(x, y, A, b)
        h = np.array([p - mu, rho * q2, -rho * q1])                 # R_y(90) (h1, h2, h3) = (h3, h2, -h1)
        hx = np.array([px, rho * q2x, -rho * q1x])
        hy = np.array([py, rho * q2y, -rho * q1y])
        e = np.sqrt((h**2).sum(0))
        n = h / e
        nx = (hx - n * (n * hx).sum(0)) / e
        ny = (hy - n * (n * hy).sum(0)) / e
        nny = np.cross(n, ny, axis=0)
        Ep += ((nx + nny) ** 2).sum() * dA / (8 * math.pi)
        Em += ((nx - nny) ** 2).sum() * dA / (8 * math.pi)
        perp += (n[0] ** 2 + n[1] ** 2).sum() * dA
        jx += (n[0] * nx[1] - n[1] * nx[0]).sum() * dA
        jy += (n[0] * ny[1] - n[1] * ny[0]).sum() * dA
    T0 = min(Ep, Em)
    T = T0 - (jx**2 + jy**2) / (8 * math.pi * perp)
    return T, (-jx / perp, -jy / perp), T0


def gap_ratio(rho, A, b, mu, L=1024):
    kk = np.arange(L) * 2 * math.pi / L
    x, y = np.meshgrid(kk, kk, indexing="ij")
    p, _, _, q1, q2, *_ = pq(x, y, A, b)
    e = np.sqrt(rho**2 * (q1**2 + q2**2) + (p - mu) ** 2)
    return e.min() / e.max()


def solve(r0, x0):
    def f(x):
        rho, A, b = x
        if rho <= 0 or A <= 0.5 or A >= 1:
            return 1.0
        mu = 4 * A * r0 / (1 + r0)
        return measure(rho, A, b, mu)[0] / r0

    res = minimize(f, x0, method="Nelder-Mead",
                   options=dict(xatol=1e-6, fatol=1e-11, maxfev=260, initial_simplex=np.array(
                       [x0, x0 * [1.03, 1, 1], x0 * [1, 1.01, 1], x0 * [1, 1, 1.02]])))
    return res.x, res.fun, res.nfev


if __name__ == "__main__":
    out = open("out_disp_subfamily.txt", "w")

    def say(s):
        print(s, flush=True)
        out.write(s + "\n")

    say(f"kappa_disp = {KAPPA:.6e}, sqrt(8A*)/pi = {math.sqrt(8 * A_STAR) / math.pi:.6f}")
    say("r0, r (grid), T/r, T/r at doubled grid, rho, A, b, mu/(rho^2/2), |delta|/sqrt(r), |delta| pi/rho, (T/r - kappa)/r, evals")
    x = None
    for r0 in (0.0161465, 0.0028178, 0.001, 0.0003, 0.0001):
        if x is None:
            x = np.array([math.sqrt(8 * A_STAR * r0), A_STAR, B_STAR])
        else:
            x = np.array([x[0] * math.sqrt(r0 / prev), x[1], x[2]])
        x, val, nfev = solve(r0, x)
        prev = r0
        rho, A, b = x
        mu = 4 * A * r0 / (1 + r0)
        T, d, T0 = measure(rho, A, b, mu)
        T2 = measure(rho, A, b, mu, L=2 * int(max(512, 2 * math.ceil(14 / rho))))[0]
        r = gap_ratio(rho, A, b, mu)
        dn = math.hypot(*d)
        say(f"{r0:.7f} {r:.7f} {T / r:.6e} {T2 / r:.6e} {rho:.6f} {A:.6f} {b:.6f} {mu / (rho**2 / 2):.6f} "
            f"{dn / math.sqrt(r):.6f} {dn * math.pi / rho:.6f} {(T / r - KAPPA) / r:+.4f} {nfev}")
    out.close()
