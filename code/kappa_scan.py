"""Global check of the trade-off constant for range 1.

After the constraints p(0)=0, grad p(0)=0, Hess p(0)=I, a real range-1 trig
polynomial p has 3 free parameters:
    p = (A+1) - A(cx+cy) - (1-A) cx cy + s1 sx (1-cy) + s2 sy (1-cx).
For fixed p, J = integral |d_z(q/p)|^2 is a convex quadratic in the 9 complex
coefficients of q under 3 linear constraints, solved exactly by least squares.
kappa(A, s1, s2) = max(p) * J_min / pi.  Scan and refine.

Also: Richardson-extrapolated coefficients of J(b) at A = 1/2 to test 31/48.
"""
import math
import sys
from fractions import Fraction

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize

HS = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]
RX = np.array([x for x, _ in HS], float); RY = np.array([y for _, y in HS], float)
Bc = np.array([np.ones(9), 1j * RX, 1j * RY])
dc = np.array([0, 1, 1j])
c_part = np.linalg.lstsq(Bc, dc, rcond=None)[0]
Nq = null_space(Bc)


def grid(L):
    k = (np.arange(L) + 0.5) * 2 * np.pi / L
    return np.meshgrid(k, k, indexing="ij")


def pfun(A, s1, s2, kx, ky):
    cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy + s1 * sx * (1 - cy) + s2 * sy * (1 - cx)
    px = A * sx + (1 - A) * sx * cy + s1 * cx * (1 - cy) + s2 * sy * sx
    py = A * sy + (1 - A) * cx * sy + s1 * sx * sy + s2 * cy * (1 - cx)
    return p, px, py


def kappa(A, s1, s2, L=192, full=False):
    kx, ky = grid(L)
    p, px, py = pfun(A, s1, s2, kx, ky)
    if p.min() <= 0:
        return (np.inf, None) if full else np.inf
    e = np.exp(1j * (kx[None] * RX[:, None, None] + ky[None] * RY[:, None, None]))
    dze = 0.5 * (1j * RX + RY)[:, None, None] * e
    dzp = 0.5 * (px - 1j * py)
    phi = ((dze * p - e * dzp) / p**2).reshape(9, -1).T          # [L^2, 9]
    a0 = phi @ c_part
    Am = phi @ Nq
    y = np.linalg.lstsq(Am, -a0, rcond=None)[0]
    res = a0 + Am @ y
    J = (np.abs(res) ** 2).mean() * (2 * np.pi) ** 2
    kf, kg = grid(4 * L)
    P = pfun(A, s1, s2, kf, kg)[0].max()
    k = P * J / math.pi
    return (k, (J, P, c_part + Nq @ y)) if full else k


if __name__ == "__main__":
    k, (J, P, c) = kappa(0.5, 0, 0, 256, True)
    print(f"symmetric point A=1/2: kappa={k:.8f} J={J:.8f} P={P:.6f}  (31/48={31/48:.8f})")
    best = (np.inf, None)
    As = np.linspace(0.05, 1.0, 20); Ss = np.linspace(-0.9, 0.9, 19)
    nfe = 0
    for A in As:
        for s1 in Ss:
            for s2 in Ss:
                v = kappa(A, s1, s2, 64)
                nfe += np.isfinite(v)
                if v < best[0]:
                    best = (v, (A, s1, s2))
    print(f"coarse scan: {nfe} feasible points of {len(As) * len(Ss) ** 2}; best kappa={best[0]:.6f} at A={best[1][0]:.3f} s1={best[1][1]:.3f} s2={best[1][2]:.3f}")
    # local refinements from the coarse best and from several other feasible seeds
    seeds = [best[1], (0.5, 0, 0), (0.3, 0.3, 0.3), (0.7, -0.3, 0.2), (0.4, 0.5, -0.5), (0.2, 0.2, 0.0)]
    for s in seeds:
        r = minimize(lambda x: kappa(x[0], x[1], x[2], 128), s, method="Nelder-Mead",
                     options=dict(xatol=1e-7, fatol=1e-11, maxiter=600))
        print(f"  refine from {tuple(round(v, 2) for v in s)} -> kappa={kappa(*r.x, 256):.8f} at A={r.x[0]:.5f} s1={r.x[1]:.5f} s2={r.x[2]:.5f}")

    # exactness test at A = 1/2: J(b) = J0 + J1 b + J2 b^2, Richardson in 1/L^2
    def Jb(b, L):
        kx, ky = grid(L)
        cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
        p, px, py = pfun(0.5, 0, 0, kx, ky)
        q = (1 - b) * (sx + 1j * sy) + b * (sx * cy + 1j * sy * cx)
        qx = (1 - b) * cx + b * (cx * cy - 1j * sy * sx)
        qy = (1 - b) * 1j * cy + b * (-sx * sy + 1j * cy * cx)
        dz = lambda fx, fy: 0.5 * (fx - 1j * fy)
        return (np.abs((dz(qx, qy) * p - q * dz(px, py)) / p**2) ** 2).mean() * (2 * np.pi) ** 2
    rows = {}
    for L in (1024, 2048, 4096):
        j0, j1, jm = Jb(0, L), Jb(1, L), Jb(-1, L)
        rows[L] = np.array([j0, (j1 - jm) / 2, (j1 + jm) / 2 - j0])
    for L in rows:
        print(f"  L={L}: J0/pi={rows[L][0] / math.pi:.10f} J1/pi={rows[L][1] / math.pi:.10f} J2/pi={rows[L][2] / math.pi:.10f}")
    ext = (4 * rows[4096] - rows[2048]) / 3
    print("  Richardson:", " ".join(f"{v / math.pi:.10f}" for v in ext))
    for name, v in zip(("J0", "J1", "J2"), ext / math.pi):
        fr = Fraction(v).limit_denominator(2000)
        print(f"  {name}/pi ~ {fr} (error {abs(v - fr):.1e})")
    j0, j1, j2 = ext / math.pi
    print(f"  b* = {-j1 / (2 * j2):.8f} (11/32 = {11 / 32:.8f});  kappa = 2*(J0 - J1^2/(4 J2))/pi... = {2 * (j0 - j1**2 / (4 * j2)):.9f} (31/48 = {31 / 48:.9f})")
