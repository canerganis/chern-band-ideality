"""Numerical sanity checks for proof_kappa1.md. Nothing here is part of the proof.

1. Closed form J(A, b) (disp_theory.md Proposition 6) against quadrature on both sides of A = 1/2.
2. Minimum over all nine-harmonic q (least squares, kappa_scan.kappa) against the closed form.
3. A = 0: J(q_{1/2}, p_0) = pi/2 (grid) and u = q_{1/2}/p_0 = 1/(t - i s).
4. Explicit family h = (rho q_b, p_A - rho^2/2): T/r against the reduced value kappa(A).
5. Stored optimiser minima out_twoband_d1_r*.npy: effective A and b of the far field, and the
   comparison with the A = 1/2 family at the same true gap ratio.

Usage: python check_kappa1.py            (all parts, writes out_check_kappa1.txt, about 2.5 minutes, CPU)
       python check_kappa1.py 1 2 3      (only the listed parts, prints only)
"""
import glob
import json
import math
import os
import sys

import numpy as np
from scipy.optimize import minimize

from kappa_scan import kappa as kappa_lsq

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


def Lfun(A):
    t = 2 * A - 1
    if abs(t) < 1e-9:
        return 1.0
    return math.atan(math.sqrt(t)) / math.sqrt(t) if t > 0 else math.atanh(math.sqrt(-t)) / math.sqrt(-t)


def jcoef(A):
    if abs(A - 0.5) < 1e-9:
        return 23 / 40, -22 / 15, 32 / 15
    L, d = Lfun(A), (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    return j0, j1, j2


def kappa_closed(A):
    j0, j1, j2 = jcoef(A)
    return max(2, 4 * A) * (j0 - j1 * j1 / (4 * j2)), -j1 / (2 * j2)


def J_grid(A, b, L):
    k = (np.arange(L) + 0.5) * 2 * np.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy
    px, py = A * sx + (1 - A) * sx * cy, A * sy + (1 - A) * cx * sy
    q = (1 - b) * (sx + 1j * sy) + b * (sx * cy + 1j * sy * cx)
    qx = (1 - b) * cx + b * (cx * cy - 1j * sy * sx)
    qy = (1 - b) * 1j * cy + b * (-sx * sy + 1j * cy * cx)
    dz = lambda fx, fy: 0.5 * (fx - 1j * fy)
    return (np.abs((dz(qx, qy) * p - q * dz(px, py)) / p**2) ** 2).mean() * (2 * np.pi) ** 2


def family_T_r(A, b, mu, rho, L=768):
    """T and the true r (the grid contains k = 0 and the corners) for h = (rho q_b, p_A - mu)."""
    k = np.arange(L) * 2 * np.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cx, cy, sx, sy = np.cos(kx), np.cos(ky), np.sin(kx), np.sin(ky)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy - mu
    px, py = A * sx + (1 - A) * sx * cy, A * sy + (1 - A) * cx * sy
    h = np.array([rho * sx * ((1 - b) + b * cy), rho * sy * ((1 - b) + b * cx), p])
    hx = np.array([rho * cx * ((1 - b) + b * cy), -rho * sy * b * sx, px])
    hy = np.array([-rho * sx * b * sy, rho * cy * ((1 - b) + b * cx), py])
    a = np.sqrt((h * h).sum(0))
    n = h / a
    nx, ny = (hx - n * (n * hx).sum(0)) / a, (hy - n * (n * hy).sum(0)) / a
    E = ((nx**2).sum(0) + (ny**2).sum(0)).mean() * (2 * np.pi) ** 2 / (8 * np.pi)
    deg = (n * np.cross(nx, ny, axis=0)).sum(0).mean() * (2 * np.pi) ** 2 / (4 * np.pi)
    return E - abs(deg), a.min() / a.max(), deg


MODES = [(rx, ry) for rx in range(-1, 2) for ry in range(-1, 2) if (rx > 0) or (rx == 0 and ry > 0)]


def h_stored(theta, kx, ky):
    c = theta.reshape(3, 9)
    fs = [np.ones_like(kx)]
    for rx, ry in MODES:
        ph = kx * rx + ky * ry
        fs += [np.cos(ph), np.sin(ph)]
    return np.einsum("am,m...->a...", c, np.array(fs))


def stored_row(fn):
    th = np.load(fn)
    L = 512
    k = np.arange(L) * 2 * np.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    h = h_stored(th, kx, ky)
    w, v = np.linalg.eigh(np.einsum("axy,bxy->ab", h, h) / L**2)
    e = v[:, -1]
    if (h * e[:, None, None]).sum(0).mean() < 0:
        e = -e
    z = np.array([0, 0, 1.0])
    ax = np.cross(e, z)
    s, c = np.linalg.norm(ax), e @ z
    if s < 1e-14:
        R = np.eye(3)
    else:
        ax /= s
        K = np.array([[0, -ax[2], ax[1]], [ax[2], 0, -ax[0]], [-ax[1], ax[0], 0]])
        R = np.eye(3) + s * K + (1 - c) * K @ K
    hk = lambda k_: R @ h_stored(th, np.array(k_[0]), np.array(k_[1]))
    a = np.linalg.norm(h, axis=0)
    i = np.unravel_index(a.argmin(), a.shape)
    k0 = minimize(lambda k_: hk(k_)[2], [kx[i], ky[i]], method="Nelder-Mead",
                  options=dict(xatol=1e-12, fatol=1e-16)).x
    # true minimum and maximum of |h|
    amin = minimize(lambda k_: np.linalg.norm(hk(k_)), k0, method="Nelder-Mead",
                    options=dict(xatol=1e-12, fatol=1e-16)).fun
    j = np.unravel_index(a.argmax(), a.shape)
    amax = -minimize(lambda k_: -np.linalg.norm(hk(k_)), [kx[j], ky[j]], method="Nelder-Mead",
                     options=dict(xatol=1e-10, fatol=1e-14)).fun
    eps = 1e-3
    f = lambda dx, dy: hk([k0[0] + dx, k0[1] + dy])[2]
    f0 = f(0, 0)
    fxx, fyy = (f(eps, 0) - 2 * f0 + f(-eps, 0)) / eps**2, (f(0, eps) - 2 * f0 + f(0, -eps)) / eps**2
    aa = (fxx + fyy) / 2
    A_eff = (f(np.pi, np.pi) - f0) / (4 * aa)
    edge = (f(np.pi, 0) - f0) / aa
    s1 = (f(np.pi / 2, np.pi) - f(-np.pi / 2, np.pi)) / (4 * aa)
    s2 = (f(np.pi, np.pi / 2) - f(np.pi, -np.pi / 2)) / (4 * aa)
    m = lambda dx, dy: (lambda v_: v_[0] + 1j * v_[1])(hk([k0[0] + dx, k0[1] + dy]))
    mo = lambda dx, dy: (m(dx, dy) - m(-dx, -dy)) / 2
    dz = (mo(eps, 0) / eps - 1j * mo(0, eps) / eps) / 2
    dzb = (mo(eps, 0) / eps + 1j * mo(0, eps) / eps) / 2
    if abs(dzb) > abs(dz):        # other orientation: conjugate the transverse part
        mo_ = mo
        mo = lambda dx, dy: np.conj(mo_(dx, dy))
        dz, dzb = np.conj(dzb), np.conj(dz)
    b_eff = ((1 - mo(np.pi / 2, np.pi) / dz) / 2).real
    # T on a fine grid
    Lf = 1024
    k = np.arange(Lf) * 2 * np.pi / Lf
    kx, ky = np.meshgrid(k, k, indexing="ij")
    cc = th.reshape(3, 9)
    fs, dx, dy = [np.ones_like(kx)], [np.zeros_like(kx)], [np.zeros_like(kx)]
    for rx, ry in MODES:
        ph = kx * rx + ky * ry
        fs += [np.cos(ph), np.sin(ph)]
        dx += [-rx * np.sin(ph), rx * np.cos(ph)]
        dy += [-ry * np.sin(ph), ry * np.cos(ph)]
    hh, hx, hy = (np.einsum("am,mxy->axy", cc, np.array(v_)) for v_ in (fs, dx, dy))
    an = np.linalg.norm(hh, axis=0)
    n = hh / an
    nx, ny = (hx - n * (n * hx).sum(0)) / an, (hy - n * (n * hy).sum(0)) / an   # analytic derivatives
    E = ((nx**2).sum(0) + (ny**2).sum(0)).mean() * (2 * np.pi) ** 2 / (8 * np.pi)
    return amin / amax, E - 1, A_eff, edge, (fxx - fyy) / aa, s1, s2, b_eff, abs(dzb / dz)


def part1():
    say("1. closed form J(A,b) against midpoint grid, Richardson 1024/2048")
    for A in (0.1, 0.3, 0.45, 0.8, 2.0):
        j0, j1, j2 = jcoef(A)
        for b in (0.0, 0.4, 1.0):
            cf = math.pi * (j0 + j1 * b + j2 * b * b)
            rich = (4 * J_grid(A, b, 2048) - J_grid(A, b, 1024)) / 3
            say(f"   A={A} b={b}: closed {cf:.9f}  grid {rich:.9f}  diff {rich - cf:+.1e}")


def part2():
    say("2. minimum over all nine-harmonic q (least squares, grids 256/512 Richardson) against closed form")
    for A in (0.1, 0.3, 0.45, 0.5, 0.8, 2.0):
        k1, k2 = kappa_lsq(A, 0, 0, 256), kappa_lsq(A, 0, 0, 512)
        say(f"   A={A}: closed kappa {kappa_closed(A)[0]:.8f}  least squares {(4 * k2 - k1) / 3:.8f}")


def part3():
    say("3. A = 0, b = 1/2: J/pi (grid, Richardson) =",
        f"{(4 * J_grid(0.0, 0.5, 2048) - J_grid(0.0, 0.5, 1024)) / 3 / math.pi:.9f}", "(exact 1/2)")
    say("   closed form kappa(A) as A -> 0: " + ", ".join(f"{A:g}: {kappa_closed(A)[0]:.6f}" for A in (1e-2, 1e-4, 1e-6)))


def part4():
    say("4. explicit family, b = b*(A), mu = rho^2/2: T/r for rho = 0.2, 0.1, 0.05, 0.025 and kappa(A)")
    for A in (0.3, 0.4534, 0.5, 0.6):
        kA, bA = kappa_closed(A)
        row = []
        for rho in (0.2, 0.1, 0.05, 0.025):
            T, r, deg = family_T_r(A, bA, rho * rho / 2, rho)
            row.append(f"{T / r:.5f}")
        say(f"   A={A}: " + ", ".join(row) + f"   kappa(A) = {kA:.5f}")


def part5():
    say("5. stored optimiser minima (true r from refined min and max of |h|, T from a 1024 grid, analytic derivatives)")
    say("   r_true    T/r      A_eff    p(pi,0)  aniso     s1        s2       b_eff   nonconf")
    rows = sorted(stored_row(fn) for fn in glob.glob(os.path.join(HERE, "out_twoband_d1_r0.0*.npy")))
    for r_ in rows[:6]:
        say("   " + f"{r_[0]:.6f}  {r_[1] / r_[0]:.5f}  {r_[2]:.5f}  {r_[3]:.5f}  {r_[4]:+.1e}  {r_[5]:+.1e}  {r_[6]:+.1e}  "
            f"{r_[7]:.4f}  {r_[8]:.1e}")
    say("   same true r in the explicit family, best (b, mu), for A = A_eff of the stored minimum and A = 1/2")
    for r_ in rows[:2]:
        for A in (r_[2], 0.5):
            def obj(x):
                rho = math.sqrt(2 * max(2, 4 * A) * r_[0]) * x[2]
                T, r, _ = family_T_r(A, x[0], x[1] * rho * rho / 2, rho)
                return T / r + 1e4 * (r / r_[0] - 1) ** 2
            res = minimize(obj, [kappa_closed(A)[1], 1.0, 1.0], method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-10))
            rho = math.sqrt(2 * max(2, 4 * A) * r_[0]) * res.x[2]
            T, r, _ = family_T_r(A, res.x[0], res.x[1] * rho * rho / 2, rho)
            say(f"   target r={r_[0]:.6f}: A={A:.4f}  r={r:.6f}  T/r={T / r:.5f}  b={res.x[0]:.4f}")


def main():
    parts = {"1": part1, "2": part2, "3": part3, "4": part4, "5": part5}
    sel = [a for a in sys.argv[1:] if a in parts] or list(parts)
    for a in sel:
        parts[a]()
    if len(sel) == len(parts):
        with open(os.path.join(HERE, "out_check_kappa1.txt"), "w") as f:
            f.write("\n".join(OUT) + "\n")


if __name__ == "__main__":
    main()
