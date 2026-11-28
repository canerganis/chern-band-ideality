"""Finite-r optimum in the parity-symmetric (but not C4-symmetric) tilted family.

Untilted model: h0 = (Re Q, Im Q, p - mu),
  p = ax (1 - cos x) + ay (1 - cos y) + (1 - ax)(1 - cos x cos y) + g sin x sin y      (even)
  Q = c1 sin x + c2 sin y + c3 sin x cos y + c4 cos x sin y, c_i complex                (odd)
h = R_y(90 deg) h0, delta = exact minimiser of the quadratic T(delta). mu is fixed by the gap
ratio: min|h| = mu at k = 0 and max|h| = 2(ax+ay) - mu at (pi, pi) (both are critical points by
parity; that they are the global extrema is checked on a grid at the end).
11 free real parameters. The C4-symmetric family of disp_subfamily.py is the subset
ax = ay = A, g = 0, c1 = rho(1-b), c2 = i c1, c3 = rho b, c4 = i c3.

Purpose: disp_subfamily.py approaches kappa_disp from above, the 27-parameter optimiser
(offset_cont.py) from below. This script tests that the difference is C4 breaking and follows
the lower branch to smaller r. Values are upper bounds on T*(r).

Usage (one gap ratio per call, each a few minutes; appends to out_disp_subfamily2.txt and saves
the parameters to out_disp_subfamily2_r<r0>.npy; the optional second argument is the r0 of a
previous call used as the starting point, ):
    python disp_subfamily2.py 0.0028178
    python disp_subfamily2.py 0.001 0.0028178
    python disp_subfamily2.py 0.0003 0.001
    python disp_subfamily2.py 0.0001 0.0003
"""
import math

import numpy as np
from scipy.optimize import minimize

KAPPA = 0.000972704996761711
A_STAR, B_STAR = 0.654693270624064, 0.311312049377753


def fields(x, y, par, mu):
    ax, ay, g = par[:3]
    c = par[3:11:2] + 1j * par[4:11:2]
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    axy = 1 - ax
    p = ax * (1 - cx) + ay * (1 - cy) + axy * (1 - cx * cy) + g * sx * sy - mu
    px = ax * sx + axy * sx * cy + g * cx * sy
    py = ay * sy + axy * cx * sy + g * sx * cy
    Q = c[0] * sx + c[1] * sy + c[2] * sx * cy + c[3] * cx * sy
    Qx = c[0] * cx + c[2] * cx * cy - c[3] * sx * sy
    Qy = c[1] * cy - c[2] * sx * sy + c[3] * cx * cy
    return p, px, py, Q, Qx, Qy


def measure(par, r0, L=None, rows=256):
    mu = 2 * (par[0] + par[1]) * r0 / (1 + r0)
    rho = math.sqrt(abs(par[3:11] @ par[3:11]) / 2)
    if L is None:
        L = int(max(384, 2 * math.ceil(10 / rho)))
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    dA = (2 * math.pi / L) ** 2
    Ep = Em = perp = jx = jy = 0.0
    for i0 in range(0, L, rows):
        x, y = np.meshgrid(k[i0:i0 + rows], k, indexing="ij")
        p, px, py, Q, Qx, Qy = fields(x, y, par, mu)
        h = np.array([p, Q.imag, -Q.real])
        hx = np.array([px, Qx.imag, -Qx.real])
        hy = np.array([py, Qy.imag, -Qy.real])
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
    T = min(Ep, Em) - (jx**2 + jy**2) / (8 * math.pi * perp)
    return T, np.array([-jx / perp, -jy / perp]), mu


def gap_ratio(par, mu, L=1024):
    kk = np.arange(L) * 2 * math.pi / L
    x, y = np.meshgrid(kk, kk, indexing="ij")
    p, _, _, Q, _, _ = fields(x, y, par, mu)
    e = np.sqrt(np.abs(Q) ** 2 + p**2)
    return e.min() / e.max()


def sym_start(r0, rho, A, b):
    return np.array([A, A, 0.0, rho * (1 - b), 0, 0, rho * (1 - b), rho * b, 0, 0, rho * b])


if __name__ == "__main__":
    import os
    import sys
    r0 = float(sys.argv[1])
    out = open("out_disp_subfamily2.txt", "a")

    def say(s):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    if os.path.getsize("out_disp_subfamily2.txt") == 0:
        say(f"kappa_disp = {KAPPA:.6e}; 27-parameter optimiser (out_offset_cont.json): T/r = 9.2837e-4 at r = 0.0028178")
        say("r0, r (grid), T/r symmetric start, T/r optimised, same at doubled grid, T/r - kappa, (T/r - kappa)/r, "
            "|delta|/sqrt(r), ax, ay, g, pyy/pxx, evals")
    rho = math.sqrt(8 * A_STAR * r0)
    start = sym_start(r0, rho, A_STAR, B_STAR)
    if len(sys.argv) > 2:                         # continuation: keep shape, rescale the q part
        prev = float(sys.argv[2])
        cont = np.load(f"out_disp_subfamily2_r{prev}.npy")
        cont[3:] *= math.sqrt(r0 / prev)
    else:
        cont = start

    # optimisation variables: (ax, ay, g, Q coefficients in units of the core-matched scale
    # sqrt(2 mu a)), so that changing ax, ay keeps the core matched (removes the stiff coupling)
    def to_par(z):
        mu_, a_ = 2 * (z[0] + z[1]) * r0 / (1 + r0), 1 + (z[1] - z[0]) / 2
        return np.concatenate([z[:3], z[3:] * math.sqrt(2 * mu_ * a_)])

    def from_par(p_):
        mu_, a_ = 2 * (p_[0] + p_[1]) * r0 / (1 + r0), 1 + (p_[1] - p_[0]) / 2
        return np.concatenate([p_[:3], p_[3:] / math.sqrt(2 * mu_ * a_)])

    f = lambda z: measure(to_par(z), r0)[0] / r0 * 1e3
    nfev = 0

    # The landscape is badly conditioned (core matching is stiffer than the shape parameters by
    # a factor of order 1/r), and plain BFGS stalls. Precondition with a finite-difference Hessian.
    def fd_hessian(z0):
        n, st = len(z0), np.concatenate([np.full(3, 1e-3), np.full(len(z0) - 3, 1e-4)])
        f0, H = f(z0), np.zeros((len(z0), len(z0)))
        fp = [f(z0 + st[i] * np.eye(n)[i]) for i in range(n)]
        fm = [f(z0 - st[i] * np.eye(n)[i]) for i in range(n)]
        for i in range(n):
            H[i, i] = (fp[i] - 2 * f0 + fm[i]) / st[i] ** 2
            for k in range(i):
                fpp = f(z0 + st[i] * np.eye(n)[i] + st[k] * np.eye(n)[k])
                H[i, k] = H[k, i] = (fpp - fp[i] - fp[k] + f0) / (st[i] * st[k])
        return H, 1 + 2 * n + n * (n - 1) // 2

    z = from_par(cont)
    for sweep in range(3):
        H, ne = fd_hessian(z)
        nfev += ne
        wv, V = np.linalg.eigh(H)
        M = V / np.sqrt(np.clip(wv, 10.0, None))
        res = minimize(lambda y: f(z + M @ y), np.zeros(len(z)), method="BFGS", options=dict(gtol=1e-6, eps=1e-4, maxiter=40))
        nfev += res.nfev
        z = z + M @ res.x
    res.nfev = nfev
    res.x = z
    par = to_par(res.x)
    np.save(f"out_disp_subfamily2_r{r0}.npy", par)
    T, d, mu = measure(par, r0)
    rho_e = math.sqrt(abs(par[3:11] @ par[3:11]) / 2)
    T2 = measure(par, r0, L=2 * int(max(384, 2 * math.ceil(10 / rho_e))))[0]
    r = gap_ratio(par, mu)
    say(f"{r0:.7f} {r:.7f} {measure(start, r0)[0] / r0:.6e} {T / r:.6e} {T2 / r:.6e} {T / r - KAPPA:+.3e} {(T / r - KAPPA) / r:+.5f} "
        f"{np.linalg.norm(d) / math.sqrt(r):.6f} {par[0]:.6f} {par[1]:.6f} {par[2]:+.2e} "
        f"{(par[1] + 1 - par[0]):.6f} {res.nfev}")
    say("   q coefficients / rho: " + " ".join(f"{z:+.5f}" for z in par[3:] / rho))
    out.close()
