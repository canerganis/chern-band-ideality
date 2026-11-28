"""Free optimisation with displaced orbitals, range d = 1 or 2.

Variables: all harmonics of h (as in twoband.py). The displacement delta is eliminated
exactly (Lemma 0 of disp_theory.md): with j_i = n1 d_i n2 - n2 d_i n1 and m = n1^2 + n2^2,
    E(delta) = E0 + (pi/2) (2 delta.<j> + |delta|^2 <m>),  minimum at delta = -<j>/<m>.
Seeds: the proven families. d = 1: h = tilt(rho q, p - rho^2/2) at (A*, b*);
d = 2: the same field times (w + rho^2), A = 0.6561, b = 0.3110.

Usage: python twoband_disp.py d [L]
"""
import math
import sys

import numpy as np
import torch
from scipy.optimize import minimize

import twoband as tb
from verify_disp import pq

SC = 1.0


def measure(theta, B):
    f, fx, fy = B
    c = theta.reshape(3, f.shape[0])
    h = torch.einsum("am,mxy->axy", c, f)
    hx = torch.einsum("am,mxy->axy", c, fx)
    hy = torch.einsum("am,mxy->axy", c, fy)
    a = h.norm(dim=0)
    n = h / a
    nx = (hx - n * (n * hx).sum(0)) / a
    ny = (hy - n * (n * hy).sum(0)) / a
    E0 = 2 * math.pi * 0.25 * ((nx**2).sum(0) + (ny**2).sum(0)).mean()
    jx = (n[0] * nx[1] - n[1] * nx[0]).mean()
    jy = (n[0] * ny[1] - n[1] * ny[0]).mean()
    m = (n[0] ** 2 + n[1] ** 2).mean()
    E = E0 - 2 * math.pi * 0.25 * (jx**2 + jy**2) / m
    deg = 2 * math.pi * 0.5 * (n * torch.linalg.cross(nx, ny, dim=0)).sum(0).mean()
    amin = a.min() * ((a.min() / a) ** tb.P).mean() ** (-1 / tb.P)
    amax = a.max() * ((a / a.max()) ** tb.P).mean() ** (1 / tb.P)
    return E, deg, amin / amax, a.min() / a.max(), E0, (-jx / m, -jy / m)


def solve(theta, r0, B, maxiter=200):
    def val(x, i):
        t = torch.tensor(x, requires_grad=True)
        out = measure(t, B)
        v = (out[0] - 1) * SC if i == 0 else (out[2] - r0 if i == 2 else out[1].abs() - 0.97)
        v.backward()
        return v.item(), t.grad.numpy()

    cons = [dict(type="ineq", fun=lambda x: val(x, 2)[0], jac=lambda x: val(x, 2)[1]),
            dict(type="ineq", fun=lambda x: val(x, 1)[0], jac=lambda x: val(x, 1)[1]),
            dict(type="eq", fun=lambda x: float(x @ x) - float(theta @ theta), jac=lambda x: 2 * x)]
    res = minimize(lambda x: val(x, 0)[0], theta, jac=lambda x: val(x, 0)[1], method="SLSQP",
                   constraints=cons, options=dict(maxiter=maxiter, ftol=1e-15))
    return res.x, f"{res.nit},status={res.status}"


def seed(d, rho, L):
    A, b = (0.6546932706, 0.3113120494) if d == 1 else (0.6561, 0.3110)
    k = np.arange(L) * 2 * math.pi / L
    x, y = np.meshgrid(k, k, indexing="ij")
    p, q = pq(x, y, A, b)
    h = np.stack([p - rho**2 / 2, rho * q.imag, -rho * q.real])  # far field on the equator
    if d == 2:
        h = (np.cos(x / 2) ** 2 * np.cos(y / 2) ** 2 + rho**2) * h
    return h


if __name__ == "__main__":
    d = int(sys.argv[1])
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 512
    B, B2 = tb.basis(d, L), tb.basis(d, 2 * L)
    F = B[0].numpy().reshape(B[0].shape[0], -1).T
    for rho in (0.2, 0.14, 0.1, 0.07, 0.05, 0.035):
        h = seed(d, rho, L)
        c = np.linalg.lstsq(F, h.reshape(3, -1).T, rcond=None)[0]
        theta = c.T.ravel()
        with torch.no_grad():
            E, deg, rs, r, E0, dl = [v if isinstance(v, tuple) else float(v) for v in measure(torch.tensor(theta), B2)]
        print(f"d={d} rho={rho} seed: fit={float(np.abs(F @ c - h.reshape(3, -1).T).max()):.1e} deg={deg:+.4f} "
              f"r={r:.5f} T/r={(E - 1) / r:.4e} same-site T/r={(E0 - 1) / r:.4f} delta=({float(dl[0]):+.4f},{float(dl[1]):+.4f})", flush=True)
        xo, nit = solve(theta, rs, B)
        with torch.no_grad():
            E, deg, rs2, r2, E0, dl = [v if isinstance(v, tuple) else float(v) for v in measure(torch.tensor(xo), B2)]
        print(f"d={d} rho={rho} optimised ({nit} it): deg={deg:+.4f} r={r2:.5f} T={E - 1:.4e} T/r={(E - 1) / r2:.4e} "
              f"same-site T/r={(E0 - 1) / r2:.4f} delta=({float(dl[0]):+.4f},{float(dl[1]):+.4f})", flush=True)
        np.save(f"out_twoband_disp_d{d}_rho{rho}.npy", xo)
