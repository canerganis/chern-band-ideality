"""Scan of the displaced-orbital reduced constant over the 3-parameter p family.

p = (A+1) - A(cx+cy) - (1-A) cx cy + s1 sx (1-cy) + s2 sy (1-cx)   (p(0)=0, grad=0, Hess=I)
kappa_disp = (P/pi) (J_min(p) - 1), J_min by least squares over q (9 complex harmonics).
"""
import math, sys
import numpy as np
from scipy.optimize import minimize


def setup(L):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    x, y = np.meshgrid(k, k, indexing="ij")
    f, d1, d2, f0, g1, g2 = [np.ones_like(x)], [np.zeros_like(x)], [np.zeros_like(x)], [1.0], [0.0], [0.0]
    for rx in range(-1, 2):
        for ry in range(-1, 2):
            if (rx > 0) or (rx == 0 and ry > 0):
                ph = x * rx + y * ry
                f += [np.cos(ph), np.sin(ph)]; d1 += [-rx * np.sin(ph), rx * np.cos(ph)]; d2 += [-ry * np.sin(ph), ry * np.cos(ph)]
                f0 += [1.0, 0.0]; g1 += [0.0, rx]; g2 += [0.0, ry]
    dz = lambda a, b: (a - 1j * b) / 2
    f0, g1, g2 = np.array(f0, complex), np.array(g1, complex), np.array(g2, complex)
    Cm = np.array([f0, dz(g1, g2), np.conj(dz(g1.real, g2.real))])
    c0 = np.linalg.lstsq(Cm, np.array([0, 1, 0], complex), rcond=None)[0]
    Z = np.linalg.svd(Cm)[2][3:].conj().T
    return dict(L=L, x=x, y=y, f=np.array(f), dzf=dz(np.array(d1), np.array(d2)), c0=c0, Z=Z, dz=dz)


def kappa(v, S, same=False):
    A, s1, s2 = v
    cx, cy, sx, sy = np.cos(S["x"]), np.cos(S["y"]), np.sin(S["x"]), np.sin(S["y"])
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy + s1 * sx * (1 - cy) + s2 * sy * (1 - cx)
    if p.min() <= 0:
        return 1e3 * (1 - p.min())
    px = A * sx + (1 - A) * sx * cy + s1 * cx * (1 - cy) + s2 * sy * sx
    py = A * sy + (1 - A) * cx * sy + s1 * sx * sy + s2 * cy * (1 - cx)
    G = (S["dzf"] * p - S["f"] * S["dz"](px, py)) / p**2
    M = G.reshape(9, -1).T * (2 * math.pi / S["L"])
    yv = np.linalg.lstsq(M @ S["Z"], -M @ S["c0"], rcond=None)[0]
    J = np.linalg.norm(M @ (S["c0"] + S["Z"] @ yv)) ** 2
    return p.max() / math.pi * (J if same else J - 1)


if __name__ == "__main__":
    S = setup(192)
    best = []
    for A in np.linspace(0.45, 0.95, 11):
        for s1 in np.linspace(-0.4, 0.4, 9):
            for s2 in np.linspace(-0.4, 0.4, 9):
                best.append((kappa((A, s1, s2), S), A, s1, s2))
    best.sort()
    print("coarse best:", [tuple(round(float(z), 5) for z in b) for b in best[:5]], flush=True)
    S2 = setup(384)
    for b in best[:3]:
        res = minimize(kappa, b[1:], args=(S2,), method="Nelder-Mead", options=dict(xatol=1e-5, fatol=1e-9, maxiter=400))
        k1, k2 = kappa(res.x, S2), kappa(res.x, setup(768))
        print("refined:", np.round(res.x, 5), "kappa_disp(384, 768, extrap) =", k1, k2, k2 + (k2 - k1) / 3, " same-site kappa there:", kappa(res.x, S2, True), flush=True)
