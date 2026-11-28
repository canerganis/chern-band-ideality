"""Test: is the J = 1 limit object the lowest-Landau-level density on the torus?
p_inf(k) = sum_{r,s} (-1)^(rs+r+s) exp(-pi (r^2+s^2)/2) exp(i(r x + s y))   (one flux quantum, zero at k = 0).
Checks: p_inf(0) = 0, p_inf > 0 elsewhere, Laplacian of ln p_inf = -1/pi, and J - 1 for the
truncation of p_inf to range d with the least-squares q of range d.

Usage: python lll_test.py
"""
import math
import numpy as np


def coef(r, s):
    return (-1) ** (r * s + r + s) * math.exp(-math.pi * (r * r + s * s) / 2)


def p_trunc(x, y, d, R=12):
    """Truncation to |r|,|s| <= d, constant fixed so that p(0) = 0; returns p, p_x, p_y, Hessian scale."""
    p = np.zeros_like(x); px = np.zeros_like(x); py = np.zeros_like(x); p0 = 0.0; hxx = 0.0
    for r in range(-d, d + 1):
        for s in range(-d, d + 1):
            if r == 0 and s == 0:
                continue
            c = coef(r, s)
            ph = r * x + s * y
            p += c * np.cos(ph); px += -c * r * np.sin(ph); py += -c * s * np.sin(ph)
            p0 += c; hxx += -c * r * r
    return (p - p0) / hxx, px / hxx, py / hxx


def Jm1(d, L):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    x, y = np.meshgrid(k, k, indexing="ij")
    p, px, py = p_trunc(x, y, d)
    pz = (px - 1j * py) / 2
    modes = [(r, s) for r in range(-d, d + 1) for s in range(-d, d + 1) if (r > 0) or (r == 0 and s > 0)]
    G = np.array([((r - 1j * s) / 2 * np.cos(r * x + s * y) * p - np.sin(r * x + s * y) * pz) / p**2 for r, s in modes]).reshape(len(modes), -1).T
    w = (2 * math.pi / L) ** 2
    t = -np.ones(G.shape[0], complex) / (2 * math.pi)
    C = np.array([[(r - 1j * s) / 2 for r, s in modes], [(r + 1j * s) / 2 for r, s in modes]])
    K = np.block([[G.conj().T @ G * w, C.conj().T], [C, np.zeros((2, 2))]])
    a = np.linalg.solve(K, np.concatenate([G.conj().T @ t * w, [1, 0]]))[:len(modes)]
    return float((np.abs(G @ a - t) ** 2).sum() * w), p.min(), p.max()


if __name__ == "__main__":
    full = sum(coef(r, s) for r in range(-12, 13) for s in range(-12, 13))
    print("sum of all coefficients (p_inf(0), should be 0):", full)
    L = 256
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    x, y = np.meshgrid(k, k, indexing="ij")
    p, px, py = p_trunc(x, y, 10)
    lap = np.zeros_like(x)
    for r in range(-10, 11):
        for s in range(-10, 11):
            if r or s:
                lap += -coef(r, s) * (r * r + s * s) * np.cos(r * x + s * y)
    hxx = sum(-coef(r, s) * r * r for r in range(-10, 11) for s in range(-10, 11))
    lap /= hxx
    lapln = lap / p - (px**2 + py**2) / p**2
    print(f"p_inf: min={p.min():.3e} max={p.max():.5f}  Laplacian ln p: min={lapln.min():.8f} max={lapln.max():.8f}  -1/pi={-1 / math.pi:.8f}")
    for d in (1, 2, 3):
        for L in (192, 384):
            res, mn, mx = Jm1(d, L)
            print(f"d={d} L={L}: truncated p_inf: J-1={res:.4e} min p={mn:.2e} max p={mx:.5f}  tail exp(-pi(d+1)^2)={math.exp(-math.pi * (d + 1) ** 2):.2e}")
