"""Re-solve the displaced-orbital optimum, save it, and verify T independently.

Independent check: build the position-aware Bloch vector n~(k) = R_z(k.delta) n(k)
explicitly and differentiate it by central finite differences (no use of the
analytic correction terms in offset.py). Also reports T on 2L and 4L grids.

Usage: python offset_check.py
"""
import json
import math

import numpy as np
import torch

import offset as off
import twoband as tb

torch.set_default_dtype(torch.float64)


def hvec(c, kx, ky):
    out, j = np.zeros((3,) + kx.shape), 1
    out += c[:, 0][:, None, None]
    for rx in range(-1, 2):
        for ry in range(-1, 2):
            if (rx > 0) or (rx == 0 and ry > 0):
                ph = kx * rx + ky * ry
                out += c[:, j][:, None, None] * np.cos(ph) + c[:, j + 1][:, None, None] * np.sin(ph)
                j += 2
    return out


def ntilde(c, dl, kx, ky):
    h = hvec(c, kx, ky)
    n = h / np.sqrt((h**2).sum(0))
    a = kx * dl[0] + ky * dl[1]
    return np.array([np.cos(a) * n[0] - np.sin(a) * n[1], np.sin(a) * n[0] + np.cos(a) * n[1], n[2]])


def fd_T(theta, L, eps=1e-5):
    c, dl = theta[:27].reshape(3, 9), theta[27:]
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    n = ntilde(c, dl, kx, ky)
    nx = (ntilde(c, dl, kx + eps, ky) - ntilde(c, dl, kx - eps, ky)) / (2 * eps)
    ny = (ntilde(c, dl, kx, ky + eps) - ntilde(c, dl, kx, ky - eps)) / (2 * eps)
    trg = ((nx**2).sum(0) + (ny**2).sum(0)) / 4
    om = (n * np.cross(nx, ny, axis=0)).sum(0) / 2
    C = 2 * math.pi * om.mean()
    h = hvec(c, kx, ky)
    e = np.sqrt((h**2).sum(0))
    return 2 * math.pi * trg.mean() - abs(C), C, e.min() / e.max(), (trg - np.sign(C) * om).max()


def main():
    L = 96
    B = tb.basis(1, L)
    rows = []
    for r0 in (0.9, 0.6, 0.3, 0.15, 0.06, 0.03):
        off.FREE = False
        x = tb.solve(np.concatenate([off.base(), [0.0, 0.0]]), r0, B)
        off.FREE = True
        best = None
        for s in (0.5, 0.35, 0.7):
            d0 = s * math.sqrt(r0)
            y = tb.solve(np.concatenate([x[:27], [d0, d0]]), r0, B)
            T, C, r, sup = fd_T(y, 4 * L)
            if abs(abs(C) - 1) < 1e-3 and (best is None or T < best[0]):
                best = (T, C, r, sup, y)
        Ts, _, rs, _ = fd_T(x, 4 * L)
        if best is None:
            print(f"r0={r0}: no degree-1 solution with offset; same site T={Ts:.5f} r={rs:.4f}", flush=True)
            continue
        T, C, r, sup, y = best
        T2 = fd_T(y, 2 * L)[0]
        row = dict(r0=r0, same_site_T=Ts, same_site_r=rs, T=T, T_2L=T2, r=r, C=C, delta=[float(y[27]), float(y[28])],
                   T_over_r=T / r, gain=Ts / T, sup_density=float(sup))
        rows.append(row)
        np.save(f"out_offset_r{r0}.npy", y)
        print(json.dumps(row), flush=True)
    json.dump(rows, open("out_offset_check.json", "w"), indent=1)


if __name__ == "__main__":
    main()
