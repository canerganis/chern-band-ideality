"""Compare the saved displaced-orbital optima (out_offset_r*.npy, read only) with disp_theory.md.

For each saved optimum (27 hoppings + delta) this extracts, without using the theory:
  k0      the gap minimum, N the far-field direction (n at the maximum of |h|), tilt = angle(N, z)
  p_eff   = h.N and m_eff = tangential part of h, expanded in harmonics around k0
  a       Hessian scale of p_eff at k0 (and its anisotropy), A_eff, parity-odd part of p_eff
  rho*l   = |d_z m_eff(k0)|, non-conformal part, b_eff
and then tests
  (i)   delta is the exact stationary point of the quadratic: delta = -int j / int (n1^2+n2^2)
  (ii)  tilt -> 90 degrees
  (iii) |delta| sin(tilt) * pi * a / (rho l) -> 1            (Theorem D: delta_perp = rho l/(pi a))
  (iv)  min|h| * 2a / (rho l)^2 -> 1                          (core matching mu = rho^2 l^2/(2a))
  (v)   A_eff -> 0.654693, b_eff -> 0.311312                  (minimiser of the reduced problem)
  (vi)  |delta|/sqrt(r) -> sqrt(8 A*)/pi = 0.728474, T/r -> 0.000972705

Usage: python disp_optima.py          (writes out_disp_optima.txt)
"""
import glob
import math

import numpy as np
from scipy.optimize import minimize

HARM = [(0, 1), (1, -1), (1, 0), (1, 1)]          # order of twoband.basis(1, .)


def hval(c, kx, ky, der=0):
    """h and (optionally) its first derivatives; c has shape (3, 9)."""
    kx, ky = np.asarray(kx, float), np.asarray(ky, float)
    h = c[:, 0].reshape(3, *([1] * kx.ndim)) * np.ones_like(kx)
    hx, hy = np.zeros_like(h), np.zeros_like(h)
    for j, (rx, ry) in enumerate(HARM):
        ph = kx * rx + ky * ry
        cc, cs = c[:, 1 + 2 * j].reshape(3, *([1] * kx.ndim)), c[:, 2 + 2 * j].reshape(3, *([1] * kx.ndim))
        h = h + cc * np.cos(ph) + cs * np.sin(ph)
        hx = hx + rx * (-cc * np.sin(ph) + cs * np.cos(ph))
        hy = hy + ry * (-cc * np.sin(ph) + cs * np.cos(ph))
    return (h, hx, hy) if der else h


def analyse(y, L=1024):
    c, dl = y[:27].reshape(3, 9), y[27:]
    k = np.arange(L) * 2 * math.pi / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    h, hx, hy = hval(c, kx, ky, 1)
    e = np.sqrt((h**2).sum(0))
    n = h / e
    nx = (hx - n * (n * hx).sum(0)) / e
    ny = (hy - n * (n * hy).sum(0)) / e
    dA = (2 * math.pi / L) ** 2
    perp = (n[0] ** 2 + n[1] ** 2).sum() * dA
    j = np.array([(n[0] * nx[1] - n[1] * nx[0]).sum(), (n[0] * ny[1] - n[1] * ny[0]).sum()]) * dA
    zxn = np.array([-n[1], n[0], 0 * e])
    vx, vy = nx + dl[0] * zxn, ny + dl[1] * zxn
    nvy = np.cross(n, vy, axis=0)
    T = min(((vx + nvy) ** 2).sum(), ((vx - nvy) ** 2).sum()) * dA / (8 * math.pi)
    # extrema of |h|, refined
    f = lambda s: lambda q: s * float((hval(c, q[0], q[1]) ** 2).sum())
    i0 = np.unravel_index(e.argmin(), e.shape)
    i1 = np.unravel_index(e.argmax(), e.shape)
    k0 = minimize(f(1), [k[i0[0]], k[i0[1]]], method="Nelder-Mead", options=dict(xatol=1e-13, fatol=1e-30)).x
    kM = minimize(f(-1), [k[i1[0]], k[i1[1]]], method="Nelder-Mead", options=dict(xatol=1e-13, fatol=1e-30)).x
    hmin, hmax = np.linalg.norm(hval(c, *k0)), np.linalg.norm(hval(c, *kM))
    N = hval(c, *kM) / hmax
    tilt = math.degrees(math.acos(abs(N[2])))
    med = math.degrees(np.median(np.arccos(np.abs(n[2]))))
    # frame: e3 = N, e2 along z x N (direction of precession), e1 = e2 x e3
    e2 = np.cross([0, 0, 1.0], N); e2 /= np.linalg.norm(e2)
    e1 = np.cross(e2, N)
    # harmonics around k0: exact least squares on a small grid
    kk = (np.arange(8) + 0.5) * 2 * math.pi / 8 - math.pi
    X, Y = np.meshgrid(kk, kk, indexing="ij")
    hh = hval(c, k0[0] + X, k0[1] + Y)
    cx, cy, sx, sy = np.cos(X), np.cos(Y), np.sin(X), np.sin(Y)
    names = ["1", "cx", "cy", "cxcy", "sxsy", "sx", "sy", "sxcy", "cxsy"]
    Bm = np.array([np.ones_like(X), cx, cy, cx * cy, sx * sy, sx, sy, sx * cy, cx * sy]).reshape(9, -1).T
    fit = lambda g: dict(zip(names, np.linalg.lstsq(Bm, g.ravel(), rcond=None)[0]))
    pe = fit(np.tensordot(N, hh, 1))
    me = fit(np.tensordot(e1, hh, 1) + 1j * np.tensordot(e2, hh, 1))
    # p_eff: Hessian at k0
    pxx, pyy, pxy = -(pe["cx"] + pe["cxcy"]), -(pe["cy"] + pe["cxcy"]), -pe["sxsy"]
    a = (pxx + pyy) / 2
    aniso = math.hypot((pxx - pyy) / 2, pxy) / a
    A_eff = -(pe["cx"] + pe["cy"]) / (2 * a)
    odd_p = math.sqrt(sum(pe[s] ** 2 for s in ("sx", "sy", "sxcy", "cxsy"))) / a
    # m_eff: d_z and d_zbar at k0 (first derivatives come from the odd harmonics)
    mx, my = me["sx"] + me["sxcy"], me["sy"] + me["cxsy"]
    dz, dzb = (mx - 1j * my) / 2, (mx + 1j * my) / 2
    if abs(dzb) > abs(dz):                       # opposite orientation: mirror
        dz, dzb, my_sign = dzb, dz, -1
    else:
        my_sign = 1
    rl = abs(dz)
    nonconf = abs(dzb) / abs(dz)
    b_eff = ((me["sxcy"] + my_sign * (-1j) * me["cxsy"]) / (mx + my_sign * (-1j) * my)).real
    even_m = math.sqrt(sum(abs(me[s]) ** 2 for s in ("1", "cx", "cy", "cxcy", "sxsy"))) / rl
    r = hmin / hmax
    dn = np.linalg.norm(dl)
    sin_t = math.sqrt(1 - N[2] ** 2)
    return dict(r=r, T=T, T_over_r=T / r, tilt=tilt, median_polar=med,
                delta_stationarity=float(np.linalg.norm(dl + j / perp) / dn),
                dperp_ratio=dn * sin_t * math.pi * a / rl, core_ratio=hmin * 2 * a / rl**2,
                A_eff=A_eff, b_eff=b_eff, aniso=aniso, odd_p=odd_p, nonconf=nonconf, even_m=even_m,
                P_over_a=hmax / a, delta_over_sqrt_r=dn / math.sqrt(r),
                pred_delta_over_sqrt_r=math.sqrt(2 * (hmax / a)) / math.pi)


if __name__ == "__main__":
    files = sorted(glob.glob("out_offset_r*.npy"), key=lambda s: -float(s[len("out_offset_r"):-4]))
    out = open("out_disp_optima.txt", "w")
    keys = None
    for fn in files:
        res = analyse(np.load(fn))
        if keys is None:
            keys = list(res)
            line = "file".ljust(24) + " ".join(k[:12].rjust(12) for k in keys)
            print(line); out.write(line + "\n")
        line = fn.ljust(24) + " ".join(f"{res[k]:12.6g}" for k in keys)
        print(line, flush=True); out.write(line + "\n")
    out.write("columns: " + ", ".join(keys) + "\n")
    out.close()
