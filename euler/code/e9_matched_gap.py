"""The families b = 11/32 and b = 7/20 against the two local search models at matched gap ratio.
The gap ratio of a search model is known only to lie in an interval (e3_certify.py), so the families are
evaluated at both ends of that interval and at one point inside. T_E of the search models: e3_grid.py.
Floating point, analytic derivatives, periodic trapezoid rule. usage: python e9_matched_gap.py"""
import math, numpy as np

def fam(rho, b, L):
    k = np.arange(L) * 2 * np.pi / L
    X, Y = np.meshgrid(k, k, indexing="ij")
    cx, cy, sx, sy = np.cos(X), np.cos(Y), np.sin(X), np.sin(Y)
    p = 1.5 - (cx + cy) / 2 - cx * cy / 2
    h = np.stack([rho * ((1 - b) * sx + b * sx * cy), rho * ((1 - b) * sy + b * sy * cx), p - rho ** 2 / 2])
    hx = np.stack([rho * ((1 - b) * cx + b * cx * cy), -rho * b * sy * sx, sx / 2 + sx * cy / 2])
    hy = np.stack([-rho * b * sx * sy, rho * ((1 - b) * cy + b * cy * cx), sy / 2 + cx * sy / 2])
    n2 = (h ** 2).sum(0)
    g = ((hx ** 2).sum(0) - (h * hx).sum(0) ** 2 / n2 + (hy ** 2).sum(0) - (h * hy).sum(0) ** 2 / n2) / n2
    return g.sum() * (2 * np.pi / L) ** 2 / (8 * np.pi) - 1, n2.min() / n2.max()

for name, b in (("11/32", 11 / 32), ("7/20", 7 / 20)):
    for Ts, points in ((0.10322828, (0.03971, 0.0401, 0.04052)), (0.05706430, (0.00979, 0.0099, 0.00999))):
        for t in points:
            lo, hi = 1e-3, 1.5
            for _ in range(34):
                m = (lo + hi) / 2
                if fam(m, b, 256)[1] < t: lo = m
                else: hi = m
            T, r = fam((lo + hi) / 2, b, 512)
            print(f"b={name} r_E={r:.5f} family T_E={T:.5f} T_E/sqrt(r_E)={T / math.sqrt(r):.4f} search T_E={Ts:.5f} family/search={T / Ts:.3f}", flush=True)
