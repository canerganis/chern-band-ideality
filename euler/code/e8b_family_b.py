"""E8b: same as e8, coefficient b from argv (Astra round 4, finding 19). The pure 31/48 family lift H = -h h^T at the r_E values of the e3 runs (analytic derivatives, periodic trapezoid).
T_E/sqrt(r_E) = T/r for this family exactly (r_E = r^2, T_E = T). Compare with the e3 optimiser results."""
import math, numpy as np
import sys
b = eval(sys.argv[1]) if len(sys.argv) > 1 else 11 / 32  # family coefficient; 11/32 is Proposition S
def fam(rho, L):
    k = np.arange(L) * 2 * np.pi / L
    X, Y = np.meshgrid(k, k, indexing="ij")
    cx, cy, sx, sy = np.cos(X), np.cos(Y), np.sin(X), np.sin(Y)
    p = 1.5 - (cx + cy) / 2 - cx * cy / 2
    px = sx / 2 + sx * cy / 2; py = sy / 2 + cx * sy / 2
    qr = (1 - b) * sx + b * sx * cy; qi = (1 - b) * sy + b * sy * cx
    qrx = (1 - b) * cx + b * cx * cy; qry = -b * sx * sy
    qix = -b * sy * sx; qiy = (1 - b) * cy + b * cy * cx
    h = np.stack([rho * qr, rho * qi, p - rho ** 2 / 2])
    hx = np.stack([rho * qrx, rho * qix, px]); hy = np.stack([rho * qry, rho * qiy, py])
    n2 = (h ** 2).sum(0)
    g = ((hx ** 2).sum(0) - (h * hx).sum(0) ** 2 / n2 + (hy ** 2).sum(0) - (h * hy).sum(0) ** 2 / n2) / n2
    E = g.sum() * (2 * np.pi / L) ** 2
    T = E / (8 * np.pi) - 1
    r = math.sqrt(n2.min() / n2.max())
    return T, r
for target in [0.04, 0.01, 0.0025, 0.000625, 1e-4]:
    lo, hi = 1e-3, 1.5
    for _ in range(50):
        mid = (lo + hi) / 2
        _, r = fam(mid, 256)
        if r * r < target: lo = mid
        else: hi = mid
    rho = (lo + hi) / 2
    out = []
    for L in (512, 1024):
        T, r = fam(rho, L); out.append(T / r)
    print(f"r_E={target:<9} rho={rho:.4f} family T_E/sqrt(r_E) = {out[0]:.4f} (L=512), {out[1]:.4f} (L=1024)", flush=True)
