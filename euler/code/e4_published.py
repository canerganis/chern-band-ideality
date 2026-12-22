"""E4: (T_E, r_E) for published square-lattice three-band Euler models (euler_models.py),
plus the Bouhon-Slager family swept towards its gap closing.

T_E = (1/8pi) int |grad n|^2 - |deg n|, n = eigenvector of the isolated band,
r_E = min gap of the isolated band to its neighbour / total width.
Energy by gauge-free overlaps (Richardson s = 1, 2), degree by plaquette solid angles.
"""
import numpy as np
from euler_models import H_unal, H_bouhon_slager, H_flat_euler

def grid_H(Hf, L, **kw):
    k = 2 * np.pi * np.arange(L) / L
    KX, KY = np.meshgrid(k, k, indexing="ij")
    H = np.zeros((L, L, 3, 3))
    for i in range(L):
        for j in range(L):
            H[i, j] = Hf(KX[i, j], KY[i, j], **kw)
    return H

def grid_H_vec(Hf, L, **kw):
    k = 2 * np.pi * np.arange(L) / L
    KX, KY = np.meshgrid(k, k, indexing="ij")
    try:
        M = Hf(KX, KY, **kw)  # may broadcast
        M = np.asarray(M)
        if M.shape == (3, 3, L, L):
            return np.moveaxis(M, (0, 1), (2, 3))
    except Exception:
        pass
    return grid_H(Hf, L, **kw)

def analyse(H, band):
    w, V = np.linalg.eigh(H)
    n = V[..., :, band]
    L = n.shape[0]
    def trg(s):
        ox = (n * np.roll(n, -s, 0)).sum(-1); oy = (n * np.roll(n, -s, 1)).sum(-1)
        return ((1 - ox ** 2).sum() + (1 - oy ** 2).sum()) / s ** 2
    E = (4 * trg(1) - trg(2)) / 3 / (2 * np.pi)
    # degree
    m = n.copy()
    for j in range(1, L):
        if (m[0, j] * m[0, j - 1]).sum() < 0: m[0, j] *= -1
    for i in range(1, L):
        s = np.sign((m[i] * m[i - 1]).sum(-1)); s[s == 0] = 1
        m[i] *= s[:, None]
    a = m; b = np.roll(m, -1, 0); c = np.roll(b, -1, 1); d = np.roll(m, -1, 1)
    def tri(p, q, r):
        num = (p * np.cross(q, r)).sum(-1); den = 1 + (p * q).sum(-1) + (q * r).sum(-1) + (r * p).sum(-1)
        return 2 * np.arctan2(num, den)
    deg = (tri(a, b, c) + tri(a, c, d)).sum() / (4 * np.pi)
    if band == 2: gap = (w[..., 2] - w[..., 1]).min()
    elif band == 0: gap = (w[..., 1] - w[..., 0]).min()
    W = w[..., 2].max() - w[..., 0].min()
    TE = E / 4 - abs(round(deg))
    return TE, gap / W, deg

L = 256
print("model, params, T_E, r_E, deg, T_E/sqrt(r_E)")
for name, Hf, kw, band in [("unal", H_unal, {}, 2),
                           ("bouhon_slager chi2", H_bouhon_slager, dict(m=1, t1=1, t2=0, delta=0.25), 2),
                           ("flat_euler m=1", H_flat_euler, dict(m=1.0), 2)]:
    TE, rE, dg = analyse(grid_H_vec(Hf, L, **kw), band)
    print(f"{name}: T_E={TE:.4f} r_E={rE:.4f} deg={dg:+.3f} T_E/sqrt(r_E)={TE/np.sqrt(rE):.3f}", flush=True)

print("\nBouhon-Slager family (t1=1, t2=0, lam=1), top band, m -> 2:")
for delta in (0.25, 0.0):
    for m in (1.0, 1.5, 1.8, 1.9, 1.95, 1.98, 1.99):
        Lm = 256 if m < 1.95 else 512
        H = grid_H_vec(H_bouhon_slager, Lm, m=m, t1=1.0, t2=0.0, delta=delta)
        if delta == 0.0:
            H = H + 1e-9 * np.diag([0.0, 1.0, 2.0])
        TE, rE, dg = analyse(H, 2)
        print(f"delta={delta} m={m}: T_E={TE:.5f} r_E={rE:.6f} deg={dg:+.3f} T_E/sqrt(r_E)={TE/np.sqrt(rE):.4f} T_E/r_E={TE/rE:.3f}", flush=True)
