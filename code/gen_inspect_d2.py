"""Inspect the stored range-2 reduced optimum (out_kappa_general_d2.npy).

Question: where does p nearly touch zero a second time, is that point isolated
and Morse, and what are q and Dq there?  Read-only; prints numbers.
"""
import math

import numpy as np

d = 2
HS = [(x, y) for x in range(-d, d + 1) for y in range(-d, d + 1)]
M = len(HS)
RX = np.array([float(x) for x, _ in HS]); RY = np.array([float(y) for _, y in HS])
z = np.load("out_kappa_general_d2.npy")
v, t = z[:-1], z[-1]
pc = v[:M] + 1j * v[M:2 * M]
pc = 0.5 * (pc + pc[::-1].conj())
qc = v[2 * M:3 * M] + 1j * v[3 * M:4 * M]


def ev(c, kx, ky, ax=0, ay=0):
    ph = np.exp(1j * (np.multiply.outer(RX, kx) + np.multiply.outer(RY, ky)))
    w = c * (1j * RX) ** ax * (1j * RY) ** ay
    return np.tensordot(w, ph, axes=(0, 0))


L = 720
k = (np.arange(L) + 0.5) * 2 * math.pi / L
kx, ky = np.meshgrid(k, k, indexing="ij")
p = ev(pc, kx, ky).real
print("epigraph t =", t, " max p =", p.max())
# local minima of p on the grid, excluding the designed zero at k=0
mins = []
for i in range(L):
    for j in range(L):
        c = p[i, j]
        nb = [p[(i + a) % L, (j + b) % L] for a in (-1, 0, 1) for b in (-1, 0, 1) if (a, b) != (0, 0)]
        if c < min(nb):
            mins.append((c, kx[i, j], ky[i, j]))
mins.sort()
print("local minima of p (value/max p, kx, ky):")
for c, a, b in mins[:8]:
    kk = np.array([a]), np.array([b])
    H = np.array([[ev(pc, *kk, 2, 0).real[0], ev(pc, *kk, 1, 1).real[0]],
                  [ev(pc, *kk, 1, 1).real[0], ev(pc, *kk, 0, 2).real[0]]])
    q0 = ev(qc, *kk)[0]
    qx, qy = ev(qc, *kk, 1, 0)[0], ev(qc, *kk, 0, 1)[0]
    dzq, dzbq = 0.5 * (qx - 1j * qy), 0.5 * (qx + 1j * qy)
    print(f"  p/max={c / p.max():.3e} k=({a:.4f},{b:.4f}) Hess eig={np.linalg.eigvalsh(H).round(4)} "
          f"|q|={abs(q0):.3e} |d_z q|={abs(dzq):.3e} |d_zbar q|={abs(dzbq):.3e}")
print("fraction of torus with p < 1e-3 max p:", float((p < 1e-3 * p.max()).mean()))
print("fraction of torus with p < 1e-2 max p:", float((p < 1e-2 * p.max()).mean()))
ipi = np.argmin(abs(k - math.pi))
print("max of p/max p along ky ~ pi:", (p[:, ipi] / p.max()).max(), " along kx ~ pi:", (p[ipi, :] / p.max()).max())

print("grid convergence of kappa = max(p) J / pi for the stored pair (optimiser grid was L = 256):")
for L2 in (192, 256, 512, 1024, 2048):
    k2 = (np.arange(L2) + 0.5) * 2 * math.pi / L2
    tot = band = pm = 0.0
    for i0 in range(0, L2, 64):                      # row chunks keep memory small
        a, b = np.meshgrid(k2[i0:i0 + 64], k2, indexing="ij")
        P, Px, Py = ev(pc, a, b).real, ev(pc, a, b, 1, 0).real, ev(pc, a, b, 0, 1).real
        Q, Qx, Qy = ev(qc, a, b), ev(qc, a, b, 1, 0), ev(qc, a, b, 0, 1)
        dd = abs((0.5 * (Qx - 1j * Qy) * P - Q * 0.5 * (Px - 1j * Py)) / P**2) ** 2
        tot += dd.sum(); pm = max(pm, P.max())
        band += dd[:, abs(k2 - math.pi) < 0.15].sum()
    J = tot * (2 * math.pi / L2) ** 2
    print(f"  L={L2:5d} J={J:.5f} kappa={pm * J / math.pi:.5f} share of J from |ky-pi|<0.15: {band / tot:.3f}", flush=True)
