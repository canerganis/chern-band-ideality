"""Independent check of two claims in proof_general.md.

1. Product family h = (cos^2(kx/2) cos^2(ky/2) + rho^2) * g, g the Theorem 1 family:
   same n as g, so same T; r is four times larger; T/r -> 31/192 (range 2).
2. Grid dependence of the stored range-2 reduced optimum (out_kappa_general_d2.npy).

Usage: python verify_gen.py
"""
import math
import numpy as np
import check_proof as cp

print("1. product family, 31/192 =", 31 / 192)
for rho in (0.2, 0.1, 0.05):
    (x, y), dA = cp.grid(2400)
    h, dhx, dhy = cp.family(x, y, rho, rho**2 / 2)
    trg, om, e = cp.excess(h, dhx, dhy)
    C = om.sum() * dA / (2 * math.pi)
    T = trg.sum() * dA / (2 * math.pi) - abs(C)
    s = np.cos(x / 2) ** 2 * np.cos(y / 2) ** 2 + rho**2
    es = s * e
    i = np.unravel_index(es.argmin(), es.shape)
    emin = min(es.min(), (1 + rho**2) * rho**2 / 2)  # the grid misses k = 0, where s|h| has this exact value
    print(f"rho={rho}: C={C:+.4f} T={T:.6e} r={emin / es.max():.5e} T/r={T / (emin / es.max()):.5f} "
          f"argmin k=({x[i]:.3f},{y[i]:.3f}) min/(rho^2/2)={emin / (rho**2 / 2):.5f}")

print("2. stored range-2 pair")
d = 2
HS = [(a, b) for a in range(-d, d + 1) for b in range(-d, d + 1)]
M = len(HS)
RX = np.array([float(a) for a, _ in HS]); RY = np.array([float(b) for _, b in HS])
z = np.load("out_kappa_general_d2.npy")
v = z[:-1]
pc = v[:M] + 1j * v[M:2 * M]; pc = 0.5 * (pc + pc[::-1].conj())
qc = v[2 * M:3 * M] + 1j * v[3 * M:4 * M]
def ev(c, kx, ky, ax=0, ay=0):
    out = np.zeros(kx.shape, complex)
    for cc, a, b in zip(c, RX, RY):
        out += cc * (1j * a) ** ax * (1j * b) ** ay * np.exp(1j * (a * kx + b * ky))
    return out
o = np.zeros(1)
pxx, pyy, pxy = ev(pc, o, o, 2, 0).real[0], ev(pc, o, o, 0, 2).real[0], ev(pc, o, o, 1, 1).real[0]
dzq = 0.5 * (ev(qc, o, o, 1, 0)[0] - 1j * ev(qc, o, o, 0, 1)[0])
print(f"p(0)={ev(pc,o,o).real[0]:.2e} Hess=({pxx:.5f},{pyy:.5f},{pxy:.1e}) |d_z q(0)|={abs(dzq):.5f}")
a_, l_ = pxx, abs(dzq)
for L in (256, 512, 1024, 2048):
    k = (np.arange(L) + 0.5) * 2 * math.pi / L
    J = 0.0; pm = 0.0; pmin = 1e9
    for i0 in range(0, L, 128):
        kx, ky = np.meshgrid(k[i0:i0 + 128], k, indexing="ij")
        p = ev(pc, kx, ky).real; q = ev(qc, kx, ky)
        dzp = 0.5 * (ev(pc, kx, ky, 1, 0) - 1j * ev(pc, kx, ky, 0, 1))
        dq = 0.5 * (ev(qc, kx, ky, 1, 0) - 1j * ev(qc, kx, ky, 0, 1))
        J += (abs(p * dq - q * dzp) ** 2 / p**4).sum() * (2 * math.pi / L) ** 2
        pm = max(pm, p.max()); pmin = min(pmin, p.min())
    print(f"L={L}: kappa={a_ * pm / (math.pi * l_**2) * J:.5f}  min p on grid/max={pmin / pm:.2e}")
