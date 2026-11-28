"""Minimise J = T * int F^2 for the lowest band of an N orbital same-position model of box range d.

usage: python uncertainty_optN.py N d [L] [steps] [seed] [start.npy]
Lattice formulas on an L x L grid: tr g from link overlaps (Richardson, error dk^4), F from plaquette phases.
Every value is an upper bound for the infimum J*_N over degree one maps to CP^{N-1}.
Start: two-band range one family (rho = 0.7) embedded in the first two orbitals, extra orbitals pushed up,
plus a random perturbation (seed).
"""
import sys, math
import numpy as np
import torch

torch.set_num_threads(3)
torch.set_default_dtype(torch.float64)
N, d = int(sys.argv[1]), int(sys.argv[2])
L = int(sys.argv[3]) if len(sys.argv) > 3 else 96
steps = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
seed = int(sys.argv[5]) if len(sys.argv) > 5 else 0
RS = [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1) if (m, n) > (0, 0)]


def build(A0, AR, L):
    k = 2 * math.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    H = (A0 + A0.conj().T)[None, None] / 2 + 0j * kx[..., None, None]
    for (m, n), M in zip(RS, AR):
        ph = torch.exp(1j * (m * kx + n * ky))[..., None, None]
        H = H + ph * M + ph.conj() * M.conj().T
    return H


def measure(A0, AR, L):
    w, v = torch.linalg.eigh(build(A0, AR, L))
    u = v[..., 0]
    ov = lambda a, b: (a.conj() * b).sum(-1)
    def trg(s):
        ox = ov(u, torch.roll(u, -s, 0)); oy = ov(u, torch.roll(u, -s, 1))
        return ((1 - ox.abs() ** 2).sum() + (1 - oy.abs() ** 2).sum()) / s ** 2
    E = (4 * trg(1) - trg(2)) / 3 / (2 * math.pi)
    ux, uy = torch.roll(u, -1, 0), torch.roll(u, -1, 1)
    uxy = torch.roll(ux, -1, 1)
    Fp = torch.angle(ov(u, ux) * ov(ux, uxy) * ov(uxy, uy) * ov(uy, u))
    C = Fp.sum() / (2 * math.pi)
    dA = (2 * math.pi / L) ** 2
    F2 = (Fp ** 2).sum() / dA
    gap = (w[..., 1] - w[..., 0]).min() / (w.max() - w.min())
    return E - C.abs(), F2, C, gap


def start(rho=0.7, b=11 / 32):
    g = torch.Generator().manual_seed(seed)
    A0 = torch.zeros(N, N, dtype=torch.complex128)
    AR = {R: torch.zeros(N, N, dtype=torch.complex128) for R in RS}
    sz = torch.tensor([[1, 0], [0, -1]], dtype=torch.complex128)
    sx = torch.tensor([[0, 1], [1, 0]], dtype=torch.complex128)
    sy = torch.tensor([[0, -1j], [1j, 0]], dtype=torch.complex128)
    def add(R, M):  # adds M e^{ik.R} + h.c.
        if R in AR: AR[R][:2, :2] += M
        else: AR[(-R[0], -R[1])][:2, :2] += M.conj().T
    A0[:2, :2] += (1.5 - rho ** 2 / 2) * sz
    for R in ((1, 0), (0, 1)): add(R, -0.25 * sz)
    for R in ((1, 1), (1, -1)): add(R, -0.125 * sz)
    add((1, 0), rho * (1 - b) * sx / 2j); add((1, 1), rho * b / 2 * sx / 2j); add((1, -1), rho * b / 2 * sx / 2j)
    add((0, 1), rho * (1 - b) * sy / 2j); add((1, 1), rho * b / 2 * sy / 2j); add((1, -1), -rho * b / 2 * sy / 2j)
    for a in range(2, N): A0[a, a] = 3.0 + a
    import os
    eps = float(os.environ.get("EPS", "0.15")) if N > 2 else 0.0
    A0 = A0 + eps * (torch.randn(N, N, generator=g) + 1j * torch.randn(N, N, generator=g))
    ARl = [AR[R] + eps * (torch.randn(N, N, generator=g) + 1j * torch.randn(N, N, generator=g)) for R in RS]
    return A0, ARl


A0, AR = start()
if len(sys.argv) > 6:
    Z = np.load(sys.argv[6]); A0 = torch.tensor(Z[0]); AR = [torch.tensor(z) for z in Z[1:]]
params = [A0.requires_grad_()] + [M.requires_grad_() for M in AR]
opt = torch.optim.Adam(params, lr=3e-3)
sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=1e-4)
best = (1e9, None)
for it in range(steps + 1):
    T, F2, C, gap = measure(A0, AR, L)
    J = T * F2
    loss = J + 50 * torch.relu(0.02 - gap) ** 2
    if abs(abs(C.item()) - 1) < 1e-6 and J.item() < best[0]:
        best = (J.item(), np.stack([A0.detach().numpy().copy()] + [M.detach().numpy().copy() for M in AR]))
    if it % 250 == 0:
        print(f"it={it} J={J.item():.5f} T={T.item():.5f} intF2={F2.item():.4f} C={C.item():+.3f} gap/W={gap.item():.4f}", flush=True)
    if it == steps: break
    opt.zero_grad(); loss.backward(); opt.step(); sched.step()
np.save(f"out_uncN_N{N}_d{d}_s{seed}.npy", best[1])
Z = best[1]; A0 = torch.tensor(Z[0]); AR = [torch.tensor(z) for z in Z[1:]]
with torch.no_grad():
    for Lf in (2 * L, 4 * L):
        T, F2, C, gap = measure(A0, AR, Lf)
        print(f"final N={N} d={d} seed={seed} L={Lf}: J={T.item() * F2.item():.5f} T={T.item():.5f} intF2={F2.item():.4f} sigmaF={math.sqrt(max(F2.item() - 1, 0)):.4f} C={C.item():+.4f} gap/W={gap.item():.4f}", flush=True)
