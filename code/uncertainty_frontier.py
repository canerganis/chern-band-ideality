"""Frontier T_min(sigma_F) for two-orbital models of box range d: minimise T at fixed int F^2.

usage: python uncertainty_frontier.py d [L]
Continuation in the target from the minimiser of T * int F^2 (out_uncertainty_d1.npy for d = 1, embedded for d > 1).
Saves out_frontier_d{d}_F{target}.npy (coefficients A, B as in uncertainty_opt.py).
Every point is an upper bound for the true frontier (local optimiser).
"""
import sys, math
import numpy as np
import torch

torch.set_num_threads(3)
torch.set_default_dtype(torch.float64)
d = int(sys.argv[1]); L = int(sys.argv[2]) if len(sys.argv) > 2 else 160
ms = [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1)]
ms1 = [(m, n) for m in range(-1, 2) for n in range(-1, 2)]


def measure(A, B, L):
    k = 2 * math.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    h = torch.zeros(3, L, L); hx = torch.zeros(3, L, L); hy = torch.zeros(3, L, L)
    for i, (m, n) in enumerate(ms):
        ph = m * kx + n * ky
        c, s = torch.cos(ph), torch.sin(ph)
        for a in range(3):
            h[a] = h[a] + A[a, i] * c + B[a, i] * s
            hx[a] = hx[a] + m * (-A[a, i] * s + B[a, i] * c)
            hy[a] = hy[a] + n * (-A[a, i] * s + B[a, i] * c)
    e = torch.sqrt((h * h).sum(0)); n_ = h / e
    nx = (hx - n_ * (n_ * hx).sum(0)) / e; ny = (hy - n_ * (n_ * hy).sum(0)) / e
    dA = (2 * math.pi / L) ** 2
    F = (n_ * torch.linalg.cross(nx, ny, dim=0)).sum(0) / 2
    C = F.sum() * dA / (2 * math.pi)
    T = ((nx * nx).sum(0) + (ny * ny).sum(0)).sum() / 4 * dA / (2 * math.pi) - C.abs()
    return T, (F * F).sum() * dA, C, e.min() / e.max()


Z = np.load("out_uncertainty_d1.npy")
A = torch.zeros(3, len(ms)); B = torch.zeros(3, len(ms))
for i1, mn in enumerate(ms1):
    A[:, ms.index(mn)] = torch.tensor(Z[0][:, i1]); B[:, ms.index(mn)] = torch.tensor(Z[1][:, i1])
A.requires_grad_(); B.requires_grad_()
print(f"d={d} L={L}: target_intF2  T  intF2  sigmaF  T*intF2  C  r", flush=True)
for target in (6.5, 5.0, 4.0, 3.2, 2.6, 2.2, 1.9, 1.7, 1.5, 1.35, 1.2):
    for w in (30.0, 300.0, 3000.0):
        opt = torch.optim.LBFGS([A, B], lr=0.5, max_iter=60, history_size=30, line_search_fn="strong_wolfe")
        for it in range(12):
            def closure():
                opt.zero_grad()
                T, F2, C, r = measure(A, B, L)
                loss = T + w * (F2 - target) ** 2 + 50 * torch.relu(0.03 - r) ** 2
                loss.backward()
                return loss
            opt.step(closure)
    with torch.no_grad():
        T, F2, C, r = measure(A, B, 2 * L)
    print(f"{target:5.2f}  T={T.item():.5f} intF2={F2.item():.4f} sigmaF={math.sqrt(max(F2.item() - 1, 0)):.3f} "
          f"J={T.item() * F2.item():.4f} C={C.item():+.3f} r={r.item():.4f}", flush=True)
    np.save(f"out_frontier_d{d}_F{target}.npy", np.stack([A.detach().numpy(), B.detach().numpy()]))
