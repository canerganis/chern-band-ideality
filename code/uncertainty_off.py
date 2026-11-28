"""Two-orbital range one models with prescribed (T, int F^2), to separate the two quantities.

usage: python uncertainty_off.py start.npy T0 F0 out.npy
Minimises (T - T0)^2 + (F2 - F0)^2 by L-BFGS from the given coefficients (format of uncertainty_opt.py).
"""
import sys, math
import numpy as np
import torch

torch.set_num_threads(2)
torch.set_default_dtype(torch.float64)
ms = [(m, n) for m in range(-1, 2) for n in range(-1, 2)]
Z = np.load(sys.argv[1]); T0, F0 = float(sys.argv[2]), float(sys.argv[3])
A = torch.tensor(Z[0]).requires_grad_(); B = torch.tensor(Z[1]).requires_grad_()


def measure(L):
    k = 2 * math.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    h = torch.zeros(3, L, L); hx = torch.zeros(3, L, L); hy = torch.zeros(3, L, L)
    for i, (m, n) in enumerate(ms):
        ph = m * kx + n * ky; c, s = torch.cos(ph), torch.sin(ph)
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


opt = torch.optim.LBFGS([A, B], lr=0.5, max_iter=60, history_size=30, line_search_fn="strong_wolfe")
for it in range(25):
    def closure():
        opt.zero_grad()
        T, F2, C, r = measure(128)
        loss = (T - T0) ** 2 + 0.05 * (F2 - F0) ** 2 + 5 * torch.relu(0.03 - r) ** 2
        loss.backward()
        return loss
    opt.step(closure)
with torch.no_grad():
    T, F2, C, r = measure(256)
print(f"{sys.argv[4]}: T={T.item():.4f} (target {T0}) intF2={F2.item():.3f} (target {F0}) C={C.item():+.3f} r={r.item():.3f}", flush=True)
np.save(sys.argv[4], np.stack([A.detach().numpy(), B.detach().numpy()]))
