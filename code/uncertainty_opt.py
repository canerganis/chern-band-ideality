"""Minimise J = T * int F^2 over two-orbital models of box range d (h a real 3-vector trigonometric polynomial).

usage: python uncertainty_opt.py d [L] [rho0] [iters]
Starts from the range one family of proof.md at rho0. Every value is an upper bound for the infimum.
T = (1/2 pi) int tr g - 1, tr g = |grad n|^2/4, F = n . (dx n x dy n)/2, n = h/|h|.
"""
import sys, math
import numpy as np
import torch

torch.set_num_threads(2)
torch.set_default_dtype(torch.float64)
d = int(sys.argv[1]); L = int(sys.argv[2]) if len(sys.argv) > 2 else 256
rho0 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.4
iters = int(sys.argv[4]) if len(sys.argv) > 4 else 60

ms = [(m, n) for m in range(-d, d + 1) for n in range(-d, d + 1)]


def fields(A, B, L):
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
    return h, hx, hy


def measure(A, B, L):
    h, hx, hy = fields(A, B, L)
    e = torch.sqrt((h * h).sum(0))
    n = h / e
    nx = (hx - n * (n * hx).sum(0)) / e
    ny = (hy - n * (n * hy).sum(0)) / e
    dA = (2 * math.pi / L) ** 2
    trg = ((nx * nx).sum(0) + (ny * ny).sum(0)) / 4
    F = (n * torch.linalg.cross(nx, ny, dim=0)).sum(0) / 2
    C = F.sum() * dA / (2 * math.pi)
    T = trg.sum() * dA / (2 * math.pi) - C.abs()
    F2 = (F * F).sum() * dA
    return T, F2, C, e.min() / e.max()


def start(rho, b=11 / 32):
    A = torch.zeros(3, len(ms)); B = torch.zeros(3, len(ms))
    ix = {mn: i for i, mn in enumerate(ms)}
    def addcos(a, m, n, v): A[a, ix[(m, n)]] += v
    def addsin(a, m, n, v): B[a, ix[(m, n)]] += v
    # p - mu = 3/2 - cx/2 - cy/2 - cx cy/2 - rho^2/2 ; cx cy = (cos(x+y) + cos(x-y))/2
    addcos(2, 0, 0, 1.5 - rho ** 2 / 2); addcos(2, 1, 0, -0.5); addcos(2, 0, 1, -0.5)
    addcos(2, 1, 1, -0.25); addcos(2, 1, -1, -0.25)
    # q1 = sx (1 - b + b cy) ; sx cy = (sin(x+y) + sin(x-y))/2
    addsin(0, 1, 0, rho * (1 - b)); addsin(0, 1, 1, rho * b / 2); addsin(0, 1, -1, rho * b / 2)
    addsin(1, 0, 1, rho * (1 - b)); addsin(1, 1, 1, rho * b / 2); addsin(1, 1, -1, -rho * b / 2)
    return A, B


A, B = start(rho0)
A.requires_grad_(); B.requires_grad_()
T, F2, C, r = measure(A, B, L)
print(f"d={d} L={L} start rho0={rho0}: T={T.item():.5e} intF2={F2.item():.4f} J={T.item() * F2.item():.5f} C={C.item():+.3f} r={r.item():.4f}", flush=True)
opt = torch.optim.LBFGS([A, B], lr=0.5, max_iter=40, history_size=30, line_search_fn="strong_wolfe")
for it in range(iters):
    def closure():
        opt.zero_grad()
        T, F2, C, r = measure(A, B, L)
        J = T * F2
        J.backward()
        return J
    J = opt.step(closure)
    with torch.no_grad():
        T, F2, C, r = measure(A, B, L)
    print(f"it={it} J={T.item() * F2.item():.6f} T={T.item():.5e} intF2={F2.item():.4f} C={C.item():+.3f} r={r.item():.4f}", flush=True)
with torch.no_grad():
    for Lf in (2 * L, 4 * L):
        T, F2, C, r = measure(A, B, Lf)
        print(f"final L={Lf}: J={T.item() * F2.item():.6f} T={T.item():.6e} intF2={F2.item():.5f} C={C.item():+.4f} r={r.item():.5f}")
np.save(f"out_uncertainty_d{d}.npy", np.stack([A.detach().numpy(), B.detach().numpy()]))
