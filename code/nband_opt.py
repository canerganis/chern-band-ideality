"""Free optimisation of an N band, same position, box range 1 model.
Minimises T of one band with a penalty keeping r = gap/W >= r0.
Usage: python nband_opt.py band r0 [seed] [steps]
Start: two-band A = 1/2 family in orbitals 0,1 plus a third level, plus noise.
Every (r, T) printed is an upper bound for T* of that band; remeasured on a finer grid.
"""
import sys
import numpy as np
import torch

torch.set_default_dtype(torch.float64)
RS = [(1, 0), (0, 1), (1, 1), (1, -1)]


def build(A0, AR, kx, ky):
    H = (A0 + A0.conj().T)[None, None] / 2 + 0j
    H = H.expand(kx.shape[0], kx.shape[1], -1, -1).clone()
    for (a, b), M in zip(RS, AR):
        ph = torch.exp(1j * (a * kx + b * ky))[..., None, None]
        H = H + ph * M + ph.conj() * M.conj().T
    return H


def measure(A0, AR, L, band):
    k = 2 * np.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    w, v = torch.linalg.eigh(build(A0, AR, kx, ky))
    u = v[..., band]
    ox = (u.conj() * torch.roll(u, -1, 0)).sum(-1)
    oy = (u.conj() * torch.roll(u, -1, 1)).sum(-1)
    trg = (1 - ox.abs() ** 2).sum() + (1 - oy.abs() ** 2).sum()
    F = torch.angle(ox * torch.roll(oy, -1, 0) * torch.roll(ox, -1, 1).conj() * oy.conj())
    C = F.sum() / (2 * np.pi)
    n = w.shape[-1]
    gaps = []
    if band > 0:
        gaps.append((w[..., band] - w[..., band - 1]).min())
    if band < n - 1:
        gaps.append((w[..., band + 1] - w[..., band]).min())
    gap = torch.stack(gaps).min()
    W = w.max() - w.min()
    return trg / (2 * np.pi), C, gap / W


def start(rho, seed, noise):
    g = torch.Generator().manual_seed(seed)
    N = 3
    A0 = torch.zeros(N, N, dtype=torch.complex128)
    AR = [torch.zeros(N, N, dtype=torch.complex128) for _ in RS]
    sx = torch.tensor([[0, 1], [1, 0]], dtype=torch.complex128)
    sy = torch.tensor([[0, -1j], [1j, 0]], dtype=torch.complex128)
    sz = torch.tensor([[1, 0], [0, -1]], dtype=torch.complex128)
    b = 11 / 32
    # h3 = 3/2 - rho^2/2 - (cx+cy)/2 - cx cy/2 ; h1 + i h2 = rho q_b
    A0[:2, :2] = (1.5 - rho * rho / 2) * sz
    AR[0][:2, :2] = -sz / 4 + rho * (1 - b) * sx / (2j)
    AR[1][:2, :2] = -sz / 4 + rho * (1 - b) * sy / (2j)
    # cx cy = (cos(kx+ky)+cos(kx-ky))/2 ; sx cy = (sin(kx+ky)+sin(kx-ky))/2 ; sy cx = (sin(kx+ky)-sin(kx-ky))/2
    AR[2][:2, :2] = -sz / 8 + rho * b * (sx + sy) / (4j)
    AR[3][:2, :2] = -sz / 8 + rho * b * (sx - sy) / (4j)
    A0[2, 2] = 1.9
    A0 = A0 + noise * torch.randn(N, N, 2, generator=g).view(N, N, 2)[..., 0]
    AR = [M + noise * torch.view_as_complex(torch.randn(N, N, 2, generator=g)) for M in AR]
    return A0, AR


if __name__ == "__main__":
    band = int(sys.argv[1]); r0 = float(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    steps = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
    L = 128
    rho = 2 * np.sqrt(r0)
    A0, AR = start(rho, seed, 0.003)
    params = [A0.requires_grad_()] + [M.requires_grad_() for M in AR]
    opt = torch.optim.Adam(params, lr=1e-3)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=1e-4)
    for it in range(steps + 1):
        E, C, r = measure(A0, AR, L, band)
        loss = E + 300 * torch.relu(1 - r / r0) ** 2
        if it % 250 == 0:
            print(f"it={it} E-1={E.item()-1:.5e} C={C.item():+.3f} r={r.item():.5f}", flush=True)
        if it == steps:
            break
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
    with torch.no_grad():
        for Lf in (256, 512):
            E, C, r = measure(A0, AR, Lf, band)
            print(f"L={Lf} band={band} C={C.item():+.3f} r={r.item():.5f} T={E.item()-abs(round(C.item())):.5e} T/r={(E.item()-abs(round(C.item())))/r.item():.4f}")
    np.save(f"out_nband_b{band}_r{r0}_s{seed}.npy", np.stack([A0.detach().numpy()] + [M.detach().numpy() for M in AR]))
