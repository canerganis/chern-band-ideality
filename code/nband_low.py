"""Free optimisation of the LOWEST band of a three band, box range 1 model at fixed r = gap/W,
started from the two band optimum plus a third level. Tests whether a third orbital lowers T/r
for an extremal band. Usage: python nband_low.py r0 [steps] [L] [start.npy]
"""
import sys
import numpy as np
import torch
from nband_opt import measure, build, start

def measure_low(A0, AR, L):
    k = 2 * np.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    w, v = torch.linalg.eigh(build(A0, AR, kx, ky))
    u = v[..., 0]
    def trg(s):
        ox = (u.conj() * torch.roll(u, -s, 0)).sum(-1); oy = (u.conj() * torch.roll(u, -s, 1)).sum(-1)
        return ((1 - ox.abs() ** 2).sum() + (1 - oy.abs() ** 2).sum()) / s ** 2
    E = (4 * trg(1) - trg(2)) / 3 / (2 * np.pi)
    return E, (w[..., 1] - w[..., 0]).min() / (w.max() - w.min())

if __name__ == "__main__":
    r0 = float(sys.argv[1]); steps = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 192
    A0, AR = start(2 * np.sqrt(r0), 0, 0.003)
    if len(sys.argv) > 4:
        Z = np.load(sys.argv[4]); A0 = torch.tensor(Z[0]); AR = [torch.tensor(z) for z in Z[1:]]
    params = [A0.requires_grad_()] + [M.requires_grad_() for M in AR]
    opt = torch.optim.Adam(params, lr=5e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=5e-5)
    for it in range(steps + 1):
        E, r = measure_low(A0, AR, L)
        loss = E + 300 * torch.relu(1 - r / r0) ** 2
        if it % 500 == 0:
            print(f"it={it} T={E.item()-1:.5e} r={r.item():.5f} T/r={(E.item()-1)/r.item():.4f}", flush=True)
        if it == steps: break
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
    np.save(f"out_nband_low_r{r0}.npy", np.stack([A0.detach().numpy()] + [M.detach().numpy() for M in AR]))
    with torch.no_grad():
        o = [measure(A0, AR, Lf, 0) for Lf in (512, 1024)]
        T1, T2 = o[0][0].item() - 1, o[1][0].item() - 1
        T = T2 + (T2 - T1) / 3; r = o[1][2].item()
        print(f"final C={o[1][1].item():+.3f} r={r:.5f} T={T:.5e} T/r={T/r:.4f}")
