"""Free optimisation of the MIDDLE band of a three band, box range 1 model,
started from the family of three_band.py. Minimises T with r = gap/W >= r0.
Usage: python nband_mid.py r0 [steps] [L] [start.npy]
Every (r, T) is an upper bound; the final point is remeasured on finer grids (Richardson).
"""
import sys
import numpy as np
import torch
from nband_opt import measure, RS, build

def measure_r(A0, AR, L, band=1):
    """Like measure, with tr g Richardson-extrapolated from link lengths 1 and 2 (error dk^4)."""
    k = 2 * np.pi * torch.arange(L) / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    w, v = torch.linalg.eigh(build(A0, AR, kx, ky))
    u = v[..., band]
    def trg(s):
        ox = (u.conj() * torch.roll(u, -s, 0)).sum(-1); oy = (u.conj() * torch.roll(u, -s, 1)).sum(-1)
        return ((1 - ox.abs() ** 2).sum() + (1 - oy.abs() ** 2).sum()) / s ** 2
    E = (4 * trg(1) - trg(2)) / 3 / (2 * np.pi)
    gap = torch.minimum((w[..., band] - w[..., band - 1]).min(), (w[..., band + 1] - w[..., band]).min())
    return E, gap / (w.max() - w.min())


def start(rho, mu=0.3, kap=4.0):
    A0 = torch.zeros(3, 3, dtype=torch.complex128)
    AR = [torch.zeros(3, 3, dtype=torch.complex128) for _ in RS]
    A0[0, 0], A0[1, 1], A0[2, 2] = 2*mu, -2*mu, -2*kap*mu
    A0[1, 2] = A0[2, 1] = rho
    for i in (0, 1):
        AR[i][0, 0], AR[i][1, 1], AR[i][2, 2] = -mu/2, mu/2, kap*mu/2
    AR[0][2, 0] = 0.5j; AR[0][0, 2] = 0.5j
    AR[1][2, 0] = -0.5; AR[1][0, 2] = 0.5
    return A0, AR

if __name__ == "__main__":
    r0 = float(sys.argv[1]); steps = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    L = int(sys.argv[3]) if len(sys.argv) > 3 else 320
    A0, AR = start(6.02*r0)
    if len(sys.argv) > 4:
        Z = np.load(sys.argv[4]); A0 = torch.tensor(Z[0]); AR = [torch.tensor(z) for z in Z[1:]]
    params = [A0.requires_grad_()] + [M.requires_grad_() for M in AR]
    opt = torch.optim.Adam(params, lr=5e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=5e-5)
    for it in range(steps + 1):
        E, r = measure_r(A0, AR, L); C = torch.tensor(1.0)
        loss = E + 300 * torch.relu(1 - r / r0) ** 2
        if it % 200 == 0:
            print(f"it={it} T={E.item()-1:.5e} C={C.item():+.3f} r={r.item():.5f} T/r2={(E.item()-1)/r.item()**2:.2f}", flush=True)
        if it == steps: break
        opt.zero_grad(); loss.backward(); opt.step(); sched.step()
    np.save(f"out_nband_mid_r{r0}.npy", np.stack([A0.detach().numpy()] + [M.detach().numpy() for M in AR]))
    with torch.no_grad():
        out = [measure(A0, AR, Lf, 1) for Lf in (1024, 2048)]
        T1, T2 = out[0][0].item()-1, out[1][0].item()-1
        T = T2 + (T2-T1)/3; r = out[1][2].item()
        print(f"final C={out[1][1].item():+.3f} r={r:.5f} T={T:.5e} T/r={T/r:.4f} T/r2={T/r**2:.2f}")
