"""Ideality versus gap trade-off for lattice Chern bands.

For the lowest band of a range-d, N-orbital tight-binding model (all orbitals
at one position) with Chern number C, find the smallest trace-condition
violation T = (1/2pi) int tr g - |C| reachable while keeping

    r = (min direct gap) / (max total bandwidth) >= r0.

Output: T*(r0) per (N, d, C). The unconstrained infimum for |C| = 1 appears to
sit at r -> 0, so the curve T*(r0) is the quantitative content of the no-go.

Usage: python tradeoff.py N d C [restarts] [steps]
"""
import json
import math
import sys

import torch

from ideal_deficit import geom, half

torch.set_default_dtype(torch.float64)
R0S = [0.02, 0.03, 0.05, 0.08, 0.12, 0.18, 0.25, 0.3]


def main():
    N, d, C = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    restarts = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    steps = int(sys.argv[5]) if len(sys.argv) > 5 else 2500
    gen = torch.Generator().manual_seed(7)
    RS, L = half(d), 16 * d + 32
    rn = lambda *s: torch.complex(torch.randn(*s, generator=gen), torch.randn(*s, generator=gen))
    need = restarts * len(R0S)
    if N == 2 and C == 1 and "seed" in sys.argv:
        # start from the explicit bubble family h = (rho sin kx, rho sin ky, 2 - mu - cos kx - cos ky)
        sx = torch.tensor([[0, 1], [1, 0]], dtype=torch.complex128)
        sy = torch.tensor([[0, -1j], [1j, 0]], dtype=torch.complex128)
        sz = torch.tensor([[1, 0], [0, -1]], dtype=torch.complex128)
        T0 = torch.zeros(need, 2, 2, dtype=torch.complex128)
        T = torch.zeros(need, len(RS), 2, 2, dtype=torch.complex128)
        for i in range(need):
            x = R0S[i // restarts]
            rho = min(1.0, math.sqrt(1.5 * x / 0.11))
            mu = 0.5 * rho**2 if rho < 1 else 1.0
            T0[i] = (2 - mu) * sz
            T[i, RS.index((1, 0))] = rho * sx / 2j - sz / 2
            T[i, RS.index((0, 1))] = rho * sy / 2j - sz / 2
        T0 = (T0 + 0.01 * rn(*T0.shape)).requires_grad_(True)
        T = (T + 0.01 * rn(*T.shape)).requires_grad_(True)
    else:
        T0s, Ts = [], []
        while sum(len(t) for t in T0s) < need:
            a, b = rn(400, N, N), rn(400, len(RS), N, N)
            with torch.no_grad():
                _, ch, r = geom(a, b, RS, L)
            k = ((ch.round().abs() == C) & ((ch - ch.round()).abs() < 0.05) & (r > 0.03)).nonzero()[:, 0]
            T0s.append(a[k]); Ts.append(b[k])
        T0 = torch.cat(T0s)[:need].clone().requires_grad_(True)
        T = torch.cat(Ts)[:need].clone().requires_grad_(True)
    r0 = torch.tensor(R0S).repeat_interleave(restarts)
    with torch.no_grad():
        _, ch, _ = geom(T0, T, RS, L)
    sector, scale = ch.round(), torch.ones(need)
    opt = torch.optim.Adam([T0, T], lr=0.003 if "seed" in sys.argv else 0.01)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=1e-4)
    for s in range(steps):
        p0, p = T0.detach().clone(), T.detach().clone()
        sh = (torch.rand(2, generator=gen) * 2 * math.pi / L).tolist()
        opt.zero_grad()
        trg, _, r = geom(T0, T, RS, L, sh)
        pen = 200.0 * (1 + 20.0 * s / steps) * torch.relu(r0 * 1.01 - r) ** 2 / r0**2
        torch.nan_to_num(trg + pen, nan=0.0, posinf=0.0).sum().backward()
        for q in (T0, T):
            q.grad = torch.nan_to_num(q.grad)
        opt.step(); sched.step()
        with torch.no_grad():
            T0.copy_(p0 + scale[:, None, None] * (T0 - p0))
            T.copy_(p + scale[:, None, None, None] * (T - p))
            t, ch, _ = geom(T0, T, RS, L, sh)
            bad = ~torch.isfinite(t) | ((ch - sector).abs() > 0.2)
            T0[bad], T[bad] = p0[bad], p[bad]
            scale = torch.where(bad, scale * 0.5, (scale * 1.02).clamp(max=1.0))
    with torch.no_grad():
        t2, c2, r2 = geom(T0, T, RS, 2 * L)
        t4, c4, r4 = geom(T0, T, RS, 4 * L)
    rows = []
    for x in R0S:
        m = (r0 == x) & ((c4.abs() - C).abs() < 1e-3) & (r4 >= 0.98 * x) & torch.isfinite(t4)
        if not m.any():
            continue
        i = m.nonzero()[:, 0]
        i = i[torch.argsort(t4[i])]
        row = dict(N=N, d=d, C=C, r0=x, T=[t4[j].item() - C for j in i[:3]], r=r4[i[0]].item(),
                   grid_err=abs(t4[i[0]].item() - t2[i[0]].item()), n_ok=len(i))
        rows.append(row)
        print(json.dumps(row), flush=True)
    json.dump(rows, open(f"out_tradeoff_N{N}_d{d}_C{C}{'_seed' if 'seed' in sys.argv else ''}.json", "w"), indent=1)


if __name__ == "__main__":
    main()
