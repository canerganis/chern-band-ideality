"""T*(r) for N orbitals at one site, range 1, square lattice, |C| = 1.

Question: does a third or fourth orbital beat the two-band trade-off?
The optimal two-band family embeds into N bands with the same T and r (extra
orbitals decoupled at the top of the spectrum), so T*_N(r) <= T*_2(r). This
starts from that embedding and minimises T under r >= r0 with SLSQP.

r = min_k (E1 - E0) / max_k (E_top - E0). The constraint uses smooth
under-estimates (sum-based power means), so the true r is >= r0; the true
r and T are re-measured on a finer grid.

Usage: python nband.py N [L] [trials]
"""
import json
import math
import sys

import numpy as np
import torch
from scipy.optimize import minimize

from ideal_deficit import half

torch.set_default_dtype(torch.float64)
RS = half(1)
PW = 60.0


def unpack(theta, N):
    z = theta.view(len(RS) + 1, N, N, 2)
    M = torch.complex(z[..., 0], z[..., 1])
    return M[0], M[1:]


def measure(theta, N, L):
    T0, T = unpack(theta, N)
    k = (torch.arange(L) + 0.37) * 2 * math.pi / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    H = (0.5 * (T0 + T0.mH)).expand(L, L, N, N).clone()
    dHx, dHy = torch.zeros_like(H), torch.zeros_like(H)
    for j, (rx, ry) in enumerate(RS):
        A = T[j] * torch.exp(1j * (kx * rx + ky * ry))[..., None, None]
        H = H + A + A.mH
        dHx = dHx + 1j * rx * (A - A.mH)
        dHy = dHy + 1j * ry * (A - A.mH)
    E, U = torch.linalg.eigh(H)
    u, E0 = U[..., :, :1], E[..., :1, None]
    Pm = u @ u.mH
    rhs = torch.cat([dHx @ u, dHy @ u], -1)
    X = torch.linalg.solve(H - E0 * torch.eye(N) + Pm, rhs)
    X = X - Pm @ X                                   # Q d_mu u (up to sign)
    trg = (X.abs() ** 2).sum((-1, -2))
    om = -2 * (X[..., 0].conj() * X[..., 1]).sum(-1).imag
    C = 2 * math.pi * om.mean()
    Tdef = 2 * math.pi * trg.mean() - C.abs()
    gap, spread = E[..., 1] - E[..., 0], E[..., -1] - E[..., 0]
    g0, s0 = gap.min().detach(), spread.max().detach()
    smin = g0 * ((gap / g0) ** (-PW)).sum() ** (-1 / PW)
    smax = s0 * ((spread / s0) ** PW).sum() ** (1 / PW)
    return Tdef, C, smin / smax, gap.min() / spread.max()


def seed(N, rho, gen):
    """Optimal two-band family in orbitals 0,1; remaining orbitals at the band top."""
    b, mu = 11 / 32, rho**2 / 2
    s = [torch.tensor(m, dtype=torch.complex128) for m in
         ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
    T0 = torch.zeros(N, N, dtype=torch.complex128)
    T = torch.zeros(len(RS), N, N, dtype=torch.complex128)
    T0[:2, :2] = (1.5 - mu) * s[2]
    for i in range(2, N):
        T0[i, i] = 2.0
    T[RS.index((1, 0)), :2, :2] = -s[2] / 4 + rho * (1 - b) * s[0] / 2j
    T[RS.index((0, 1)), :2, :2] = -s[2] / 4 + rho * (1 - b) * s[1] / 2j
    T[RS.index((1, 1)), :2, :2] = -s[2] / 8 + rho * b * (s[0] + s[1]) / 4j
    T[RS.index((1, -1)), :2, :2] = -s[2] / 8 + rho * b * (s[0] - s[1]) / 4j
    M = torch.cat([T0[None], T])
    th = torch.stack([M.real, M.imag], -1).reshape(-1)
    return th


def solve(N, r0, L, th0):
    with torch.no_grad():
        sgn = torch.sign(measure(th0, N, L)[1]).item()
    nrm = float((th0**2).sum())

    def ev(x, which):
        th = torch.tensor(x, requires_grad=True)
        Tdef, C, rs, _ = measure(th, N, L)
        val = (Tdef, rs - r0, sgn * C - 0.97, (th**2).sum() - nrm)[which]
        val.backward()
        return val.item(), np.nan_to_num(th.grad.numpy())

    cons = [dict(type="ineq", fun=lambda x, w=w: ev(x, w)[0], jac=lambda x, w=w: ev(x, w)[1]) for w in (1, 2)]
    cons.append(dict(type="eq", fun=lambda x: ev(x, 3)[0], jac=lambda x: ev(x, 3)[1]))
    res = minimize(lambda x: ev(x, 0), th0.numpy(), jac=True, constraints=cons, method="SLSQP",
                   options=dict(maxiter=400, ftol=1e-10))
    return torch.tensor(res.x)


def main():
    N = int(sys.argv[1])
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    gen = torch.Generator().manual_seed(3)
    rows = []
    for r0 in (0.05, 0.15, 0.3, 0.5):
        rho = 2 * math.sqrt(r0) * 1.08
        base = seed(N, rho, gen)
        with torch.no_grad():
            Ts, Cs, _, rt = measure(base, N, 3 * L)
        best = dict(N=N, r0=r0, seed_T=Ts.item(), seed_r=rt.item(), seed_C=Cs.item())
        for t in range(trials):
            th0 = base + (0.0 if t == 0 else 0.03) * torch.randn(base.shape, generator=gen)
            th = solve(N, r0, L, th0)
            with torch.no_grad():
                Tm, Cm, _, rm = measure(th, N, 3 * L)
            ok = abs(abs(Cm.item()) - 1) < 1e-3 and rm.item() >= 0.98 * r0
            print(json.dumps(dict(N=N, r0=r0, trial=t, T=Tm.item(), r=rm.item(), C=Cm.item(), ok=ok)), flush=True)
            if ok and Tm.item() / rm.item() < best.get("T_over_r", 9):
                best.update(T=Tm.item(), r=rm.item(), T_over_r=Tm.item() / rm.item())
                torch.save(th, f"out_nband_N{N}_r{r0}.pt")
        rows.append(best)
        print("BEST", json.dumps(best), flush=True)
    json.dump(rows, open(f"out_nband_N{N}.json", "w"), indent=1)


if __name__ == "__main__":
    main()
