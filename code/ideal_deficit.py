"""How close to ideal can a finite-range lattice Chern band get?

H(k) = T0 + sum_{R in half-plane, max(|rx|,|ry|)<=d} (T_R e^{ik.R} + h.c.),
N orbitals at the same position, lowest band. Trace-condition violation

    T = (1/2pi) * integral tr g d^2k - |C|  >= 0,   T = 0 iff ideal.

Known: T = 0 is impossible at finite range (no-go theorems). Not found in the
literature scan: the minimal T as a function of hopping range d and orbital
count N. This estimates T*(d, N) for |C| = 1, 2 by gradient descent from random
starts, and reports the gap ratio at the optimum (r -> 0 means the infimum
sits at a gap closing rather than at a genuine band).

Usage: python ideal_deficit.py [dmax] [restarts] [steps]
"""
import json
import math
import sys

import torch

torch.set_default_dtype(torch.float64)


def half(d):
    return [(x, y) for x in range(-d, d + 1) for y in range(-d, d + 1)
            if (x > 0) or (x == 0 and y > 0)]


def geom(T0, T, RS, L, shift=(0.0, 0.0)):
    k = torch.arange(L) * 2 * math.pi / L
    kx, ky = torch.meshgrid(k, k, indexing="ij")
    kx, ky = kx + shift[0], ky + shift[1]
    B, N = T0.shape[0], T0.shape[-1]
    H = (0.5 * (T0 + T0.mH))[:, None, None].expand(B, L, L, N, N).clone()
    dHx, dHy = torch.zeros_like(H), torch.zeros_like(H)
    for j, (rx, ry) in enumerate(RS):
        A = T[:, j][:, None, None] * torch.exp(1j * (kx * rx + ky * ry))[None, :, :, None, None]
        H = H + A + A.mH
        dHx = dHx + 1j * rx * (A - A.mH)
        dHy = dHy + 1j * ry * (A - A.mH)
    E, U = torch.linalg.eigh(H)
    vx = (U.mH @ dHx @ U)[..., 0, 1:]
    vy = (U.mH @ dHy @ U)[..., 0, 1:]
    dE = E[..., 1:] - E[..., :1]
    trg = ((vx.abs() ** 2 + vy.abs() ** 2) / dE**2).sum(-1)
    om = -2 * (vx * vy.conj() / dE**2).sum(-1).imag
    r = (E[..., 1] - E[..., 0]).amin((1, 2)) / (E[..., -1] - E[..., 0]).amax((1, 2))
    return 2 * math.pi * trg.mean((1, 2)), 2 * math.pi * om.mean((1, 2)), r


def embed(T, RS_old, RS_new):
    """Copy hoppings of a range-d model into a range-(d+1) parameter array."""
    out = torch.zeros(T.shape[0], len(RS_new), *T.shape[2:], dtype=T.dtype)
    for j, R in enumerate(RS_old):
        out[:, RS_new.index(R)] = T[:, j]
    return out


def polish(T0, T, RS, L, iters=400):
    """L-BFGS on one model; returns (T0, T, trg)."""
    T0, T = T0.clone().requires_grad_(True), T.clone().requires_grad_(True)
    opt = torch.optim.LBFGS([T0, T], lr=1.0, max_iter=iters, tolerance_grad=1e-13,
                            tolerance_change=1e-16, history_size=30, line_search_fn="strong_wolfe")

    def closure():
        opt.zero_grad()
        trg, _, _ = geom(T0, T, RS, L)
        loss = trg.sum()
        loss.backward()
        return loss

    try:
        opt.step(closure)
    except Exception:
        pass
    return T0.detach(), T.detach()


def run(d, N, restarts, steps, gen, warm=None):
    RS, L = half(d), 8 * d + 16
    rn = lambda *s: torch.complex(torch.randn(*s, generator=gen), torch.randn(*s, generator=gen))
    T0, T = rn(restarts * 8, N, N), rn(restarts * 8, len(RS), N, N)
    with torch.no_grad():
        _, ch, r = geom(T0, T, RS, L)
    keep = ((ch.round().abs() >= 1) & (ch.round().abs() <= 2) & ((ch - ch.round()).abs() < 0.05)
            & (r > 0.03)).nonzero()[:restarts, 0]
    T0, T = T0[keep], T[keep]
    if warm is not None:
        w0, w = warm
        T0 = torch.cat([w0, w0 + 0.02 * rn(*w0.shape), T0])
        T = torch.cat([w, w + 0.02 * rn(*w.shape), T])
    T0, T = T0.clone().requires_grad_(True), T.clone().requires_grad_(True)
    opt = torch.optim.Adam([T0, T], lr=0.01)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps, eta_min=1e-4)
    with torch.no_grad():
        _, ch0, _ = geom(T0, T, RS, L)
    sector = ch0.round()
    scale = torch.ones(T0.shape[0])
    for _ in range(steps):
        p0, p = T0.detach().clone(), T.detach().clone()
        sh = (torch.rand(2, generator=gen) * 2 * math.pi / L).tolist()
        opt.zero_grad()
        trg, _, _ = geom(T0, T, RS, L, sh)
        torch.nan_to_num(trg, nan=0.0, posinf=0.0).sum().backward()
        for q in (T0, T):
            q.grad = torch.nan_to_num(q.grad)
        opt.step()
        sched.step()
        with torch.no_grad():
            # damp each model's step, and undo steps that leave the Chern sector
            T0.copy_(p0 + scale[:, None, None] * (T0 - p0))
            T.copy_(p + scale[:, None, None, None] * (T - p))
            t, ch, _ = geom(T0, T, RS, 2 * L)
            bad = ~torch.isfinite(t) | ((ch - sector).abs() > 0.2)
            T0[bad], T[bad] = p0[bad], p[bad]
            scale = torch.where(bad, scale * 0.5, (scale * 1.02).clamp(max=1.0))
    T0, T = T0.detach(), T.detach()
    with torch.no_grad():
        trg, ch, r = geom(T0, T, RS, 2 * L)
    res = {}
    for C in (1, 2):
        ok = (ch.round().abs() == C) & ((ch - ch.round()).abs() < 1e-3) & torch.isfinite(trg)
        idx = ok.nonzero()[:, 0]
        if len(idx) == 0:
            continue
        idx = idx[torch.argsort(trg[idx])][:4]
        vals, models = [], []
        for i in idx:
            p0, p = polish(T0[i:i + 1], T[i:i + 1], RS, 2 * L)
            with torch.no_grad():
                t1, c1, r1 = geom(p0, p, RS, 2 * L)
                t2, c2, _ = geom(p0, p, RS, 4 * L)
            if abs(c2.item()) - C > 1e-3 or abs(abs(c2.item()) - C) > 1e-3 or not math.isfinite(t2.item()):
                continue
            vals.append((t2.item() - C, abs(t1.item() - t2.item()), r1.item()))
            models.append((p0, p))
        if vals:
            order = sorted(range(len(vals)), key=lambda j: vals[j][0])
            res[C] = dict(T=[vals[j][0] for j in order], grid_err=vals[order[0]][1], r=vals[order[0]][2],
                          models=(torch.cat([models[j][0] for j in order]), torch.cat([models[j][1] for j in order])))
    return res


def main():
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    restarts = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    steps = int(sys.argv[3]) if len(sys.argv) > 3 else 2500
    gen = torch.Generator().manual_seed(1)
    rows, best = [], {}
    for N in (2, 3, 4):
        warm = None
        for d in range(1, dmax + 1):
            res = run(d, N, restarts, steps, gen, warm)
            ws0, ws = [], []
            for C, v in res.items():
                m0, m = v.pop("models")
                ws0.append(m0)
                ws.append(embed(m, half(d), half(d + 1)))
                torch.save((m0[:1], m[:1]), f"out_best_N{N}_d{d}_C{C}.pt")
                row = dict(N=N, d=d, C=C, **v)
                rows.append(row)
                print(json.dumps(row), flush=True)
            warm = (torch.cat(ws0), torch.cat(ws)) if ws else None
    with open("out_ideal_deficit.json", "w") as fh:
        json.dump(rows, fh, indent=1)


if __name__ == "__main__":
    main()
