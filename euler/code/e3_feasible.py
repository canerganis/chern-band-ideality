"""E3: feasible-step optimisation of the Euler band deficit T_E at fixed r_E (real 3x3, range d).

Energy: overlap form (gauge free, as qgeo/nband_low.py):  E = (1/2pi) int |grad n|^2,
 T_E = E/4 - 1  (deg n = 1).  r_E = min gap(bottom)/(total width).
Feasibility: every CHECK steps compute deg n; if |deg| != 1 or r_E < 0.9 r0, revert to the last
checkpoint and halve the learning rate. So the run never leaves the degree-1 sector.

Start: H0 = -h h^T, h = (rho Re q_b, rho Im q_b, p0 - rho^2/2), p0 = 3/2 - (cx+cy)/2 - cx cy/2,
 q_b = (1-b)(sin kx + i sin ky) + b (sin kx cos ky + i sin ky cos kx).
 b = 11/32 is the 31/48 family (T_E -> (31/48) sqrt(r_E)); b = 0 is worse (positive control:
 the optimiser must be able to get from b = 0 down to at least the b = 11/32 value).

usage: python e3_feasible.py d r0 L steps b [lr]
"""
import sys, math, time, torch
torch.set_default_dtype(torch.float64)
d = int(sys.argv[1]); r0 = float(sys.argv[2]); L = int(sys.argv[3]); STEPS = int(sys.argv[4])
b = float(sys.argv[5]); LR = float(sys.argv[6]) if len(sys.argv) > 6 else 3e-4
CHECK = 25

k1 = torch.arange(L) * 2 * math.pi / L
KX, KY = torch.meshgrid(k1, k1, indexing="ij")
Rs = [(a, c) for a in range(-d, d + 1) for c in range(-d, d + 1) if (a > 0) or (a == 0 and c > 0)]
cosT = torch.stack([torch.cos(a * KX + c * KY) for a, c in Rs])
sinT = torch.stack([torch.sin(a * KX + c * KY) for a, c in Rs])

def h_family(rho):
    cx, cy, sx, sy = torch.cos(KX), torch.cos(KY), torch.sin(KX), torch.sin(KY)
    p = 1.5 - (cx + cy) / 2 - cx * cy / 2
    qr = (1 - b) * sx + b * sx * cy
    qi = (1 - b) * sy + b * sy * cx
    return torch.stack([rho * qr, rho * qi, p - rho ** 2 / 2], -1)

def rE_of(rho):
    m = (h_family(rho) ** 2).sum(-1); return (m.min() / m.max()).item()

lo, hi = 1e-3, 1.5
for _ in range(60):
    mid = (lo + hi) / 2
    if rE_of(mid) < 1.25 * r0: lo = mid
    else: hi = mid
rho = (lo + hi) / 2
h = h_family(rho)
H0 = -h[..., :, None] * h[..., None, :]
SPLIT = float(sys.argv[7]) if len(sys.argv) > 7 else 2e-3  # optional: scale with r0 for small r0
H0 = H0 + SPLIT * (h ** 2).sum(-1).max() * torch.diag(torch.tensor([0.0, 0.3, 0.7]))
C0 = H0.mean((0, 1)).clone()
C = torch.einsum('rxy,xyij->rij', cosT, H0) * 2 / L ** 2
S = torch.einsum('rxy,xyij->rij', sinT, H0) * 2 / L ** 2
params = [C0.requires_grad_(), C.requires_grad_(), S.requires_grad_()]

def sym(M): return (M + M.transpose(-1, -2)) / 2

def eig():
    H = sym(C0) + torch.einsum('rxy,rij->xyij', cosT, sym(C)) + torch.einsum('rxy,rij->xyij', sinT, sym(S))
    return torch.linalg.eigh(H)

def measure():
    w, V = eig()
    n = V[..., :, 0]
    def trg(s):
        ox = (n * torch.roll(n, -s, 0)).sum(-1); oy = (n * torch.roll(n, -s, 1)).sum(-1)
        return ((1 - ox ** 2).sum() + (1 - oy ** 2).sum()) / s ** 2
    E = (4 * trg(1) - trg(2)) / 3 / (2 * math.pi)
    rE = (w[..., 1] - w[..., 0]).min() / (w[..., 2].max() - w[..., 0].min())
    return E / 4 - 1, rE, n.detach()

def degree(n):
    n = n.clone()
    for j in range(1, L):
        if (n[0, j] * n[0, j - 1]).sum() < 0: n[0, j] = -n[0, j]
    for i in range(1, L):
        s = torch.sign((n[i] * n[i - 1]).sum(-1)); s[s == 0] = 1
        n[i] = n[i] * s[:, None]
    ok = (torch.sign((n[0] * n[-1]).sum(-1)).min().item() > 0) and (torch.sign((n[:, 0] * n[:, -1]).sum(-1)).min().item() > 0)
    a = n; bq = torch.roll(n, -1, 0); c = torch.roll(bq, -1, 1); dd = torch.roll(n, -1, 1)
    def tri(p, q, r):
        num = (p * torch.cross(q, r, dim=-1)).sum(-1)
        den = 1 + (p * q).sum(-1) + (q * r).sum(-1) + (r * p).sum(-1)
        return 2 * torch.atan2(num, den)
    return ((tri(a, bq, c) + tri(a, c, dd)).sum() / (4 * math.pi)).item(), ok

with torch.no_grad():
    T, rE, n = measure()
dg = degree(n)
print(f"START d={d} r0={r0} L={L} b={b} rho={rho:.5f}: T_E={T.item():.6f} rE={rE.item():.6f} deg={dg} T/sqrt(rE)={T.item()/math.sqrt(rE.item()):.4f} T/rE={T.item()/rE.item():.3f}", flush=True)
ckpt = [p.detach().clone() for p in params]
best = (T.item(), rE.item())
opt = torch.optim.Adam(params, lr=LR)
lr = LR; t0 = time.time(); reverts = 0
for it in range(1, STEPS + 1):
    T, rE, n = measure()
    loss = T + 300 * torch.relu(1 - rE / r0) ** 2
    opt.zero_grad(); loss.backward(); opt.step()
    if it % CHECK == 0:
        with torch.no_grad():
            T, rE, n = measure()
        dg = degree(n)
        good = abs(abs(dg[0]) - 1) < 0.01 and dg[1] and rE.item() >= 0.9 * r0 and math.isfinite(T.item())
        if good:
            ckpt = [p.detach().clone() for p in params]
            if rE.item() >= 0.99 * r0 and T.item() < best[0]:
                best = (T.item(), rE.item())
        else:
            reverts += 1
            with torch.no_grad():
                for p, c0 in zip(params, ckpt): p.copy_(c0)
            lr *= 0.5
            opt = torch.optim.Adam(params, lr=lr)
        if it % (CHECK * 8) == 0 or not good:
            print(f"it={it} T_E={T.item():.6f} rE={rE.item():.6f} deg={dg[0]:+.3f} good={good} lr={lr:.1e} best T/sqrt(rE)={best[0]/math.sqrt(best[1]):.4f} t={time.time()-t0:.0f}s", flush=True)
        if lr < 1e-7: break
print(f"END d={d} r0={r0} b={b} best T_E={best[0]:.6f} rE={best[1]:.6f} T/sqrt(rE)={best[0]/math.sqrt(best[1]):.4f} T/rE={best[0]/best[1]:.3f} reverts={reverts}", flush=True)
torch.save(ckpt, f"e3_ckpt_d{d}_r{r0}_b{b}.pt")
