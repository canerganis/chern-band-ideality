"""E7c: continuation breaker (allowed part norm fixed) for Corollary 7.2 (range 1 in k_x is empty), with a positive control.

Start: a degree 1 model of box range (2, 2) (the 31/48 family lift -hh^T, small split).
Split its harmonics into allowed and forbidden. Stage j scales the forbidden part by c_j
(1, 0.7, 0.49, ..., then 0) with its shape frozen, and maximises r_E over the allowed part only,
keeping deg n = +-1 (checkpoint and revert). Output: best r_E at each c_j.
  test   : forbidden = all harmonics with |R_x| = 2.   Claim predicts r_E -> 0 as c -> 0.
  control: forbidden = (|R_x| = 2 and |R_y| >= 1) or (|R_y| = 2 and |R_x| >= 1).
           -hh^T with h = (sin x, sin y, 1 - cos x - cos y) is allowed and has r_E of order 0.1,
           so a working optimiser should keep r_E away from 0 at c = 0.
usage: python e7b_range1_continuation.py mode L steps_per_stage [lr] [ratio]
"""
import sys, math, time, torch
torch.set_default_dtype(torch.float64)
mode = sys.argv[1]; L = int(sys.argv[2]); SPS = int(sys.argv[3]); LR = float(sys.argv[4]) if len(sys.argv) > 4 else 3e-3
dx = dy = 2; CHECK = 20; b = 11 / 32

k1 = torch.arange(L) * 2 * math.pi / L
KX, KY = torch.meshgrid(k1, k1, indexing="ij")
Rs = [(a, c) for a in range(-dx, dx + 1) for c in range(-dy, dy + 1) if (a > 0) or (a == 0 and c > 0)]
if mode == "test":
    forb = torch.tensor([abs(a) == 2 for a, c in Rs])
else:
    forb = torch.tensor([(abs(a) == 2 and abs(c) >= 1) or (abs(c) == 2 and abs(a) >= 1) for a, c in Rs])
cosT = torch.stack([torch.cos(a * KX + c * KY) for a, c in Rs])
sinT = torch.stack([torch.sin(a * KX + c * KY) for a, c in Rs])

cx, cy, sx, sy = torch.cos(KX), torch.cos(KY), torch.sin(KX), torch.sin(KY)
rho = 0.8
p = 1.5 - (cx + cy) / 2 - cx * cy / 2
h = torch.stack([rho * ((1 - b) * sx + b * sx * cy), rho * ((1 - b) * sy + b * sy * cx), p - rho ** 2 / 2], -1)
H0 = -h[..., :, None] * h[..., None, :] + 2e-3 * (h ** 2).sum(-1).max() * torch.diag(torch.tensor([0.0, 0.3, 0.7]))
C0 = H0.mean((0, 1)).clone()
C = torch.einsum('rxy,xyij->rij', cosT, H0) * 2 / L ** 2
S = torch.einsum('rxy,xyij->rij', sinT, H0) * 2 / L ** 2
Cf, Sf = (C * forb[:, None, None]).clone(), (S * forb[:, None, None]).clone()   # frozen forbidden shape
Ca, Sa = (C * (~forb)[:, None, None]).clone(), (S * (~forb)[:, None, None]).clone()
params = [C0.requires_grad_(), Ca.requires_grad_(), Sa.requires_grad_()]
mask = (~forb)[:, None, None].double()

def sym(M): return (M + M.transpose(-1, -2)) / 2

I3 = torch.eye(3)
def tl(M): return M - (M.diagonal(dim1=-2, dim2=-1).sum(-1) / 3)[..., None, None] * I3
def allowed_norm():
    return torch.sqrt((tl(sym(C0)) ** 2).sum() + (tl(sym(Ca * mask)) ** 2).sum() + (tl(sym(Sa * mask)) ** 2).sum())
NA0 = allowed_norm().detach()
def eigs(c):
    # allowed part held at its initial traceless norm, so c is the true relative weight of the forbidden part
    sc = NA0 / allowed_norm()
    CC = sym(sc * Ca * mask + c * Cf); SS = sym(sc * Sa * mask + c * Sf)
    H = sc * sym(C0) + torch.einsum('rxy,rij->xyij', cosT, CC) + torch.einsum('rxy,rij->xyij', sinT, SS)
    w, V = torch.linalg.eigh(H)
    rE = (w[..., 1] - w[..., 0]).min() / (w[..., 2].max() - w[..., 0].min())
    split = (w[..., 2] - w[..., 1]).min() / (w[..., 2].max() - w[..., 0].min())
    return rE, split, V[..., :, 0].detach()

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

RATIO = float(sys.argv[5]) if len(sys.argv) > 5 else 0.7
schedule = [RATIO ** j for j in range(int(math.log(0.01) / math.log(RATIO)) + 2)] + [0.0]
t0 = time.time()
with torch.no_grad():
    rE, sp, n = eigs(1.0)
print(f"START mode={mode} L={L} n_forb={int(forb.sum())}/{len(Rs)} rE={rE.item():.5f} deg={degree(n)}", flush=True)
alive = True
for c in schedule:
    if not alive:
        print(f"c={c:.4f} skipped (degree lost earlier)", flush=True); continue
    with torch.no_grad():
        rE, sp, n = eigs(c)
    dg = degree(n)
    if not (abs(abs(dg[0]) - 1) < 0.01 and dg[1] and rE.item() > 1e-6):
        # scaling the forbidden part closed the gap before any optimisation: try from the checkpoint at smaller steps
        print(f"c={c:.4f} entry FAIL: rE={rE.item():.2e} split={sp.item():.2e} deg={dg[0]:+.3f} seams_ok={dg[1]} (which check failed: deg, seams or gap)", flush=True)
        alive = False; continue
    ckpt = [q.detach().clone() for q in params]; best = rE.item()
    opt = torch.optim.Adam(params, lr=LR); lr = LR
    for it in range(1, SPS + 1):
        rE, sp, n = eigs(c)
        loss = -rE - 0.1 * torch.clamp(sp, max=0.01)   # keep the top pair from merging (eigh gradients)
        opt.zero_grad(); loss.backward(); opt.step()
        if it % CHECK == 0:
            with torch.no_grad():
                rE, sp, n = eigs(c)
            dg = degree(n)
            good = abs(abs(dg[0]) - 1) < 0.01 and dg[1] and math.isfinite(rE.item()) and rE.item() > 0
            if good:
                ckpt = [q.detach().clone() for q in params]; best = max(best, rE.item())
            else:
                with torch.no_grad():
                    for q, q0 in zip(params, ckpt): q.copy_(q0)
                lr *= 0.5; opt = torch.optim.Adam(params, lr=lr)
            if lr < 1e-6: break
    with torch.no_grad():
        for q, q0 in zip(params, ckpt): q.copy_(q0)
    print(f"c={c:.4f} best rE={best:.5f} t={time.time()-t0:.0f}s", flush=True)
print(f"END mode={mode}", flush=True)
