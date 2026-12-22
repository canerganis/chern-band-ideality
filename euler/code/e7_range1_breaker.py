"""E7: breaker for Corollary 7.2 (range 1 in k_x is empty).

Claim under test: a real symmetric 3x3 trigonometric H whose harmonics all have |R_x| <= 1
(any |R_y|) cannot have an isolated bottom band with deg n = +-1.

Test: start from a degree 1 model of box range (2, dy) and minimise the share f of the
traceless harmonic weight carried by the forbidden harmonics, keeping r_E >= r_min and
deg n = +-1 (checkpoint and revert, as in e3_feasible.py). If the claim is false, f can be
driven to about 0 with the gap open.
  mode test   : forbidden = all harmonics with |R_x| = 2.     Claim predicts f stays bounded below.
  mode control: forbidden = (|R_x| = 2 and |R_y| >= 1) or (|R_y| = 2 and |R_x| >= 1).
                -hh^T with h = (sin x, sin y, 1 - cos x - cos y) lies in the allowed set, so
                the optimiser should drive f to about 0 (positive control).

usage: python e7_range1_breaker.py mode dy r_min L steps [lr]
"""
import sys, math, time, torch
torch.set_default_dtype(torch.float64)
mode = sys.argv[1]; dy = int(sys.argv[2]); r_min = float(sys.argv[3])
L = int(sys.argv[4]); STEPS = int(sys.argv[5]); LR = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-3
dx = 2; CHECK = 25; b = 11 / 32

k1 = torch.arange(L) * 2 * math.pi / L
KX, KY = torch.meshgrid(k1, k1, indexing="ij")
Rs = [(a, c) for a in range(-dx, dx + 1) for c in range(-dy, dy + 1) if (a > 0) or (a == 0 and c > 0)]
if mode == "test":
    forb = torch.tensor([abs(a) == 2 for a, c in Rs])
elif mode == "control":
    forb = torch.tensor([(abs(a) == 2 and abs(c) >= 1) or (abs(c) == 2 and abs(a) >= 1) for a, c in Rs])
else:
    raise SystemExit("mode must be test or control")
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
    if rE_of(mid) < 2.0 * r_min: lo = mid
    else: hi = mid
rho = (lo + hi) / 2
h = h_family(rho)
H0 = -h[..., :, None] * h[..., None, :]
H0 = H0 + 2e-3 * (h ** 2).sum(-1).max() * torch.diag(torch.tensor([0.0, 0.3, 0.7]))
C0 = H0.mean((0, 1)).clone()
C = torch.einsum('rxy,xyij->rij', cosT, H0) * 2 / L ** 2
S = torch.einsum('rxy,xyij->rij', sinT, H0) * 2 / L ** 2
params = [C0.requires_grad_(), C.requires_grad_(), S.requires_grad_()]
I3 = torch.eye(3)

def sym(M): return (M + M.transpose(-1, -2)) / 2
def traceless(M): return M - (M.diagonal(dim1=-2, dim2=-1).sum(-1) / 3)[..., None, None] * I3

def share():
    w2 = (traceless(sym(C)) ** 2).sum((-1, -2)) + (traceless(sym(S)) ** 2).sum((-1, -2))
    return torch.sqrt(w2[forb].sum() / w2.sum())

def measure():
    H = sym(C0) + torch.einsum('rxy,rij->xyij', cosT, sym(C)) + torch.einsum('rxy,rij->xyij', sinT, sym(S))
    w, V = torch.linalg.eigh(H)
    rE = (w[..., 1] - w[..., 0]).min() / (w[..., 2].max() - w[..., 0].min())
    return rE, V[..., :, 0].detach()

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
    rE, n = measure(); f = share()
dg = degree(n)
print(f"START mode={mode} dx={dx} dy={dy} r_min={r_min} L={L} rho={rho:.4f} n_forb={int(forb.sum())}/{len(Rs)}: f={f.item():.5f} rE={rE.item():.5f} deg={dg}", flush=True)
ckpt = [p.detach().clone() for p in params]
best = (f.item(), rE.item())
opt = torch.optim.Adam(params, lr=LR)
lr = LR; t0 = time.time(); reverts = 0
for it in range(1, STEPS + 1):
    rE, n = measure(); f = share()
    loss = f + 300 * torch.relu(1 - rE / r_min) ** 2
    opt.zero_grad(); loss.backward(); opt.step()
    if it % CHECK == 0:
        with torch.no_grad():
            rE, n = measure(); f = share()
        dg = degree(n)
        good = abs(abs(dg[0]) - 1) < 0.01 and dg[1] and rE.item() >= 0.9 * r_min and math.isfinite(f.item())
        if good:
            ckpt = [p.detach().clone() for p in params]
            if f.item() < best[0]: best = (f.item(), rE.item())
        else:
            reverts += 1
            with torch.no_grad():
                for p, c0 in zip(params, ckpt): p.copy_(c0)
            lr *= 0.5
            opt = torch.optim.Adam(params, lr=lr)
        if it % (CHECK * 20) == 0 or not good:
            print(f"it={it} f={f.item():.5f} rE={rE.item():.5f} deg={dg[0]:+.3f} good={good} lr={lr:.1e} best f={best[0]:.5f} t={time.time()-t0:.0f}s", flush=True)
        if lr < 1e-7: break
print(f"END mode={mode} dy={dy} r_min={r_min} best f={best[0]:.6f} at rE={best[1]:.5f} reverts={reverts}", flush=True)
