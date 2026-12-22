"""E2: ideality-gap trade-off for an Euler class 1 band in real symmetric 3-band lattice models.

H(k) real symmetric 3x3, harmonics |Rx|, |Ry| <= d (range d), co-located orbitals.
Isolated band = bottom band, eigenvector n(k); pair = top two bands (Euler class = deg n).
T_E = (1/8pi) int |grad n|^2 d^2k - 1   (same functional as the Chern two-band T).
r_E = Delta / W, Delta = min_k (lam2 - lam1), W = max lam3 - min lam1.

Start: H0 = -h h^T, h = range-1 Chern family (rho q, p - rho^2/2) with the 31/48 pair (p, q),
so r_E = r^2 and T_E = T(r) ~ (31/48) sqrt(r_E). Then free optimisation of all range-d
coefficients at fixed r_E >= r0 (penalty). If T_E ~ r_E is reachable, the optimiser should
drop T_E far below the sqrt curve.

usage: python e2_lattice.py d r0 L iters [complex]
"""
import sys, math, torch
torch.set_default_dtype(torch.float64)
d = int(sys.argv[1]); r0 = float(sys.argv[2]); L = int(sys.argv[3]); IT = int(sys.argv[4])
CPLX = len(sys.argv) > 5 and sys.argv[5] == "complex"
torch.manual_seed(0)

k1 = torch.arange(L) * 2 * math.pi / L
KX, KY = torch.meshgrid(k1, k1, indexing="ij")
Rs = [(a, b) for a in range(-d, d + 1) for b in range(-d, d + 1) if (a > 0) or (a == 0 and b > 0)]
cosT = torch.stack([torch.cos(a * KX + b * KY) for a, b in Rs])  # (nR, L, L)
sinT = torch.stack([torch.sin(a * KX + b * KY) for a, b in Rs])
Rx = torch.tensor([a for a, b in Rs], dtype=torch.float64)
Ry = torch.tensor([b for a, b in Rs], dtype=torch.float64)

def h_family(rho):
    p = 1.5 - (torch.cos(KX) + torch.cos(KY)) / 2 - torch.cos(KX) * torch.cos(KY) / 2
    qr = (21 / 32) * torch.sin(KX) + (11 / 32) * torch.sin(KX) * torch.cos(KY)
    qi = (21 / 32) * torch.sin(KY) + (11 / 32) * torch.sin(KY) * torch.cos(KX)
    return torch.stack([rho * qr, rho * qi, p - rho ** 2 / 2], -1)

def rE_of(rho):
    h = h_family(rho); m = (h ** 2).sum(-1)
    return (m.min() / m.max()).item()

# pick rho so that r_E(H0) = r0 (bisection on rho)
lo, hi = 1e-3, 1.5
for _ in range(60):
    mid = (lo + hi) / 2
    if rE_of(mid) < 1.15 * r0: lo = mid
    else: hi = mid
rho = (lo + hi) / 2
h = h_family(rho)
H0 = -h[..., :, None] * h[..., None, :]

# project H0 onto range-d coefficients (exact for d >= 2): least squares via orthogonality
def coeffs_from(Hk):
    C0 = Hk.mean((0, 1))
    C = torch.einsum('rxy,xyij->rij', cosT, Hk) * 2 / L ** 2
    S = torch.einsum('rxy,xyij->rij', sinT, Hk) * 2 / L ** 2
    return C0, C, S

C0, C, S = coeffs_from(H0)
# split the exactly degenerate pair of -h h^T slightly (constant, small)
C0 = C0 + 1e-3 * (h ** 2).sum(-1).max() * torch.diag(torch.tensor([0.0, 0.3, 0.7]))
if CPLX:
    # complex Hermitian: add imaginary antisymmetric parts, start at zero
    A0 = torch.zeros(3, 3); AC = torch.zeros(len(Rs), 3, 3); AS = torch.zeros(len(Rs), 3, 3)
    params = [C0, C, S, A0, AC, AS]
else:
    params = [C0, C, S]
for p_ in params: p_.requires_grad_(True)

def sym(M): return (M + M.transpose(-1, -2)) / 2
def asym(M): return (M - M.transpose(-1, -2)) / 2

def build():
    Hr = sym(C0) + torch.einsum('rxy,rij->xyij', cosT, sym(C)) + torch.einsum('rxy,rij->xyij', sinT, sym(S))
    dHx = torch.einsum('rxy,rij->xyij', -sinT * Rx[:, None, None], sym(C)) + torch.einsum('rxy,rij->xyij', cosT * Rx[:, None, None], sym(S))
    dHy = torch.einsum('rxy,rij->xyij', -sinT * Ry[:, None, None], sym(C)) + torch.einsum('rxy,rij->xyij', cosT * Ry[:, None, None], sym(S))
    if not CPLX:
        return Hr, dHx, dHy
    Hi = asym(A0) + torch.einsum('rxy,rij->xyij', cosT, asym(AC)) + torch.einsum('rxy,rij->xyij', sinT, asym(AS))
    dIx = torch.einsum('rxy,rij->xyij', -sinT * Rx[:, None, None], asym(AC)) + torch.einsum('rxy,rij->xyij', cosT * Rx[:, None, None], asym(AS))
    dIy = torch.einsum('rxy,rij->xyij', -sinT * Ry[:, None, None], asym(AC)) + torch.einsum('rxy,rij->xyij', cosT * Ry[:, None, None], asym(AS))
    return torch.complex(Hr, Hi), torch.complex(dHx, dIx), torch.complex(dHy, dIy)

def measure():
    H, dX, dY = build()
    w, V = torch.linalg.eigh(H)
    n = V[..., :, 0]
    # reduced resolvent on the complement of n, uses only the bottom eigenpair (pair may be degenerate)
    I3 = torch.eye(3, dtype=H.dtype)
    Pn = n[..., :, None] * n[..., None, :].conj()
    Rm = torch.linalg.inv(H - w[..., 0, None, None] * I3 + Pn) - Pn
    g = 0
    for dH in (dX, dY):
        Hn = torch.einsum('xyij,xyj->xyi', dH, n)
        dn = torch.einsum('xyij,xyj->xyi', Rm, Hn)
        g = g + (dn.abs() ** 2).sum(-1)
    E = g.sum() * (2 * math.pi / L) ** 2 / (8 * math.pi)
    gap = w[..., 1] - w[..., 0]
    Wd = w[..., 2].max() - w[..., 0].min()
    # hard constraint: every grid point with gap/W below r0 is penalised
    viol = torch.relu(r0 - gap / Wd).pow(2).sum()
    measure.n = n.detach()
    return E - 1, viol, (gap.min() / Wd)

def degree(n):
    """Lift the real line field n on the L x L torus grid and integrate the solid angle."""
    n = n.real.clone() if torch.is_complex(n) else n.clone()
    Lx, Ly = n.shape[0], n.shape[1]
    for j in range(1, Ly):
        if (n[0, j] * n[0, j - 1]).sum() < 0: n[0, j] = -n[0, j]
    for i in range(1, Lx):
        s = torch.sign((n[i] * n[i - 1]).sum(-1)); s[s == 0] = 1
        n[i] = n[i] * s[:, None]
    orient = (torch.sign((n[0] * n[-1]).sum(-1)).min().item(), torch.sign((n[:, 0] * n[:, -1]).sum(-1)).min().item())
    a = n; b = torch.roll(n, -1, 0); c = torch.roll(torch.roll(n, -1, 0), -1, 1); dd = torch.roll(n, -1, 1)
    def tri(p, q, r):
        num = (p * torch.cross(q, r, dim=-1)).sum(-1)
        den = 1 + (p * q).sum(-1) + (q * r).sum(-1) + (r * p).sum(-1)
        return 2 * torch.atan2(num, den)
    S = (tri(a, b, c) + tri(a, c, dd)).sum() / (4 * math.pi)
    return S.item(), orient

T0, v0, rh0 = measure()
deg0 = degree(measure.n)
print(f"d={d} r0={r0} rho={rho:.5f} L={L} complex={CPLX}  start: T_E={T0.item():.6f} rE={rh0.item():.6f} deg={deg0} sqrt-law ref (31/48)sqrt(rE)={31/48*math.sqrt(rh0.item()):.5f}", flush=True)
PEN = float(sys.argv[6]) if len(sys.argv) > 6 else 30.0
opt = torch.optim.LBFGS(params, lr=1, max_iter=20, history_size=50, line_search_fn="strong_wolfe")
best = (T0.item(), rh0.item())
def closure():
    opt.zero_grad()
    T, viol, rh = measure()
    loss = T + PEN * viol / r0 ** 2
    loss.backward()
    return loss
for it in range(IT):
    opt.step(closure)
    with torch.no_grad():
        T, viol, rh = measure()
    if it % max(1, IT // 20) == 0 or it == IT - 1:
        dg = degree(measure.n)
        ok = rh.item() >= 0.97 * r0 and abs(abs(dg[0]) - 1) < 0.02 and min(dg[1]) > 0
        if ok and T.item() < best[0]:
            best = (T.item(), rh.item())
        print(f"it={it} T_E={T.item():.6f} rE={rh.item():.6f} deg={dg[0]:+.4f} orient={dg[1]} T/rE={T.item()/max(rh.item(),1e-9):.4f} T/sqrt(rE)={T.item()/math.sqrt(max(rh.item(),1e-12)):.4f}", flush=True)
print(f"BEST d={d} r0={r0} T_E={best[0]:.6f} at rE={best[1]:.6f}  T/rE={best[0]/best[1]:.4f}  T/sqrt(rE)={best[0]/math.sqrt(best[1]):.4f}")
torch.save([p_.detach() for p_ in params], f"e2_best_d{d}_r{r0}{'_c' if CPLX else ''}.pt")
