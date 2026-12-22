"""E1: minimal polynomial degree of a local 'bubble' profile.

Question: is there a real symmetric 3x3 matrix polynomial P(z), z = (x, y) in R^2,
of total degree m, whose bottom eigenvector n(z) (lifted to S^2, n -> e3 at infinity)
has degree 1 while the bottom gap lambda_2 - lambda_1 stays >= 1 everywhere?

Complex 2x2 analog: P = x sx + y sy + (x^2+y^2-1) sz has m = 2.
If real 3x3 needs m = 4, the ideality-gap law changes exponent (T ~ (gap/W)^(2/m)).

We maximize the signed covered solid angle S (in units of 4 pi) of the lifted bottom
eigenvector with a penalty for gap < 1. Top-degree part is constrained to have e3 as
its bottom eigenvector in every direction, so n -> +-e3 at infinity.

usage: python e1_profile_search.py m n_starts iters
"""
import sys, math, torch
torch.set_default_dtype(torch.float64)

m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
NST = int(sys.argv[2]) if len(sys.argv) > 2 else 20
IT = int(sys.argv[3]) if len(sys.argv) > 3 else 400

# polar grid, r = t/(1-t)
NT, NA = 120, 96
t = (torch.arange(NT) + 0.5) / NT * 0.985
rr = t / (1 - t)
ang = torch.arange(NA) / NA * 2 * math.pi
R, A = torch.meshgrid(rr, ang, indexing="ij")
X, Y = R * torch.cos(A), R * torch.sin(A)

# monomials up to degree m
mons = [(i, j) for d in range(m + 1) for i in range(d + 1) for j in [d - i]]
top = [k for k, (i, j) in enumerate(mons) if i + j == m]

def sym(v):  # 6 -> 3x3 symmetric
    M = torch.zeros(v.shape[:-1] + (3, 3))
    idx = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    for k, (a, b) in enumerate(idx):
        M[..., a, b] = v[..., k]
        M[..., b, a] = v[..., k]
    return M

def build(par):
    coef = par.view(len(mons), 6).clone()
    # top-degree part: block diagonal with e3 bottom: zero the (0,2),(1,2) entries
    for k in top:
        coef[k, 4] = 0.0
        coef[k, 5] = 0.0
    P = 0
    for k, (i, j) in enumerate(mons):
        P = P + (X ** i * Y ** j)[..., None, None] * sym(coef[k])
    return P, coef

def top_ok(coef):
    # bottom eigval of top part must be the e3 entry, with margin, for all directions
    th = torch.linspace(0, 2 * math.pi, 181)
    Bt = 0
    for k in top:
        i, j = mons[k]
        Bt = Bt + (torch.cos(th) ** i * torch.sin(th) ** j)[:, None, None] * sym(coef[k])
    b = Bt[:, :2, :2]
    lam2 = torch.linalg.eigvalsh(b)[:, 0]
    beta = Bt[:, 2, 2]
    return (lam2 - beta)  # want > 0

def lifted_n(P):
    w, V = torch.linalg.eigh(P)
    n = V[..., :, 0]
    gap = w[..., 1] - w[..., 0]
    # fix sign: outermost ring n.e3 > 0, then propagate inward along rays
    s = torch.sign(n[-1, :, 2]).detach()
    s[s == 0] = 1
    out = [n[-1] * s[:, None]]
    for i in range(NT - 2, -1, -1):
        prev = out[-1]
        cur = n[i]
        sg = torch.sign((cur * prev).sum(-1)).detach()
        sg[sg == 0] = 1
        out.append(cur * sg[:, None])
    out = torch.stack(out[::-1], 0)
    return out, gap

def solid_angle(n):
    # sum over polar plaquettes of signed spherical areas (two triangles)
    a = n[:-1, :]; b = n[1:, :]; c = torch.roll(n[1:, :], -1, 1); d = torch.roll(n[:-1, :], -1, 1)
    def tri(p, q, r):
        num = (p * torch.cross(q, r, dim=-1)).sum(-1)
        den = 1 + (p * q).sum(-1) + (q * r).sum(-1) + (r * p).sum(-1)
        return 2 * torch.atan2(num, den)
    S = tri(a, b, c) + tri(a, c, d)
    # add the inner cap (center point region): r from 0 to first ring
    return S.sum() / (4 * math.pi)

best = None
g = torch.Generator().manual_seed(0)
for st in range(NST):
    par = (torch.randn(len(mons) * 6, generator=g) * 1.0).requires_grad_(True)
    opt = torch.optim.Adam([par], lr=0.03)
    for it in range(IT):
        P, coef = build(par)
        n, gap = lifted_n(P)
        S = solid_angle(n)
        pen = torch.relu(1.0 - gap).pow(2).mean() * 50 + torch.relu(0.2 - top_ok(coef)).pow(2).sum() * 50
        loss = -S.abs() + pen + 1e-4 * (par ** 2).sum()
        opt.zero_grad(); loss.backward(); opt.step()
    with torch.no_grad():
        P, coef = build(par)
        n, gap = lifted_n(P)
        S = solid_angle(n).item()
        mg = gap.min().item()
        tm = top_ok(coef).min().item()
    print(f"m={m} start={st} S={S:+.4f} mingap={mg:.4f} topmargin={tm:.4f}", flush=True)
    if mg > 0.9 and tm > 0.05 and (best is None or abs(S) > abs(best[0])):
        best = (S, mg, tm, par.detach().clone())
print("BEST", None if best is None else (round(best[0], 4), round(best[1], 4), round(best[2], 4)))
if best is not None:
    torch.save(best[3], f"e1_best_m{m}.pt")
