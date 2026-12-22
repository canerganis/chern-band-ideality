"""E1b: can a quadratic real symmetric 3x3 profile flip the bottom eigenvector along a ray?

Along a ray z = rho*(cos t, sin t) a degree-2 profile is P(rho) = A0 + rho*A1 + rho^2*B.
Projectivising rho (positive rescaling keeps eigenvectors) gives the half ellipse
  g(psi) = C + cos(psi) D + sin(psi) E, psi in [0, pi],  C = (A0+B)/2, D = (A0-B)/2, E = A1/2.
Degree 1 of the 2D profile (with v affine, unique zero at the origin) requires that the
tracked bottom eigenvector goes from e3 (psi = 0, i.e. rho = 0) to -e3 (psi = pi, rho = inf).
Endpoints: A0 and B have e3 as simple bottom eigenvector.

Control: degree-4 profile P = -h h^T, h = (2 rho, 0, rho^2 - 1) must flip (it does: Chern bubble).
Generic degree m along a ray: P(rho) = sum_k rho^k A_k, A_0 and A_m with e3 bottom.

usage: python e1_ray_flip.py m samples
"""
import sys, numpy as np
m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
NS = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
rng = np.random.default_rng(1)

def rsym(k):
    a = rng.standard_normal((k, 3, 3))
    return (a + a.transpose(0, 2, 1)) / 2

def with_e3_bottom(k):
    a = rsym(k)
    a[:, 0, 2] = a[:, 2, 0] = 0
    a[:, 1, 2] = a[:, 2, 1] = 0
    # shift e3 entry below the 2x2 block min eig by a random positive margin
    w = np.linalg.eigvalsh(a[:, :2, :2])[:, 0]
    a[:, 2, 2] = w - np.abs(rng.standard_normal(k)) - 0.05
    return a

# psi grid: rho = tan(psi/2)^(2/m)?  simplest: rho on a dense log grid incl. 0 and large
rho = np.concatenate([[0.0], np.logspace(-4, 4, 4000)])

def track(Ps):
    # Ps: (k, R, 3, 3); returns final dot with e3 after continuous tracking, min gap rel.
    w, V = np.linalg.eigh(Ps)
    n = V[..., :, 0]  # (k, R, 3)
    gap = w[..., 1] - w[..., 0]
    scale = np.abs(w).max(-1) + 1e-300
    relgap = (gap / scale).min(-1)
    s = np.sign(n[:, 0, 2]); s[s == 0] = 1
    cur = n[:, 0] * s[:, None]
    minstep = np.ones(Ps.shape[0])
    for i in range(1, n.shape[1]):
        nx = n[:, i]
        d = (nx * cur).sum(-1)
        sg = np.sign(d); sg[sg == 0] = 1
        cur = nx * sg[:, None]
        minstep = np.minimum(minstep, np.abs(d))
    return cur[:, 2], relgap, minstep

if m == 0:  # control: Chern bubble, quartic
    h = np.stack([2 * rho, 0 * rho, rho ** 2 - 1], -1)
    P = -h[:, :, None] * h[:, None, :]
    P = P / (1 + rho ** 2)[:, None, None] ** 2
    end, rg, ms = track(P[None])
    print("control quartic flip end dot =", end, "relgap", rg, "minstep", ms)
    sys.exit()

B = 20000
found = 0; flips = []
tot = 0
while tot < NS:
    k = min(B, NS - tot)
    coefs = [with_e3_bottom(k)] + [rsym(k) * np.exp(rng.standard_normal((k, 1, 1)) * 1.5) for _ in range(m - 1)] + [with_e3_bottom(k)]
    # normalise by (1+rho)^m to keep numbers finite (positive rescale, same eigvecs)
    P = sum(coefs[j][:, None] * (rho ** j / (1 + rho) ** m)[None, :, None, None] for j in range(m + 1))
    end, rg, ms = track(P)
    ok = (rg > 1e-3) & (ms > 0.5)
    fl = ok & (end < 0)
    found += fl.sum()
    if fl.any():
        flips.extend(list(rg[fl]))
    tot += k
print(f"m={m} samples={NS} gapped&resolved={int(ok.sum())} (last batch) flips={int(found)}")
if flips:
    print("best relgap among flips:", max(flips))
