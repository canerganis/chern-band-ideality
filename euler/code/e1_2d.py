"""E1c: degree-2 real symmetric 3x3 profiles P(x,y) over the whole plane.

P = A0 + x A1 + y A2 + x^2 B1 + x y B2 + y^2 B3.
A0 and the top part B(theta) have e3 as simple bottom eigenvector; v(z) = (P_13, P_23)
is then affine with (generically) one zero, put at the origin by construction (A0 block diag).
Degree of the lifted bottom eigenvector = +-1 iff the tracked eigenvector flips along a ray
AND the gap stays open on the whole plane. Step 1 filters by the theta = 0 ray, step 2
checks the gap on a polar grid (rho projectivised) and all rays, step 3 integrates the solid angle.

usage: python e1_2d.py samples seed
"""
import sys, numpy as np
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 2
rng = np.random.default_rng(seed)

def rsym(k):
    a = rng.standard_normal((k, 3, 3)); return (a + a.transpose(0, 2, 1)) / 2

def blockdiag_e3_bottom(k, margin=0.05):
    a = rsym(k); a[:, 0, 2] = a[:, 2, 0] = a[:, 1, 2] = a[:, 2, 1] = 0
    w = np.linalg.eigvalsh(a[:, :2, :2])[:, 0]
    a[:, 2, 2] = w - np.abs(rng.standard_normal(k)) - margin
    return a

psi = np.linspace(0, np.pi, 241)[:-1]
rho = np.tan(psi / 2)
wgt = 1 / (1 + rho ** 2)  # positive rescale, degree 2

def ray_P(A0, A1, A2, B1, B2, B3, th):
    c, s = np.cos(th), np.sin(th)
    A = c * A1 + s * A2
    B = c * c * B1 + c * s * B2 + s * s * B3
    return (A0[:, None] + rho[None, :, None, None] * A[:, None] + (rho ** 2)[None, :, None, None] * B[:, None]) * wgt[None, :, None, None]

def track_end(P):
    w, V = np.linalg.eigh(P)
    n = V[..., :, 0]
    gap = (w[..., 1] - w[..., 0]) / (np.abs(w).max(-1) + 1e-300)
    s = np.sign(n[:, 0, 2]); s[s == 0] = 1
    cur = n[:, 0] * s[:, None]; ms = np.ones(P.shape[0])
    for i in range(1, n.shape[1]):
        d = (n[:, i] * cur).sum(-1); sg = np.sign(d); sg[sg == 0] = 1
        cur = n[:, i] * sg[:, None]; ms = np.minimum(ms, np.abs(d))
    # end at rho -> inf: compare with bottom eigvec of B (e3)
    return cur[:, 2], gap.min(-1), ms

def top_ok(B1, B2, B3):
    th = np.linspace(0, np.pi, 91)
    ok = np.ones(B1.shape[0], bool)
    for t in th:
        c, s = np.cos(t), np.sin(t)
        B = c * c * B1 + c * s * B2 + s * s * B3
        w = np.linalg.eigvalsh(B[:, :2, :2])[:, 0]
        ok &= (w - B[:, 2, 2]) > 0.02
    return ok

thetas = np.linspace(0, 2 * np.pi, 49)[:-1]
batch = 20000; tot = 0; n1 = 0; n2 = 0; best = []
while tot < NS:
    k = min(batch, NS - tot); tot += k
    A0 = blockdiag_e3_bottom(k)
    A1 = rsym(k) * np.exp(rng.standard_normal((k, 1, 1)))
    A2 = rsym(k) * np.exp(rng.standard_normal((k, 1, 1)))
    B1, B2, B3 = rsym(k), rsym(k), rsym(k)
    for Bq in (B1, B2, B3):
        Bq[:, 0, 2] = Bq[:, 2, 0] = Bq[:, 1, 2] = Bq[:, 2, 1] = 0
    # make top part e3-bottom: shift e3 entries down
    B1[:, 2, 2] -= 3; B3[:, 2, 2] -= 3
    ok = top_ok(B1, B2, B3)
    idx = np.where(ok)[0]
    if len(idx) == 0: continue
    end, g, ms = track_end(ray_P(A0[idx], A1[idx], A2[idx], B1[idx], B2[idx], B3[idx], 0.0))
    cand = idx[(end < 0) & (g > 1e-3) & (ms > 0.5)]
    n1 += len(cand)
    for i in cand:
        gmin = 1e9; flipall = True
        for th in thetas:
            e, g2, m2 = track_end(ray_P(A0[i:i+1], A1[i:i+1], A2[i:i+1], B1[i:i+1], B2[i:i+1], B3[i:i+1], th))
            gmin = min(gmin, g2[0])
            if not (e[0] < 0 and m2[0] > 0.3):
                flipall = False
                break
        if flipall and gmin > 1e-3:
            n2 += 1
            best.append((gmin, (A0[i], A1[i], A2[i], B1[i], B2[i], B3[i])))
print(f"samples={NS} top_ok&ray0-flip={n1} all-rays-flip&gapped={n2}")
if best:
    best.sort(key=lambda t: -t[0])
    print("best min rel gap:", best[0][0])
    np.save(f"e1_2d_best_seed{seed}.npy", np.array([np.stack(b[1]) for b in best[:20]]))
