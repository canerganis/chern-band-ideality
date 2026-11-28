"""Quantum-geometry inequality probe.

Random gapped 2D tight-binding models -> panel of gauge-invariant, dimensionless
band-geometry quantities -> mine candidate inequalities a >= c * b^alpha ->
attack each candidate with an evolutionary search that tries to violate it.

All geometry is computed from exact dH/dk and band projectors (no finite
differences of eigenvectors), so there is no gauge noise.

Usage: python probe.py [n_batches] [n_attack]
"""
import itertools
import json
import math
import sys
import time

import torch

torch.set_default_dtype(torch.float64)
RS = [(1, 0), (0, 1), (1, 1), (1, -1)]
RMIN = 0.08  # minimum allowed (min direct gap) / (max total bandwidth)
EPS = 1e-9


def kgrid(L):
    k = torch.arange(L) * 2 * math.pi / L
    return torch.meshgrid(k, k, indexing="ij")


def hamiltonian(T0, T, L):
    kx, ky = kgrid(L)
    B, N = T0.shape[0], T0.shape[-1]
    H0 = 0.5 * (T0 + T0.mH)
    H = H0[:, None, None].expand(B, L, L, N, N).clone()
    dHx = torch.zeros_like(H)
    dHy = torch.zeros_like(H)
    for j, (rx, ry) in enumerate(RS):
        ph = torch.exp(1j * (kx * rx + ky * ry))[None, :, :, None, None]
        A = T[:, j][:, None, None] * ph
        H = H + A + A.mH
        dHx = dHx + 1j * rx * (A - A.mH)
        dHy = dHy + 1j * ry * (A - A.mH)
    return H, dHx, dHy


def _d(f, dim, h):
    return (torch.roll(f, -1, dim) - torch.roll(f, 1, dim)) / (2 * h)


def _dd(f, dim, h):
    return (torch.roll(f, -1, dim) + torch.roll(f, 1, dim) - 2 * f) / h**2


def _det3(a):
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))


def features(T0, T, n, L):
    """Return dict of [B] tensors. n = number of occupied bands."""
    H, dHx, dHy = hamiltonian(T0, T, L)
    B, N = T0.shape[0], T0.shape[-1]
    E, U = torch.linalg.eigh(H)
    vx = (U.mH @ dHx @ U)[..., :n, n:]
    vy = (U.mH @ dHy @ U)[..., :n, n:]
    dE = E[..., None, n:] - E[..., :n, None]
    gxx = (vx.abs() ** 2 / dE**2).sum((-1, -2))
    gyy = (vy.abs() ** 2 / dE**2).sum((-1, -2))
    qxy = (vx * vy.conj() / dE**2).sum((-1, -2))
    gxy, om = qxy.real, -2 * qxy.imag
    det = gxx * gyy - gxy**2
    sq = det.clamp_min(0).sqrt()
    trg = gxx + gyy
    w = vx.abs() ** 2 + vy.abs() ** 2
    m = lambda t: t.mean((1, 2))
    M1, M3 = m((w / dE).sum((-1, -2))), m((w / dE**3).sum((-1, -2)))
    gapmin = (E[..., n] - E[..., n - 1]).amin((1, 2))
    gapmax = (E[..., -1] - E[..., 0]).amax((1, 2))
    trG = m(trg)

    # Gaussian curvature of the quantum metric (Brioschi formula)
    h = 2 * math.pi / L
    Eu, Ev, Fu, Fv, Gu, Gv = (_d(gxx, 1, h), _d(gxx, 2, h), _d(gxy, 1, h),
                              _d(gxy, 2, h), _d(gyy, 1, h), _d(gyy, 2, h))
    Evv, Guu, Fuv = _dd(gxx, 2, h), _dd(gyy, 1, h), _d(_d(gxy, 1, h), 2, h)
    A = [[-0.5 * Evv + Fuv - 0.5 * Guu, 0.5 * Eu, Fu - 0.5 * Ev],
         [Fv - 0.5 * Gu, gxx, gxy], [0.5 * Gv, gxy, gyy]]
    Bm = [[torch.zeros_like(gxx), 0.5 * Ev, 0.5 * Gu],
          [0.5 * Ev, gxx, gxy], [0.5 * Gu, gxy, gyy]]
    ok = det > 1e-8 * trg**2 + 1e-14
    Kd = torch.where(ok, (_det3(A) - _det3(Bm)) / det.clamp_min(1e-300) ** 1.5,
                     torch.zeros_like(det))

    # real-space projector
    Uo = U[..., :n]
    P = Uo @ Uo.mH
    wR = (torch.fft.ifft2(P, dim=(1, 2)).abs() ** 2).sum((-1, -2))
    r = torch.fft.fftfreq(L, 1.0 / L)
    R2 = r[:, None] ** 2 + r[None, :] ** 2
    Ps = P[:, ::2, ::2].reshape(B, -1, N * N)
    ov = (Ps @ Ps.mH).real

    f = dict(
        trG=trG,
        V=m(sq),                                  # quantum volume / (2pi)^2
        B=m(om.abs()) / 2,                        # <|Berry curv|>/2
        m1=M1 / gapmin, m3=M3 * gapmin,
        r=gapmin / gapmax,
        varg=m((trg - trG[:, None, None]) ** 2) / trG**2,
        gmax=trg.amax((1, 2)), gmin=trg.amin((1, 2)),
        Soff=n - wR[:, 0, 0],
        mu4=(R2**2 * wR).sum((1, 2)),
        wNN=wR[:, 1, 0] + wR[:, -1, 0] + wR[:, 0, 1] + wR[:, 0, -1],
        sys=torch.minimum((gxx.sqrt().sum(1) * h).amin(1),
                          (gyy.sqrt().sum(2) * h).amin(1)),
        D2=n - ov.amin((1, 2)),
    )
    aux = dict(
        chern=2 * math.pi * m(om),
        Kint=2 * math.pi * m(Kd), Kabs=2 * math.pi * m(Kd.abs()),
        degfrac=m((~ok).double()),
        mu2err=((R2 * wR).sum((1, 2)) - 2 * trG).abs() / trG,
        qgt_margin=(sq - om.abs() / 2).amin(1).amin(1) / trG,
    )
    return f, aux


def sample(B, N, real, gen):
    s0 = 10 ** (torch.rand(B, 1, 1, generator=gen) * 2 - 1)
    st = 10 ** (torch.rand(B, len(RS), 1, 1, generator=gen) * 1.5 - 1)
    T0 = torch.complex(torch.randn(B, N, N, generator=gen),
                       torch.randn(B, N, N, generator=gen)) * s0
    T = torch.complex(torch.randn(B, len(RS), N, N, generator=gen),
                      torch.randn(B, len(RS), N, N, generator=gen)) * st
    if real:
        T0, T = T0.real + 0j, T.real + 0j
    return T0, T


def valid(f, aux):
    v = f["r"] >= RMIN
    v &= (aux["chern"] - aux["chern"].round()).abs() < 0.02
    v &= aux["mu2err"] < 0.02
    for t in f.values():
        v &= torch.isfinite(t)
    return v


CONFIGS = [(N, n, real) for N in (2, 3, 4) for n in range(1, N)
           for real in (False, True) if n <= N // 2 or N == 3]


def rho(f, a, b, alpha):
    return torch.log(f[a].clamp_min(1e-300)) - alpha * torch.log(f[b].clamp_min(1e-300))


def attack(cfg, a, b, alpha, seeds, L, gens, gen):
    """Evolutionary search trying to push rho below its sampled minimum."""
    N, n, real = cfg
    T0, T = seeds
    sigma, best, binfo = 0.25, float("inf"), None
    for g in range(gens):
        k = 128 // T0.shape[0] + 1
        c0, c = T0.repeat(k, 1, 1), T.repeat(k, 1, 1, 1)
        n0 = torch.complex(torch.randn(c0.shape, generator=gen), torch.randn(c0.shape, generator=gen))
        n1 = torch.complex(torch.randn(c.shape, generator=gen), torch.randn(c.shape, generator=gen))
        if real:
            n0, n1 = n0.real + 0j, n1.real + 0j
        c0 = torch.cat([T0, c0 + sigma * n0 * c0.abs().mean((1, 2), keepdim=True)])
        c = torch.cat([T, c + sigma * n1 * c.abs().mean((1, 2, 3), keepdim=True)])
        f, ax = features(c0, c, n, L)
        val = rho(f, a, b, alpha)
        bad = ~valid(f, ax) | (f[a] <= EPS) | (f[b] <= EPS)
        val = torch.where(bad, torch.full_like(val, float("inf")), val)
        idx = torch.argsort(val)[:12]
        T0, T = c0[idx], c[idx]
        if val[idx[0]] < best:
            best = val[idx[0]].item()
            binfo = {k_: f[k_][idx[0]].item() for k_ in (a, b, "r", "trG")}
        sigma *= 0.96
    return best, binfo


def main():
    nb = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    natk = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    L, Bsz = 32, 96
    gen = torch.Generator().manual_seed(0)
    t0 = time.time()
    store = {}
    for cfg in CONFIGS:
        N, n, real = cfg
        fs, auxs, ps = [], [], []
        for _ in range(nb):
            T0, T = sample(Bsz, N, real, gen)
            f, aux = features(T0, T, n, L)
            v = valid(f, aux)
            fs.append({k: t[v] for k, t in f.items()})
            auxs.append({k: t[v] for k, t in aux.items()})
            ps.append((T0[v], T[v]))
        f = {k: torch.cat([x[k] for x in fs]) for k in fs[0]}
        aux = {k: torch.cat([x[k] for x in auxs]) for k in auxs[0]}
        store[cfg] = (f, aux, (torch.cat([p[0] for p in ps]), torch.cat([p[1] for p in ps])))
        ch = aux["chern"]
        nd = aux["degfrac"] == 0
        print(f"cfg N={N} n={n} real={real}: {len(ch)} gapped | "
              f"chern non-integer max {(ch - ch.round()).abs().max():.1e} | "
              f"|C|>0 frac {(ch.round().abs() > 0).double().mean():.2f} | "
              f"mu2 relerr max {aux['mu2err'].max():.1e} | "
              f"min QGT margin {aux['qgt_margin'].min():.1e} | "
              f"nondegenerate {int(nd.sum())}, |Kint| median there "
              f"{(aux['Kint'][nd].abs().median().item() if nd.any() else float('nan')):.2e}",
              flush=True)
    print(f"sampling done in {time.time() - t0:.0f}s", flush=True)

    names = list(next(iter(store.values()))[0].keys())
    allf = {k: torch.cat([store[c][0][k] for c in CONFIGS]) for k in names}
    owner = torch.cat([torch.full((len(store[c][0]["r"]),), i) for i, c in enumerate(CONFIGS)])
    local = torch.cat([torch.arange(len(store[c][0]["r"])) for c in CONFIGS])
    cands = []
    for a, b in itertools.permutations(names, 2):
        mask = (allf[a] > EPS) & (allf[b] > EPS)
        if mask.sum() < 200:
            continue
        for alpha in (0.5, 1.0, 2.0):
            v = rho(allf, a, b, alpha)[mask]
            lo, q1, q50 = v.min().item(), v.quantile(0.01).item(), v.quantile(0.5).item()
            if q50 - lo < 0.05:
                continue
            sharp = (q1 - lo) / (q50 - lo)
            i = torch.nonzero(mask)[v.argmin()].item()
            cands.append(dict(a=a, b=b, alpha=alpha, lo=lo, sharp=sharp, i=i))
    cands.sort(key=lambda c: c["sharp"])
    # keep the sharpest candidate per (a,b)
    seen, top = set(), []
    for c in cands:
        if (c["a"], c["b"]) in seen:
            continue
        seen.add((c["a"], c["b"]))
        top.append(c)
    top = top[:natk]
    print(f"{len(cands)} pair/exponent combos scanned, attacking {len(top)}", flush=True)

    report = []
    for c in top:
        cfg = CONFIGS[owner[c["i"]]]
        f, _, (T0, T) = store[cfg]
        v = rho(f, c["a"], c["b"], c["alpha"])
        v = torch.where((f[c["a"]] > EPS) & (f[c["b"]] > EPS), v, torch.full_like(v, float("inf")))
        idx = torch.argsort(v)[:12]
        best, info = attack(cfg, c["a"], c["b"], c["alpha"], (T0[idx], T[idx]), L, 50, gen)
        row = dict(rel=f"{c['a']} >= c * {c['b']}^{c['alpha']}", c_sampled=math.exp(c["lo"]),
                   c_attacked=math.exp(best), drop=c["lo"] - best, sharp=c["sharp"],
                   cfg=str(cfg), at=info)
        report.append(row)
        print(json.dumps(row), flush=True)
    with open("out_report.json", "w") as fh:
        json.dump(report, fh, indent=1)
    print(f"total {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
