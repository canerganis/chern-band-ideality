"""Numerical checks for proof_nband.md (CPU, each call well under two minutes).

python nband_check.py spectral [L]   Theorem A chain on the three band family, QWZ and random models
python nband_check.py pencil         Theorem D: random affine pencils, extremal versus middle eigenline
python nband_check.py proj           Lemma P: E[1/|proj_Pi psi|^2] = N - 1
python nband_check.py grad           Lemma 2: max tr g <= d^2 W^2 / (2 D^2) on random models
python nband_check.py ladder         Section 6.3: lowest band bubble of an affine pencil with a slowly closing gap

Conventions as in proof_nband.md Section 1. Lattice gauge discretisation:
u_mu(k) = phase <psi_k, psi_{k+mu}>, (D_mu eta)_k = (conj(u_mu) eta_{k+mu} - eta_k)/h,
D_z = (D_x - i D_y)/2, D_zb = (D_x + i D_y)/2.
"""
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl


def three_band(kx, ky, rho, mu=1.0, kap=2.0):
    q = np.sin(kx) + 1j * np.sin(ky)
    m = mu * (2 - np.cos(kx) - np.cos(ky))
    H = np.zeros(kx.shape + (3, 3), complex)
    H[..., 0, 0] = m
    H[..., 1, 1] = -m
    H[..., 2, 2] = -kap * m
    H[..., 0, 2] = -np.conj(q)
    H[..., 2, 0] = -q
    H[..., 1, 2] = rho
    H[..., 2, 1] = rho
    return H


def qwz(kx, ky, m=1.0):
    H = np.zeros(kx.shape + (2, 2), complex)
    hz = m + np.cos(kx) + np.cos(ky)
    H[..., 0, 0] = hz
    H[..., 1, 1] = -hz
    H[..., 0, 1] = np.sin(kx) - 1j * np.sin(ky)
    H[..., 1, 0] = np.sin(kx) + 1j * np.sin(ky)
    return H


def random_model(N, d, rng):
    """Random Hermitian trigonometric polynomial of range d (harmonics |rx|,|ry| <= d)."""
    coef = {}
    for rx in range(-d, d + 1):
        for ry in range(-d, d + 1):
            if (rx, ry) > (0, 0):
                coef[(rx, ry)] = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    A0 = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
    A0 = A0 + A0.conj().T

    def Hfun(kx, ky):
        H = np.zeros(kx.shape + (N, N), complex) + A0
        for (rx, ry), c in coef.items():
            ph = np.exp(1j * (rx * kx + ry * ky))[..., None, None]
            H = H + ph * c + np.conj(ph) * c.conj().T
        return H
    return Hfun


def band_data(Hfun, L, band):
    k = 2 * np.pi * np.arange(L) / L
    kx, ky = np.meshgrid(k, k, indexing="ij")
    w, v = np.linalg.eigh(Hfun(kx, ky))
    psi = v[..., band]
    n = w.shape[-1]
    gap = np.inf
    if band > 0:
        gap = min(gap, (w[..., band] - w[..., band - 1]).min())
    if band < n - 1:
        gap = min(gap, (w[..., band + 1] - w[..., band]).min())
    return psi, gap, w.max() - w.min()


def geometry(psi):
    """Gauge invariant lattice quantities (second order accurate in h)."""
    L = psi.shape[0]
    h = 2 * np.pi / L
    ox = np.einsum("xyi,xyi->xy", psi.conj(), np.roll(psi, -1, 0))
    oy = np.einsum("xyi,xyi->xy", psi.conj(), np.roll(psi, -1, 1))
    ux, uy = ox / abs(ox), oy / abs(oy)
    Fp = np.angle(ox * np.roll(oy, -1, 0) * np.roll(ox, -1, 1).conj() * oy.conj())
    C = Fp.sum() / (2 * np.pi)
    gx, gy = (1 - abs(ox) ** 2) / h ** 2, (1 - abs(oy) ** 2) / h ** 2      # on links
    trg = 0.5 * (gx + np.roll(gx, 1, 0)) + 0.5 * (gy + np.roll(gy, 1, 1))  # on sites
    # curvature density on sites: mean of the four adjacent plaquettes
    F = (Fp + np.roll(Fp, 1, 0) + np.roll(Fp, 1, 1) + np.roll(np.roll(Fp, 1, 0), 1, 1)) / (4 * h * h)
    T = (gx.sum() + gy.sum()) * h * h / (2 * np.pi) - abs(round(C))
    return dict(L=L, h=h, ux=ux, uy=uy, C=C, trg=trg, F=F, T=T)


def cov_laplacian(ux, uy):
    """-Delta_A = Dx^dagger Dx + Dy^dagger Dy with forward covariant differences (no doublers)."""
    L = ux.shape[0]
    h = 2 * np.pi / L
    n = L * L
    idx = np.arange(n).reshape(L, L)
    I = sp.identity(n, format="csr", dtype=complex)
    Sx = sp.csr_matrix((np.conj(ux).ravel(), (idx.ravel(), np.roll(idx, -1, 0).ravel())), shape=(n, n))
    Sy = sp.csr_matrix((np.conj(uy).ravel(), (idx.ravel(), np.roll(idx, -1, 1).ravel())), shape=(n, n))
    Dx, Dy = (Sx - I) / h, (Sy - I) / h
    return (Dx.conj().T @ Dx + Dy.conj().T @ Dy).tocsr()


def low_eigs(K, k=2):
    vals, vecs = spl.eigsh(K.tocsc(), k=k, sigma=-1e-4, which="LM")
    o = np.argsort(vals)
    return vals[o], vecs[:, o]


def spectral_report(name, Hfun, L, band, d):
    psi, gap, W = band_data(Hfun, L, band)
    g = geometry(psi)
    h = g["h"]
    n = L * L
    sgn = 1.0 if g["C"] > 0 else -1.0
    Fd = sp.diags((sgn * g["F"]).ravel())
    Lap = cov_laplacian(g["ux"], g["uy"])
    Ksmall = 0.25 * (Lap - Fd)      # quadratic form ||D_small eta||^2, has the kernel theta
    Kmain = 0.25 * (Lap + Fd)       # quadratic form ||D_small^* eta||^2 = D_small D_small^*
    T = g["T"]
    Lam2 = g["trg"].max()
    r = gap / W
    lam0 = low_eigs(Kmain, 1)[0][0]
    vals, vecs = low_eigs(Ksmall, 2)
    theta = vecs[:, 0] / np.sqrt((abs(vecs[:, 0]) ** 2).sum() * h * h)
    s = psi.reshape(n, -1)
    V = (theta.conj()[:, None] * s).sum(0) * h * h
    dist2 = 4 * np.pi ** 2 - (abs(V) ** 2).sum()
    lhs = sum((s[:, i].conj() @ (Ksmall @ s[:, i])).real * h * h for i in range(s.shape[1]))
    # moment inequality: M = int Q d_main psi psi^dagger, central differences in a parallel gauge
    def cdiff(axis, u):
        f = np.conj(u)[..., None] * np.roll(psi, -1, axis)
        bk = np.roll(u[..., None] * psi, 1, axis)
        return (f - bk) / (2 * h)
    dx, dy = cdiff(0, g["ux"]), cdiff(1, g["uy"])
    dmain = 0.5 * (dx + sgn * 1j * dy)
    dsmall = 0.5 * (dx - sgn * 1j * dy)
    M = np.einsum("xyi,xyj->ij", dmain, psi.conj()) * h * h
    Msm = np.einsum("xyi,xyj->ij", dsmall, psi.conj()) * h * h
    Mnorm2 = (abs(M) ** 2).sum()
    print(f"{name:<22} L={L} C={g['C']:+.3f} r={r:.4f} T={T:.5f}")
    print(f"   Lemma 2: max tr g = {Lam2:.3f} <= d^2/(2 r^2) = {d*d/(2*r*r):.3f}   ratio {Lam2*2*r*r/(d*d):.4f}")
    print(f"   sum <s_i, K_small s_i> = {lhs:.5f}  pi T/2 = {np.pi*T/2:.5f}")
    print(f"   K_small: kernel eig {vals[0]:.2e}, first excited {vals[1]:.5f};  lam0 = inf spec K_main = {lam0:.5f}")
    print(f"   dist^2 = 4pi^2 - |int conj(theta) psi|^2 = {dist2:.5f} >= pi/(2 Lam^2) = {np.pi/(2*Lam2):.5f}")
    print(f"   chain: pi T/2 = {np.pi*T/2:.5f} >= lam1*dist^2 = {vals[1]*dist2:.5f} >= lam0*pi/(2 Lam^2) = {lam0*np.pi/(2*Lam2):.6f}")
    print(f"   Theorem A0: T = {T:.5f} >= lam0/Lam^2 = {lam0/Lam2:.6f}   (T Lam^2 = {T*Lam2:.4f}, lam0 = {lam0:.4f}, 1/pi = 0.3183)")
    print(f"   moment: |M|^2/(2 pi^3) = {Mnorm2/(2*np.pi**3):.5f} <= T; |M + Msmall^dagger| = {np.linalg.norm(M + Msm.conj().T):.1e}; T/r^2 = {T/r**2:.2f} vs 2/(pi d^2) = {2/(np.pi*d*d):.3f}")
    ok = (Lam2 <= d * d / (2 * r * r) * 1.001 and T >= lam0 / Lam2 and Mnorm2 / (2 * np.pi ** 3) <= T * 1.01
          and dist2 >= np.pi / (2 * Lam2) * 0.99 and np.pi * T / 2 >= vals[1] * dist2 * 0.98)
    print("   all inequalities hold:", ok, flush=True)
    return ok


def run_spectral(L):
    ok = True
    for rho in (0.4, 0.3):
        ok &= spectral_report(f"three band rho={rho}", lambda a, b: three_band(a, b, rho), L, 1, 1)
    ok &= spectral_report("three band mu=.3 kap=4 rho=.3", lambda a, b: three_band(a, b, 0.3, 0.3, 4.0), L, 1, 1)
    ok &= spectral_report("QWZ m=1 lower", lambda a, b: qwz(a, b, 1.0), min(L, 128), 0, 1)
    rng = np.random.default_rng(7)
    found = 0
    tries = 0
    while found < 2 and tries < 400:
        tries += 1
        N = int(rng.integers(3, 5))
        Hf = random_model(N, 1, rng)
        for band in range(N):
            psi, gap, W = band_data(Hf, 24, band)
            if gap / W < 0.03:
                continue
            c = geometry(psi)["C"]
            if abs(abs(c) - 1) < 1e-6:
                ok &= spectral_report(f"random N={N} band {band}", Hf, min(L, 160), band, 1)
                found += 1
                break
    print("SPECTRAL CHECK", "PASSED" if ok else "FAILED")


def run_grad():
    rng = np.random.default_rng(3)
    worst = 0.0
    for t in range(60):
        N = int(rng.integers(2, 6))
        d = int(rng.integers(1, 3))
        Hf = random_model(N, d, rng)
        for band in range(N):
            psi, gap, W = band_data(Hf, 48, band)
            if gap / W < 0.01:
                continue
            # exact tr g from perturbation theory on the grid
            k = 2 * np.pi * np.arange(48) / 48
            kx, ky = np.meshgrid(k, k, indexing="ij")
            e = 1e-5
            w, v = np.linalg.eigh(Hf(kx, ky))
            Hx = (Hf(kx + e, ky) - Hf(kx - e, ky)) / (2 * e)
            Hy = (Hf(kx, ky + e) - Hf(kx, ky - e)) / (2 * e)
            trg = 0
            for Hd in (Hx, Hy):
                me = np.einsum("xyim,xyij,xyj->xym", v.conj(), Hd, v[..., band])
                den = w - w[..., band:band + 1]
                den[..., band] = np.inf
                trg = trg + (abs(me / den) ** 2).sum(-1)
            ratio = trg.max() * 2 * gap ** 2 / (d * d * W * W)
            worst = max(worst, ratio)
    print(f"Lemma 2: largest observed  max tr g * 2 D^2 / (d^2 W^2) = {worst:.4f}  (must be <= 1)")
    print("GRAD CHECK", "PASSED" if worst <= 1 else "FAILED")


def pencil_stats(A, B1, B2, band, xs):
    """Affine pencil L = A + x B1 + y B2 on the grid xs x xs. Returns
    share  = int e_wrong / int (e_z + e_zb)  (0 for a holomorphic or antiholomorphic eigenline),
    energy = int tr g over the grid (a full degree one bubble has 2 pi),
    delta  = (min gap on the grid) * (max tr g)^(1/2) / max ||B_i||, invariant under scaling of L and
             of the coordinates; it is D/(W lambda) of Theorem D up to a constant,
    gmax   = max tr g on the grid (used to keep the structure resolved by the grid)."""
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    Lk = A + X[..., None, None] * B1 + Y[..., None, None] * B2
    w, v = np.linalg.eigh(Lk)
    den = w - w[..., band:band + 1]
    gap = np.abs(np.delete(den, band, axis=-1)).min()
    den[..., band] = np.inf
    B = 0.5 * (B1 + 1j * B2)
    es = []
    for Bm in (B, B.conj().T):
        me = np.einsum("xyim,ij,xyj->xym", v.conj(), Bm, v[..., band])
        es.append((abs(me / den) ** 2).sum(-1))
    dA = (xs[1] - xs[0]) ** 2
    tot = es[0] + es[1]
    share = min(es[0].sum(), es[1].sum()) / tot.sum()
    energy = 2 * tot.sum() * dA
    gmax = 2 * tot.max()
    delta = gap * np.sqrt(gmax) / max(np.linalg.norm(B1, 2), np.linalg.norm(B2, 2))
    return share, energy, delta, gmax


def run_pencil():
    """Theorem D: the lowest (or highest) eigenline of an affine Hermitian pencil with a gap is never
    holomorphic unless constant. Test: minimise the wrong chirality share under the constraints
    energy in the box >= 5 (most of a bubble), delta >= delta0, max tr g <= 9 (resolved by the grid).
    For a middle band share = 0 is reached (pencil of three_band.py at m = 0). Starts: random pencils
    and a perturbation of that explicit pencil, the same for both bands."""
    import scipy.optimize as so
    N = 3
    xs = np.linspace(-3, 3, 31)
    A = np.zeros((3, 3), complex)
    A[1, 2] = A[2, 1] = 1.0
    B1 = np.zeros((3, 3), complex); B1[0, 2] = B1[2, 0] = -1
    B2 = np.zeros((3, 3), complex); B2[0, 2] = 1j; B2[2, 0] = -1j
    for band in range(3):
        sh, en, de, gm = pencil_stats(A, B1, B2, band, xs)
        print(f"explicit pencil [[0,0,-conj q],[0,0,1],[-q,1,0]] band {band}: share = {sh:.3e}, energy = {en:.3f}, delta = {de:.3f}")

    def pack(mats):
        out = []
        for Mx in mats:
            Z = np.triu(Mx, 1) + 0.5 * np.diag(np.diag(Mx))
            out += [Z.real.ravel(), Z.imag.ravel()]
        return np.concatenate(out)

    def unpack(p):
        mats = []
        for j in range(3):
            q = p[j * 2 * N * N:(j + 1) * 2 * N * N]
            Z = (q[:N * N] + 1j * q[N * N:]).reshape(N, N)
            mats.append(Z + Z.conj().T)
        return mats

    rng = np.random.default_rng(11)
    p_exp = pack([A, B1, B2])
    for band, label in ((0, "lowest"), (1, "middle")):
        for delta0 in (0.5, 0.2):
            def obj(p):
                sh, en, de, gm = pencil_stats(*unpack(p), band, xs)
                return sh + 10 * max(0.0, delta0 - de) ** 2 + 0.4 * max(0.0, 5.0 - en) ** 2 + 0.1 * max(0.0, gm - 9.0) ** 2
            best = (np.inf, None)
            for p0 in (p_exp + 0.3 * rng.normal(size=p_exp.size), rng.normal(size=p_exp.size)):
                res = so.minimize(obj, p0, method="Nelder-Mead",
                                  options=dict(maxiter=5000, maxfev=5000, xatol=1e-7, fatol=1e-12))
                if res.fun < best[0]:
                    best = (res.fun, res.x)
            sh, en, de, gm = pencil_stats(*unpack(best[1]), band, xs)
            print(f"{label:<6} band, delta >= {delta0}: min share found = {sh:.3e} (energy {en:.2f}, delta {de:.3f}, max tr g {gm:.2f}, objective {best[0]:.3e})", flush=True)
    print("PENCIL CHECK: Theorem D predicts that the lowest band share stays away from 0 under these constraints.")


def run_ladder():
    """Section 6.3: lowest band of L = [[-1/(2D), conj(z)/D, 0],[z/D, 1/(2D), conj(z)],[0, z, D]], D = Delta.
    A bubble of size one whose gap is of order 1/Delta: nearly ideal, with delta -> 0 slowly."""
    xs = np.linspace(-4, 4, 81)
    print("Delta   share        energy   delta = gap*Lam/|B|   gap     max tr g")
    for Dl in (2.0, 4.0, 8.0, 16.0, 32.0, 64.0):
        A = np.diag([-1 / (2 * Dl), 1 / (2 * Dl), Dl]).astype(complex)
        B = np.zeros((3, 3), complex)       # coefficient of conj(z)
        B[0, 1] = 1 / Dl
        B[1, 2] = 1.0
        B1 = B + B.conj().T                 # L = A + z B^dagger + conj(z) B = A + x B1 + y B2
        B2 = 1j * (B.conj().T - B)
        sh, en, de, gm = pencil_stats(A, B1, B2, 0, xs)
        gap = de * max(np.linalg.norm(B1, 2), np.linalg.norm(B2, 2)) / np.sqrt(gm)
        print(f"{Dl:<7.0f} {sh:.3e}   {en:.3f}    {de:.4f}                {gap:.4f}  {gm:.3f}")


def run_proj():
    rng = np.random.default_rng(5)
    for N in (3, 4, 6):
        psi = np.zeros(N); psi[0] = 1
        Z = rng.normal(size=(400000, 2, N)) + 1j * rng.normal(size=(400000, 2, N))
        # orthonormalise the two rows: random 2-plane
        a = Z[:, 0] / np.linalg.norm(Z[:, 0], axis=1, keepdims=True)
        b = Z[:, 1] - a * np.einsum("ni,ni->n", a.conj(), Z[:, 1])[:, None]
        b = b / np.linalg.norm(b, axis=1, keepdims=True)
        x = abs(a[:, 0]) ** 2 + abs(b[:, 0]) ** 2
        print(f"N={N}: mean 1/|proj psi|^2 = {np.mean(1 / x):.3f} (theory N-1 = {N-1}), mean |proj|^2 = {x.mean():.4f} (theory {2/N:.4f})")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "spectral"
    if mode == "spectral":
        run_spectral(int(sys.argv[2]) if len(sys.argv) > 2 else 256)
    elif mode == "grad":
        run_grad()
    elif mode == "pencil":
        run_pencil()
    elif mode == "proj":
        run_proj()
    elif mode == "ladder":
        run_ladder()
