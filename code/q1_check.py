"""Numerical look at (Q1) of proof_Q.md along explicit families with T -> 0.

For a band P(k): lam = radius of the disc around k = 0 carrying energy int tr g = pi (the families are
symmetric about k = 0, so this is taken as the bubble centre; lam_pi <= lam), then the best line map
L(k) = [a + w b], w = kx + i ky or its conjugate, fitted on D_{3.2 lam} in the Hilbert-Schmidt norm
||P - L||^2 = 2(1 - |<u, l>|^2). Prints R = int_{D_{3.2 lam}} ||P - L||^2 / (lam^2 T). (Q1) says R is bounded
as T -> 0 (the proven constant 2.4e18 is not what is being tested; the boundedness is).

usage: python q1_check.py two|three rho1,rho2,...
"""
import sys
import numpy as np
from scipy.optimize import minimize
import fci_ed as F

model = sys.argv[1]
for rho in [float(x) for x in sys.argv[2].split(",")]:
    if model == "two":
        hf, band = (lambda kx, ky: F.h_two(kx, ky, rho)), 0
    else:
        hf, band = (lambda kx, ky: F.h_three(kx, ky, rho)), 1
    T = F.geometry(hf, band, int(min(2400, max(400, 120 / rho))))["T"]
    # local grid
    R0 = min(8 * rho, 3.0); n = 321
    xs = np.linspace(-R0, R0, n); h = xs[1] - xs[0]
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    N = hf(0.1, 0.2).shape[0]
    U = np.zeros((n, n, N), dtype=complex)
    for i in range(n):
        for j in range(n):
            w, v = np.linalg.eigh(hf(X[i, j], Y[i, j]))
            U[i, j] = v[:, band]
    P = U[..., :, None] * U[..., None, :].conj()
    dx = (P[2:, 1:-1] - P[:-2, 1:-1]) / (2 * h); dy = (P[1:-1, 2:] - P[1:-1, :-2]) / (2 * h)
    trg = 0.5 * (np.abs(dx) ** 2 + np.abs(dy) ** 2).sum(axis=(-1, -2))
    rad = np.hypot(X, Y)[1:-1, 1:-1]
    order = np.argsort(rad.ravel())
    cum = np.cumsum(trg.ravel()[order]) * h * h
    lam = rad.ravel()[order][np.searchsorted(cum, np.pi)]
    mask = np.hypot(X, Y) <= 3.2 * lam
    assert 3.2 * lam < R0, (lam, R0)
    Um = U[mask]; Z = (X + 1j * Y)[mask]

    def cost(p, W):
        a = p[:N] + 1j * p[N:2 * N]; b = p[2 * N:3 * N] + 1j * p[3 * N:]
        v = a[None, :] + W[:, None] * b[None, :]
        ov = np.abs((Um.conj() * v).sum(1)) ** 2 / (np.abs(v) ** 2).sum(1)
        return 2 * (1 - ov).sum() * h * h

    best = None
    for W in (Z, Z.conj()):
        i0 = np.argmin(np.abs(Z)); a0 = Um[i0] * lam
        # b0 from the state at the edge of the disc
        i1 = np.argmax(np.abs(Z)); b0 = (Um[i1] * np.exp(-1j * np.angle((Um[i0].conj() * Um[i1]).sum())) - Um[i0]) * lam / W[i1]
        for trial in range(4):
            rng = np.random.default_rng(trial)
            p0 = np.concatenate([a0.real, a0.imag, b0.real, b0.imag]) + (0 if trial == 0 else 0.3 * lam * rng.normal(size=4 * N))
            r = minimize(cost, p0, args=(W,), method="BFGS", options=dict(gtol=1e-12, maxiter=4000))
            if best is None or r.fun < best:
                best = r.fun
    print(f"{model} rho={rho}: T={T:.5f} lam={lam:.4f} T/lam^2={T/lam**2:.4f} (1/2pi={1/(2*np.pi):.4f}) "
          f"int||P-L||^2={best:.3e} R={best/(lam**2*T):.3f} grid pts in disc={mask.sum()}", flush=True)
