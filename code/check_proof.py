"""Numerical checks of the steps used in proof.md.

A. Explicit family h = (rho q, p - rho^2/2): min|h| = rho^2/2 exactly,
   C = 1, sup(excess density)/rho^2 bounded, T/r -> 31/48.
B. Core lemma: if the Hessian of p at the zero is anisotropic, or Dq is not
   conformal, T does not go to 0 however the offset mu is chosen.
"""
import math
import numpy as np


def grid(L, half=math.pi):
    k = (np.arange(L) + 0.5) * 2 * half / L - half
    return np.meshgrid(k, k, indexing="ij"), (2 * half / L) ** 2


def excess(h, dhx, dhy):
    """Pointwise (tr g - Omega) * 4 = |d_x n + n x d_y n|^2 / ... returns (trg, om, |h|)."""
    e = np.sqrt((h**2).sum(0))
    n = h / e
    nx = (dhx - n * (n * dhx).sum(0)) / e
    ny = (dhy - n * (n * dhy).sum(0)) / e
    trg = ((nx**2).sum(0) + (ny**2).sum(0)) / 4
    om = (n * np.cross(nx, ny, axis=0)).sum(0) / 2
    return trg, om, e


def family(x, y, rho, mu, b=11 / 32, ax=1.0, ay=1.0, skew=1.0):
    """p with Hessian diag(ax, ay) at 0; q with d_y part scaled by skew."""
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    p = ax * (1 - cx) + ay * (1 - cy) - 0.5 * (1 - cx) * (1 - cy)
    px = ax * sx - 0.5 * sx * (1 - cy)
    py = ay * sy - 0.5 * (1 - cx) * sy
    q1, q2 = sx * (1 - b + b * cy), skew * sy * (1 - b + b * cx)
    h = np.array([rho * q1, rho * q2, p - mu])
    dhx = np.array([rho * cx * (1 - b + b * cy), -rho * skew * b * sy * sx, px])
    dhy = np.array([-rho * b * sx * sy, rho * skew * cy * (1 - b + b * cx), py])
    return h, dhx, dhy


def measure(rho, mu, L=2000, **kw):
    (x, y), dA = grid(L)
    trg, om, e = excess(*family(x, y, rho, mu, **kw))
    C = om.sum() * dA / (2 * math.pi)
    T = (trg.sum() * dA) / (2 * math.pi) - abs(C)
    dens = (trg - np.sign(C) * om)
    emin = min(e.min(), abs(mu))  # the grid misses k = 0, where |h| = |mu| exactly
    return dict(C=C, T=T, r=emin / e.max(), emin=emin, sup=dens.max())


if __name__ == "__main__":
    print("A. explicit family (note p here is 1-cx + 1-cy - (1-cx)(1-cy)/2 = README p)")
    for rho in (0.4, 0.2, 0.1, 0.05):
        m = measure(rho, rho**2 / 2)
        print(f"rho={rho:5.2f} C={m['C']:+.5f} min|h|/(rho^2/2)={m['emin']/(rho**2/2):.5f} "
              f"T/r={m['T']/m['r']:.5f} sup(dens)/rho^2={m['sup']/rho**2:.4f}", flush=True)
    print("31/48 =", 31 / 48)
    print("B. broken core: best T over mu at fixed rho")
    for name, kw in (("isotropic", {}), ("Hessian 1:1.5", dict(ay=1.5)), ("Dq skew 1.5", dict(skew=1.5))):
        for rho in (0.2, 0.1, 0.05):
            best = min((measure(rho, c * rho**2, L=1400, **kw)["T"], c) for c in np.geomspace(0.05, 5, 25))
            print(f"{name:14s} rho={rho:5.2f} min_mu T={best[0]:.5f} at mu/rho^2={best[1]:.3f}", flush=True)
