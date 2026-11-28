"""Numerical checks for disp_theory.md (displaced orbitals, explicit tilted family).

Family (Theorem D):  h0 = (rho Re q, rho Im q, p - rho^2/2),  h = R_y(theta) h0,
                     delta = (0, lam * rho / (pi sin theta)),   lam = 1 is the optimum,
with p = p_A, q = q_b of exact_J_A.py. Position-aware Bloch vector n~ = R_z(k.delta) h/|h|.

Three independent evaluations of T:
  fd     offset_check.fd_T (finite differences of n~ built from the 27 hopping coefficients)
  vec    analytic derivatives, T = (1/8pi) int |v_x + s n x v_y|^2, v_mu = d_mu n + delta_mu z x n
  stereo the identity (I1) of disp_theory.md in the stereographic coordinate w0 of the untilted model

Usage: python disp_family.py            (about 1 minute, writes out_disp_family.txt)
"""
import math
import sys

import numpy as np

A_STAR = 0.654693270624064
B_STAR = 0.311312049377753


def J_exact(A, b):
    """Closed form of exact_J_A.py (A >= 1/2; at A = 1/2 the values of exact_J.py)."""
    if abs(2 * A - 1) < 1e-6:
        return math.pi * (23 / 40 - 22 / 15 * b + 32 / 15 * b * b)
    h = math.sqrt(2 * A - 1)
    L = math.atan(h) / h
    d = (2 * A - 1) ** 2
    j0 = ((20 * A**4 - 24 * A**3 + 9 * A**2 - 2 * A + 2) / (12 * A) - 2 * A * (A - 1) ** 2 * L) / d
    j1 = (2 * (4 * A**3 - 7 * A**2 + 3 * A - 1) / (3 * A) - 4 * A * (A - 1) * L) / d
    j2 = (2 * (3 * A**2 - 2 * A + 1) / (3 * A) + 4 * A * (A - 1) * L) / d
    return math.pi * (j0 + j1 * b + j2 * b * b)


def pq(x, y, A, b):
    cx, cy, sx, sy = np.cos(x), np.cos(y), np.sin(x), np.sin(y)
    p = (A + 1) - A * (cx + cy) - (1 - A) * cx * cy
    px = A * sx + (1 - A) * sx * cy
    py = A * sy + (1 - A) * cx * sy
    q1, q2 = sx * (1 - b + b * cy), sy * (1 - b + b * cx)
    q1x, q1y = cx * (1 - b + b * cy), -b * sx * sy
    q2x, q2y = -b * sx * sy, cy * (1 - b + b * cx)
    return p, px, py, q1, q2, q1x, q1y, q2x, q2y


def coeffs(rho, theta, A, b):
    """27 hopping coefficients of h = R_y(theta) h0 in the basis of twoband.basis(1, .):
    [1, cos y, sin y, cos(x-y), sin(x-y), cos x, sin x, cos(x+y), sin(x+y)]."""
    h0 = np.zeros((3, 9))
    h0[0, 6] = rho * (1 - b); h0[0, 8] = rho * b / 2; h0[0, 4] = rho * b / 2          # sin x (1-b+b cos y)
    h0[1, 2] = rho * (1 - b); h0[1, 8] = rho * b / 2; h0[1, 4] = -rho * b / 2         # sin y (1-b+b cos x)
    h0[2, 0] = A + 1 - rho**2 / 2; h0[2, 1] = -A; h0[2, 5] = -A
    h0[2, 3] = -(1 - A) / 2; h0[2, 7] = -(1 - A) / 2
    c, s = math.cos(theta), math.sin(theta)
    R = np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    return (R @ h0).ravel()


def evaluate(rho, theta, delta, A=A_STAR, b=B_STAR, L=None, rows=256):
    """Midpoint rule on an L x L grid, in strips. Returns a dict of exact-formula integrals."""
    if L is None:
        L = int(max(768, 2 * math.ceil(20 / rho)))
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    dA = (2 * math.pi / L) ** 2
    mu = rho**2 / 2
    ct, st = math.cos(theta), math.sin(theta)
    dc = complex(delta[0], delta[1])
    acc = dict(Ep=0.0, Em=0.0, Tst=0.0, C=0.0, perp0=0.0, perp=0.0, jx=0.0, jy=0.0, T0=0.0, sup=0.0)
    for i0 in range(0, L, rows):
        x, y = np.meshgrid(k[i0:i0 + rows], k, indexing="ij")
        p, px, py, q1, q2, q1x, q1y, q2x, q2y = pq(x, y, A, b)
        h0 = np.array([rho * q1, rho * q2, p - mu])
        h0x = np.array([rho * q1x, rho * q2x, px])
        h0y = np.array([rho * q1y, rho * q2y, py])
        rot = lambda u: np.array([ct * u[0] + st * u[2], u[1], -st * u[0] + ct * u[2]])
        h, hx, hy = rot(h0), rot(h0x), rot(h0y)
        e = np.sqrt((h**2).sum(0))
        n = h / e
        nx = (hx - n * (n * hx).sum(0)) / e
        ny = (hy - n * (n * hy).sum(0)) / e
        zxn = np.array([-n[1], n[0], np.zeros_like(e)])
        vx, vy = nx + delta[0] * zxn, ny + delta[1] * zxn
        nvy, nvx0 = np.cross(n, vy, axis=0), np.cross(n, ny, axis=0)
        dp = ((vx + nvy) ** 2).sum(0)
        dm = ((vx - nvy) ** 2).sum(0)
        acc["Ep"] += dp.sum() * dA / (8 * math.pi)
        acc["Em"] += dm.sum() * dA / (8 * math.pi)
        acc["T0"] += min(((nx + nvx0) ** 2).sum(), ((nx - nvx0) ** 2).sum()) * dA / (8 * math.pi)
        acc["C"] += (n * np.cross(nx, ny, axis=0)).sum() * dA / (4 * math.pi)
        acc["perp"] += (n[0] ** 2 + n[1] ** 2).sum() * dA
        acc["perp0"] += ((h0[0] ** 2 + h0[1] ** 2) / e**2).sum() * dA
        acc["jx"] += (n[0] * nx[1] - n[1] * nx[0]).sum() * dA
        acc["jy"] += (n[0] * ny[1] - n[1] * ny[0]).sum() * dA
        # stereographic identity (I1), untilted w0 = rho q / D
        q = q1 + 1j * q2
        dzq = ((q1x + 1j * q2x) - 1j * (q1y + 1j * q2y)) / 2
        dze = (h0[0] * (h0x[0] - 1j * h0y[0]) + h0[1] * (h0x[1] - 1j * h0y[1]) + h0[2] * (px - 1j * py)) / (2 * e)
        D = e + h0[2]
        w0 = rho * q / D
        dzw0 = rho * (D * dzq - q * (dze + (px - 1j * py) / 2)) / D**2
        num = dzw0 + (1j * np.conj(dc) / 2) * (st / 2 * (1 - w0**2) + ct * w0)
        est = (2 / math.pi) * np.abs(num) ** 2 / (1 + np.abs(w0) ** 2) ** 2
        acc["Tst"] += est.sum() * dA
        acc["sup"] = max(acc["sup"], est.max())
    # T0 strip-wise min is only valid if the sign is the same in all strips; recompute globally
    acc["T"] = min(acc["Ep"], acc["Em"])
    # gap ratio: min|h| and max|h| on a grid containing k = 0 and the zone corners
    kk = np.arange(1024) * 2 * math.pi / 1024
    x, y = np.meshgrid(kk, kk, indexing="ij")
    p, _, _, q1, q2, *_ = pq(x, y, A, b)
    e = np.sqrt(rho**2 * (q1**2 + q2**2) + (p - mu) ** 2)
    acc.update(emin=e.min(), emax=e.max(), r=e.min() / e.max(), L=L)
    return acc


def reduced(A, b, L=1536):
    """Numerical J = int |d_z(q/p)|^2 and the mean lemma int d_z(q/p) = -2 pi (midpoint grid)."""
    k = (np.arange(L) + 0.5) * 2 * math.pi / L - math.pi
    x, y = np.meshgrid(k, k, indexing="ij")
    p, px, py, q1, q2, q1x, q1y, q2x, q2y = pq(x, y, A, b)
    q = q1 + 1j * q2
    a = (((q1x + 1j * q2x) - 1j * (q1y + 1j * q2y)) / 2 * p - q * (px - 1j * py) / 2) / p**2
    dA = (2 * math.pi / L) ** 2
    K = ((p - np.abs(q) ** 2) / p**2).max()
    return (np.abs(a) ** 2).sum() * dA, a.sum() * dA, K


def main():
    out = open("out_disp_family.txt", "w")

    def say(*a):
        s = " ".join(str(z) for z in a)
        print(s, flush=True)
        out.write(s + "\n")

    A, b = A_STAR, B_STAR
    P = 4 * A
    J = J_exact(A, b)
    say(f"pair: A = {A}, b = {b}, P = {P:.6f}, J - 1 = {J - 1:.10f}, (P/pi)(J-1) = {P / math.pi * (J - 1):.10f}")
    for L in (768, 1536):
        Jn, mean, K = reduced(A, b, L)
        say(f"  grid {L}: J - 1 = {Jn - 1:.10f}, int d_z(q/p) = {mean.real:.8f} {mean.imag:+.1e} (lemma: {-2 * math.pi:.8f}),"
            f" sup (p-|q|^2)/p^2 = {K:.4f}")

    say("\n[1] three evaluations of T (fd is offset_check.fd_T on the 27 coefficients)")
    from offset_check import fd_T
    for rho, th, lam in ((0.3, 90, 1.0), (0.3, 60, 1.0), (0.3, 35, 0.6), (0.15, 90, 1.0)):
        t = math.radians(th)
        d = (0.0, lam * rho / (math.pi * math.sin(t)))
        m = evaluate(rho, t, d)
        Tfd, C, r, _ = fd_T(np.concatenate([coeffs(rho, t, A, b), d]), 1024)
        say(f"  rho={rho} theta={th} lam={lam}: fd {Tfd:.10e} (C={C:+.6f}, r={r:.6f})  vec {m['T']:.10e}"
            f"  stereo {m['Tst']:.10e}  r={m['r']:.6f}")
    say("  generic delta direction, rho=0.3 theta=70:")
    t, d = math.radians(70), (0.07, -0.04)
    m = evaluate(0.3, t, d)
    Tfd = fd_T(np.concatenate([coeffs(0.3, t, A, b), d]), 1024)[0]
    say(f"    fd {Tfd:.10e}  vec {m['T']:.10e}  stereo {m['Tst']:.10e}")

    say("\n[2] limit T/r -> (P/pi)(J-1) at theta = 90, 60, 30 degrees, delta = (0, rho/(pi sin theta))")
    lead = (J - 1) / (2 * math.pi)
    say(f"  (J-1)/2pi = {lead:.6e}")
    rhos = (0.4, 0.2, 0.1, 0.05, 0.025, 0.0125)
    T90 = {}
    for th in (90, 60, 30):
        t = math.radians(th)
        for rho in rhos:
            d = (0.0, rho / (math.pi * math.sin(t)))
            m = evaluate(rho, t, d)
            if th == 90:
                T90[rho] = m
            dopt = -m["jy"] / m["perp"]
            pen = ""
            if th != 90:
                pred = (d[1] ** 2 * math.cos(t) ** 2 / (8 * math.pi)) * m["perp0"]
                pen = f" T-T90={m['T'] - T90[rho]['T']:.6e} identity(I2)={pred:.6e}"
            say(f"  theta={th} rho={rho:<7} L={m['L']:<5} r={m['r']:.3e} min|h|/(rho^2/2)={m['emin'] / (rho**2 / 2):.6f}"
                f" max|h|-P={m['emax'] - P:+.2e} T/rho^2={m['T'] / rho**2:.6e} (T/rho^2-lead)/rho^2={(m['T'] / rho**2 - lead) / rho**2:+.4e}"
                f" T/r={m['T'] / m['r']:.6e} |T-Tstereo|/T={abs(m['T'] - m['Tst']) / m['T']:.1e}"
                f" sup(e)/rho^2={m['sup'] / rho**2:.3e} delta_opt/(rho/(pi sin))={dopt * math.pi * math.sin(t) / rho:.6f}" + pen)

    say("\n[3] delta = lam * delta*, limit (P/pi)(J - 1 + (lam-1)^2); and an orthogonal component delta_x = eta rho/pi: + eta^2")
    for lam, eta in ((0.0, 0.0), (-1.0, 0.0), (0.5, 0.0), (1.0, 1.0)):
        target = P / math.pi * (J - 1 + (lam - 1) ** 2 + eta**2)
        row = []
        for rho in (0.2, 0.1, 0.05, 0.025):
            m = evaluate(rho, math.pi / 2, (eta * rho / math.pi, lam * rho / math.pi))
            row.append(f"{m['T'] / m['r']:.5f}")
        say(f"  lam={lam:+.1f} eta={eta:.1f}: T/r = {', '.join(row)}  -> predicted {target:.5f}")

    say("\n[4] T is an exact quadratic in delta (three-point check at rho = 0.1, theta = 90)")
    rho = 0.1
    m0 = evaluate(rho, math.pi / 2, (0.0, 0.0))
    for d in ((0.0, rho / math.pi), (0.013, 0.021), (-0.02, 0.04)):
        m = evaluate(rho, math.pi / 2, d)
        quad = m0["T"] + (d[0] * m0["jx"] + d[1] * m0["jy"]) / (4 * math.pi) * (1 if m0["Ep"] < m0["Em"] else 1) \
            + (d[0] ** 2 + d[1] ** 2) * m0["perp"] / (8 * math.pi)
        say(f"  delta={d}: T = {m['T']:.12e}, T(0) + delta.j/4pi + |delta|^2 perp/8pi = {quad:.12e}")

    say("\n[5] other admissible pairs: limit (P/pi)(J(A,b)-1), theta = 90")
    for (A2, b2) in ((0.5, 11 / 32), (53 / 81, 5 / 16), (0.8, 0.2)):
        J2 = J_exact(A2, b2)
        P2 = max(2.0, 4 * A2)
        row = []
        for rho in (0.2, 0.1, 0.05, 0.025):
            m = evaluate(rho, math.pi / 2, (0.0, rho / math.pi), A=A2, b=b2)
            row.append(f"{m['T'] / m['r']:.6f}")
        say(f"  A={A2:.6f} b={b2:.6f}: T/r = {', '.join(row)}  -> predicted {P2 / math.pi * (J2 - 1):.6f}")
    out.close()


if __name__ == "__main__":
    main()
