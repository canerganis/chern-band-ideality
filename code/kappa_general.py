"""Reduced variational problem for the trade-off constant, without symmetry.

kappa = (1/pi) * min over (p, q) of  max(p) * integral |d_z (q/p)|^2 d^2k
p: real trig polynomial, harmonics |rx|,|ry|<=d, p(0)=0, grad p(0)=0, Hess p(0)=I, p>0 elsewhere
q: complex trig polynomial, same harmonics, q(0)=0, q = kx + i ky + O(k^2) at 0.
Start from the C4-symmetric optimum (d=1: A=1/2, b=11/32, kappa=31/48) plus noise.
"""
import math
import sys

import numpy as np
import torch
from scipy.optimize import minimize

torch.set_default_dtype(torch.float64)
d = int(sys.argv[1]) if len(sys.argv) > 1 else 1
L = int(sys.argv[2]) if len(sys.argv) > 2 else 192
HS = [(x, y) for x in range(-d, d + 1) for y in range(-d, d + 1)]
k = (torch.arange(L) + 0.5) * 2 * math.pi / L
kx, ky = torch.meshgrid(k, k, indexing="ij")
E = torch.stack([torch.exp(1j * (kx * x + ky * y)) for x, y in HS])      # [M, L, L]
RX = torch.tensor([float(x) for x, _ in HS]); RY = torch.tensor([float(y) for _, y in HS])
M = len(HS)


def unpack(v):
    v = torch.as_tensor(v)
    pc = torch.complex(v[:M], v[M:2 * M])
    pc = 0.5 * (pc + pc.flip(0).conj())          # reality of p: c_{-R} = conj(c_R)
    qc = torch.complex(v[2 * M:3 * M], v[3 * M:4 * M])
    return pc, qc


def fields(v):
    pc, qc = unpack(v)
    f = lambda c: torch.einsum("m,mxy->xy", c, E)
    fx = lambda c: torch.einsum("m,mxy->xy", c * 1j * RX, E)
    fy = lambda c: torch.einsum("m,mxy->xy", c * 1j * RY, E)
    return f(pc).real, fx(pc).real, fy(pc).real, f(qc), fx(qc), fy(qc)


def objective(v):
    p, px, py, q, qx, qy = fields(v)
    dz = lambda a, b: 0.5 * (a - 1j * b)
    dd = (dz(qx, qy) * p - q * dz(px, py)) / p**2
    J = (dd.abs() ** 2).mean() * (2 * math.pi) ** 2
    Pm = p.max() * ((p / p.max()).clamp_min(1e-12) ** 80).mean() ** (1 / 80)
    return Pm * J / math.pi, J, p.max(), p.min()


def constraints(v):
    pc, qc = unpack(v)
    s = lambda c, w: (c * w).sum()
    one = torch.ones(M)
    out = [s(pc, one).real, s(pc, RX).imag, s(pc, RY).imag,          # p(0)=0, grad p(0)=0 (imag part of i*sum)
           -s(pc, RX * RX).real - 1, -s(pc, RY * RY).real - 1, -s(pc, RX * RY).real,   # Hessian = identity
           s(qc, one).real, s(qc, one).imag,                          # q(0)=0
           (1j * s(qc, RX) - 1).real, (1j * s(qc, RX) - 1).imag,      # dq/dkx = 1
           (1j * s(qc, RY) - 1j).real, (1j * s(qc, RY) - 1j).imag]    # dq/dky = i
    return torch.stack(out)


def sym_start():
    A, b = 0.5, 11 / 32
    pc = np.zeros(M, complex); qc = np.zeros(M, complex)
    ix = lambda x, y: HS.index((x, y))
    pc[ix(0, 0)] = A + 1
    for s in (1, -1):
        pc[ix(s, 0)] -= A / 2; pc[ix(0, s)] -= A / 2
        for t in (1, -1):
            pc[ix(s, t)] -= (1 - A) / 4
        qc[ix(s, 0)] += (1 - b) * s / 2j; qc[ix(0, s)] += (1 - b) * 1j * s / 2j
        for t in (1, -1):
            qc[ix(s, t)] += b * s / 4j          # sin kx cos ky
            qc[ix(t, s)] += b * 1j * s / 4j     # i sin ky cos kx
    return np.concatenate([pc.real, pc.imag, qc.real, qc.imag])


def wrap(fn, idx=None):
    def val(x):
        with torch.no_grad():
            o = fn(torch.tensor(x))
        return (o[0] if idx is None and isinstance(o, tuple) else o).numpy() if idx is None and not isinstance(o, tuple) else float(o[0])
    return val


# exact epigraph formulation: extra variable t with p(k) <= t on a coarse grid; minimize t * J / pi
G = 24
kc = torch.arange(G) * 2 * math.pi / G
gx, gy = torch.meshgrid(kc, kc, indexing="ij")
EC = torch.stack([torch.exp(1j * (gx * x + gy * y)) for x, y in HS]).reshape(M, -1)


def Jonly(v):
    p, px, py, q, qx, qy = fields(v)
    dz = lambda a, b: 0.5 * (a - 1j * b)
    dd = (dz(qx, qy) * p - q * dz(px, py)) / p**2
    return (dd.abs() ** 2).mean() * (2 * math.pi) ** 2


def obj(z):
    return z[-1] * Jonly(z[:-1]) / math.pi


def ineq(z):
    pc, _ = unpack(z[:-1])
    return z[-1] - torch.einsum("m,mg->g", pc, EC).real


f = lambda x: float(obj(torch.tensor(x)))
def fj(x):
    t = torch.tensor(x, requires_grad=True); obj(t).backward(); return t.grad.numpy()
c = lambda x: constraints(torch.tensor(x[:-1])).detach().numpy()
cj = lambda x: np.hstack([torch.autograd.functional.jacobian(constraints, torch.tensor(x[:-1])).numpy(), np.zeros((12, 1))])
g = lambda x: ineq(torch.tensor(x)).detach().numpy()
gj = lambda x: torch.autograd.functional.jacobian(ineq, torch.tensor(x)).numpy()

x0 = np.append(sym_start(), 2.0)
print("start: kappa=%.8f" % f(x0))
rng = np.random.default_rng(0)
best = None
for trial in range(int(sys.argv[3]) if len(sys.argv) > 3 else 8):
    x = x0.copy()
    x[:-1] += (0 if trial == 0 else 0.01 * trial) * rng.standard_normal(x0.shape[0] - 1)
    x[-1] = 2.5
    res = minimize(f, x, jac=fj, method="SLSQP",
                   constraints=[dict(type="eq", fun=c, jac=cj), dict(type="ineq", fun=g, jac=gj)],
                   options=dict(maxiter=1500, ftol=1e-15))
    with torch.no_grad():
        p = fields(torch.tensor(res.x[:-1]))[0]
        J = float(Jonly(torch.tensor(res.x[:-1])))
    P, pm = float(p.max()), float(p.min())
    ok = np.abs(c(res.x)).max() < 1e-8 and pm > 0
    print(f"trial {trial}: kappa(true max)={P * J / math.pi:.8f} J={J:.8f} P={P:.6f} minp={pm:.2e} feasible={ok}")
    if ok and (best is None or P * J / math.pi < best[0]):
        best = (P * J / math.pi, res.x.copy())
print("best feasible kappa = %.8f ; 31/48 = %.8f ; 2/pi = %.8f" % (best[0], 31 / 48, 2 / math.pi))
np.save(f"out_kappa_general_d{d}.npy", best[1])
