"""Numerical checks for E_proof.md. Light: a few seconds each."""
import numpy as np

# ---------------- (a) identity (7) and the vector-harmonic eigenvalues ----------------
def mmap(X, Y):
    q = 1 + X**2 + Y**2
    return np.stack([2*X/q, 2*Y/q, (X**2 + Y**2 - 1)/q])

def fields(name, yv):
    y1, y2, y3 = yv
    if name == 'grad y3':        # l = 1 gradient field e3 - y3 y
        f = np.stack([0*y1, 0*y1, 1 + 0*y1]); g = f - y3*yv
    elif name == 'y x e1':       # l = 1 rotation field
        g = np.cross(yv, np.array([1., 0, 0])[:, None, None], axis=0)
    elif name == 'grad y1y2':    # l = 2 gradient field
        f = np.stack([y2, y1, 0*y1]); g = f - (yv*f).sum(0)*yv
    elif name == 'y x grad y1y2':
        f = np.stack([y2, y1, 0*y1]); gg = f - (yv*f).sum(0)*yv; g = np.cross(yv, gg, axis=0)
    elif name == 'mixed':        # a generic tangent field
        f = np.stack([y1*y2 + 0.3*y3, y3**2 - 0.2*y1, y1 + y2*y3]); g = f - (yv*f).sum(0)*yv
    return g

# polar grid in z, r = tan(s): R^2 = full plane, Gauss-Legendre in s, uniform in theta
ns, nth = 400, 256
sg, wg = np.polynomial.legendre.leggauss(ns)
s = (sg + 1)*np.pi/4; ws = wg*np.pi/4
rr = np.tan(s); jac = rr/np.cos(s)**2          # dz = r dr dtheta, dr = sec^2 ds
thv = np.arange(nth)*2*np.pi/nth
Rg, Tg = np.meshgrid(rr, thv, indexing='ij')
W = (ws*jac)[:, None]*(2*np.pi/nth)*np.ones_like(Tg)
X, Y = Rg*np.cos(Tg), Rg*np.sin(Tg)
h = 1e-5
def V_of(name, X, Y): return fields(name, mmap(X, Y))
for name in ['grad y3', 'y x e1', 'grad y1y2', 'y x grad y1y2', 'mixed']:
    V = V_of(name, X, Y)
    Vx = (V_of(name, X + h, Y) - V_of(name, X - h, Y))/(2*h)
    Vy = (V_of(name, X, Y + h) - V_of(name, X, Y - h))/(2*h)
    mm = mmap(X, Y)
    my = (mmap(X, Y + h) - mmap(X, Y - h))/(2*h)
    DmV = Vx - np.cross(V, my, axis=0) - np.cross(mm, Vy, axis=0)
    gradm2 = 8/(1 + X**2 + Y**2)**2
    dirV = ((Vx**2 + Vy**2).sum(0)*W).sum()
    L2V = ((V**2).sum(0)*4/(1 + X**2 + Y**2)**2*W).sum()       # int_{S^2} |V|^2 dA
    lhs = ((DmV**2).sum(0)*W).sum()
    rhs = dirV - (gradm2*(V**2).sum(0)*W).sum()
    tang = np.abs((V*mm).sum(0)).max()
    print(f"{name:15s}: int|D_m V|^2 = {lhs:.6f}, int(|grad V|^2 - |grad m|^2|V|^2) = {rhs:.6f}, "
          f"Dirichlet/L2(S^2) = {dirV/L2V:.4f}, max|V.m| = {tang:.1e}")

# ---------------- (b) the 31/48 family, H = -h h^T (range 2) ----------------
def family(rho, L):
    k = np.arange(L)*2*np.pi/L
    kx, ky = np.meshgrid(k, k, indexing='ij')
    b = 11/32
    p = 1.5 - (np.cos(kx) + np.cos(ky))/2 - np.cos(kx)*np.cos(ky)/2
    px = np.sin(kx)/2 + np.sin(kx)*np.cos(ky)/2; py = np.sin(ky)/2 + np.cos(kx)*np.sin(ky)/2
    qr = (1 - b)*np.sin(kx) + b*np.sin(kx)*np.cos(ky); qi = (1 - b)*np.sin(ky) + b*np.sin(ky)*np.cos(kx)
    qrx = (1 - b)*np.cos(kx) + b*np.cos(kx)*np.cos(ky); qry = -b*np.sin(kx)*np.sin(ky)
    qix = -b*np.sin(ky)*np.sin(kx); qiy = (1 - b)*np.cos(ky) + b*np.cos(ky)*np.cos(kx)
    mu = rho**2/2
    hv = np.stack([rho*qr, rho*qi, p - mu]); hx = np.stack([rho*qrx, rho*qix, px]); hy = np.stack([rho*qry, rho*qiy, py])
    nh = np.sqrt((hv**2).sum(0)); n = hv/nh
    nx = (hx - n*(n*hx).sum(0))/nh; ny = (hy - n*(n*hy).sum(0))/nh
    dA = (2*np.pi/L)**2
    T = ((nx**2 + ny**2).sum(0)).sum()*dA/(8*np.pi) - 1
    deg = (n*np.cross(nx, ny, axis=0)).sum(0).sum()*dA/(4*np.pi)
    rE = nh.min()**2/nh.max()**2
    return T, rE, deg, nh.min()/(rho**2/2), hv
for rho, L in [(0.2, 512), (0.1, 1024), (0.05, 2048)]:
    T, rE, deg, ratio, hv = family(rho, L)
    print(f"rho={rho}: T_E={T:.6f}, r_E={rE:.3e}, T_E/sqrt(r_E)={T/np.sqrt(rE):.4f} (31/48={31/48:.4f}), "
          f"deg={deg:.4f}, min|h|/(rho^2/2)={ratio:.4f}")
# eigen-structure of H = -h h^T at random grid points
rng = np.random.default_rng(0)
T, rE, deg, ratio, hv = family(0.2, 64)
for _ in range(3):
    i, j = rng.integers(0, 64, 2); hh = hv[:, i, j]; H = -np.outer(hh, hh)
    ev, V = np.linalg.eigh(H)
    print("eig(-hh^T) =", np.round(ev, 6), " -|h|^2 =", round(-hh @ hh, 6),
          " |bottom vec . h/|h|| =", round(abs(V[:, 0] @ hh)/np.linalg.norm(hh), 8))

# ---------------- (c) an upper bound for C_K (kernel inequality of the quadratic step) ----------------
def monos(k): return [(i, d - i) for d in range(k + 1) for i in range(d + 1)]
ENT = [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]
def basis(k, X, Y):
    out = []
    for (i, j) in monos(k):
        for (a, b2) in ENT:
            M = np.zeros((3, 3)); M[a, b2] = M[b2, a] = X**i*Y**j; out.append(M)
    return np.array(out)
# N_2(P)^2 = int_{B_1} ||P(z) Pi_u||_F^2 dz/pi ; U(P) >= N_2(P)/sqrt(2)
nt, nth2 = 81, 96
tg, wt = np.polynomial.legendre.leggauss(nt); tg = (tg + 1)/2; wt = wt/2     # t in (0,1)
rows = []
for a_t, w_t in zip(tg, wt):
    for th in np.arange(nth2)*2*np.pi/nth2:
        u = np.array([np.cos(th), np.sin(th), 0.]); e3 = np.array([0, 0, 1.])
        Bm = basis(2, a_t*u[0], a_t*u[1])
        w = w_t*a_t*(2*np.pi/nth2)/np.pi
        for col in (u, e3):
            rows.append(np.sqrt(w)*(Bm @ col).T)
A = np.vstack(rows); G = A.T @ A
ev, Vv = np.linalg.eigh(G); tol = 1e-10*ev.max()
ker = Vv[:, ev < tol]; Gp = (Vv[:, ev >= tol]/ev[ev >= tol]) @ Vv[:, ev >= tol].T
print("C_K step: kernel dim =", ker.shape[1])
nb = len(monos(2))*5
lin_mask = np.array([1 if sum(mo) <= 1 else 0 for mo in monos(2) for _ in ENT])   # constant + linear part
best, kerviol = 0.0, 0.0
for th in np.linspace(0, 2*np.pi, 73):
    Bz = basis(2, np.cos(th), np.sin(th))*lin_mask[:, None, None]       # P_0 + P_1(z) on |z| = 1
    L9 = Bz.reshape(nb, 9)
    kerviol = max(kerviol, np.abs(ker.T @ L9).max())
    best = max(best, np.sqrt(np.linalg.eigvalsh(L9.T @ Gp @ L9).max()))
print(f"sup_B1 ||P_0+P_1|| <= {best:.2f} * N_2(P)  =>  C_K <= sqrt(2)*{best:.2f} = {np.sqrt(2)*best:.2f}"
      f" (kernel violation {kerviol:.1e})")
