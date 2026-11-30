"""B1 exactly as planned for Lean: bisection in g on [0, 99/100], cell ok iff hiP(E_I(-tau,M)) < 0
with tau in [a^2, b^2], M in [Mlo(a), Mhi(b)].
M = L3(-g^2): g < 1/2: series I_3 (Horner, N3 terms) + tail in [tau^N/(2N+7), tau^N/((1-tau)(2N+7))].
g >= 1/2: L(-g^2) = log y / (2g), y = (1+g)/(1-g) = 2^n w, w in [1,2), log w = 2u L(-u^2), u = (w-1)/(w+1),
log 2 = (2/3) L(-1/9); L3 = (L - 1 - tau/3 - tau^2/5)/tau^3."""
from fractions import Fraction as Fr
import sys, time
EI = [(0, 0, Fr(-497, 7200)), (0, 1, Fr(5, 96)), (1, 0, Fr(761, 7200)), (1, 1, Fr(-101, 240)), (2, 0, Fr(93, 800)), (2, 1, Fr(-11, 20)), (2, 2, Fr(-1, 4)), (3, 0, Fr(-73, 800)), (3, 1, Fr(37, 80)), (3, 2, Fr(-1, 2)), (4, 0, Fr(-17, 1800)), (4, 1, Fr(223, 480)), (4, 2, Fr(1, 4)), (5, 0, Fr(1, 75)), (5, 1, Fr(-17, 120)), (5, 2, Fr(1)), (6, 0, Fr(-1, 100)), (6, 1, Fr(1, 30)), (6, 2, Fr(1, 4)), (7, 1, Fr(1, 10)), (7, 2, Fr(-1, 2)), (8, 2, Fr(-1, 4))]
EIm = [(i, j, c if i % 2 == 0 else -c) for (i, j, c) in EI]
def hiP(p, x0, x1, y0, y1):
    return sum(c * x1**i * y1**j if c >= 0 else c * x0**i * y0**j for i, j, c in p)
def ser(t, m, N):   # sum_{n<N} (-t)^n/(2n+2m+1), Horner
    return Fr(0) if N == 0 else Fr(1, 2*m+1) - t * ser(t, m+1, N-1)
def encNeg(tau, k, N):  # enclosure of I_k(-tau), 0<=tau<1
    S = ser(-tau, k, N); p = tau**N
    return S + p / (2*N+2*k+1), S + p / ((1-tau)*(2*N+2*k+1))
NL, N3 = int(sys.argv[1]), int(sys.argv[2])
def red(f, z):
    if f == 0 or z < 2: return 0, z
    n, w = red(f-1, z/2); return n+1, w
def logenc(y):
    n, w = red(30, y); u = (w-1)/(w+1)
    l2lo, l2hi = encNeg(Fr(1, 9), 0, NL); l2lo, l2hi = Fr(2, 3)*l2lo, Fr(2, 3)*l2hi
    llo, lhi = encNeg(u*u, 0, NL)
    return n*l2lo + 2*u*llo, n*l2hi + 2*u*lhi
def Menc(g):
    tau = g*g
    if g < Fr(1, 2): return encNeg(tau, 3, N3)
    lo, hi = logenc((1+g)/(1-g))
    f = lambda L: (L - 1 - tau/3 - tau*tau/5)/tau**3
    return f(lo/(2*g)), f(hi/(2*g))
def ok(a, b):
    return hiP(EIm, a*a, b*b, Menc(a)[0], Menc(b)[1]) < 0
cnt = [0, 0, None]
def bisect(n, a, b):
    cnt[0] += 1
    if ok(a, b):
        cnt[1] += 1; v = -hiP(EIm, a*a, b*b, Menc(a)[0], Menc(b)[1]); cnt[2] = v if cnt[2] is None else min(cnt[2], v); return True
    if n == 0: return False
    m = (a+b)/2
    return bisect(n-1, a, m) and bisect(n-1, m, b)
t = time.time()
print(bisect(int(sys.argv[3]), Fr(0), Fr(99, 100)), cnt[:2], float(cnt[2]), time.time()-t)
