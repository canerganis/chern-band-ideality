"""Simulate a Lean-friendly B1 certificate: L3(-tau) enclosed only by the finite geometric
identity s^6/(1-tau s^2) = sum_{n<N} tau^n s^(2n+6) + tau^N s^(2N+6)/(1-tau s^2), i.e.
S_N <= L3(-tau) <= S_N + tau^N/((2N+7)(1-tau)). No logs, no pi. Corner bounds as in the cert."""
from fractions import Fraction as Fr
from math import floor, ceil
import sys
EI = [(0, 0, Fr(-497, 7200)), (0, 1, Fr(5, 96)), (1, 0, Fr(761, 7200)), (1, 1, Fr(-101, 240)), (2, 0, Fr(93, 800)), (2, 1, Fr(-11, 20)), (2, 2, Fr(-1, 4)), (3, 0, Fr(-73, 800)), (3, 1, Fr(37, 80)), (3, 2, Fr(-1, 2)), (4, 0, Fr(-17, 1800)), (4, 1, Fr(223, 480)), (4, 2, Fr(1, 4)), (5, 0, Fr(1, 75)), (5, 1, Fr(-17, 120)), (5, 2, Fr(1)), (6, 0, Fr(-1, 100)), (6, 1, Fr(1, 30)), (6, 2, Fr(1, 4)), (7, 1, Fr(1, 10)), (7, 2, Fr(-1, 2)), (8, 2, Fr(-1, 4))]
EIm = [(i, j, c if i % 2 == 0 else -c) for (i, j, c) in EI]   # E_I(-tau, M)
B = 64
def rd(x): return Fr(floor(x * (1 << B)), 1 << B)
def ru(x): return Fr(ceil(x * (1 << B)), 1 << B)
def hi(p, x, y):
    (x0, x1), (y0, y1) = x, y
    s = Fr(0)
    for i, j, c in p:
        s += c * x1**i * y1**j if c > 0 else c * x0**i * y0**j
    return s
def enc(tau, N):
    S, pw = Fr(0), Fr(1)
    for n in range(N):
        S += pw / (2 * n + 7); pw *= tau
    return rd(S), ru(S + pw / ((2 * N + 7) * (1 - tau)))
def run(N, gmax=Fr(99, 100)):
    cache = {}
    def M(g):
        if g not in cache: cache[g] = enc(g * g, N)
        return cache[g]
    stack, cells, worst = [(Fr(0), gmax, 0)], 0, None
    while stack:
        a, b, d = stack.pop()
        v = -hi(EIm, (a * a, b * b), (M(a)[0], M(b)[1]))
        if v > 0:
            cells += 1; worst = v if worst is None else min(worst, v)
        else:
            if d > 40: return None
            m = (a + b) / 2
            stack += [(m, b, d + 1), (a, m, d + 1)]
    return cells, float(worst), len(cache)
for N in [int(x) for x in sys.argv[1:]]:
    print(N, run(N), flush=True)
