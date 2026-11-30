"""B1 with per-point N: smallest N with tail tau^N/((2N+7)(1-tau)) <= eps. Exact sums."""
from fractions import Fraction as Fr
import sys, time
EI = [(0, 0, Fr(-497, 7200)), (0, 1, Fr(5, 96)), (1, 0, Fr(761, 7200)), (1, 1, Fr(-101, 240)), (2, 0, Fr(93, 800)), (2, 1, Fr(-11, 20)), (2, 2, Fr(-1, 4)), (3, 0, Fr(-73, 800)), (3, 1, Fr(37, 80)), (3, 2, Fr(-1, 2)), (4, 0, Fr(-17, 1800)), (4, 1, Fr(223, 480)), (4, 2, Fr(1, 4)), (5, 0, Fr(1, 75)), (5, 1, Fr(-17, 120)), (5, 2, Fr(1)), (6, 0, Fr(-1, 100)), (6, 1, Fr(1, 30)), (6, 2, Fr(1, 4)), (7, 1, Fr(1, 10)), (7, 2, Fr(-1, 2)), (8, 2, Fr(-1, 4))]
EIm = [(i, j, c if i % 2 == 0 else -c) for (i, j, c) in EI]
def hi(p, x, y):
    (x0, x1), (y0, y1) = x, y
    return sum(c * x1**i * y1**j if c > 0 else c * x0**i * y0**j for i, j, c in p)
def Nfor(tau, eps):
    N = 0; pw = Fr(1)
    while pw / ((2 * N + 7) * (1 - tau)) > eps: N += 1; pw *= tau
    return N
def enc(tau, N):
    S, pw = Fr(0), Fr(1)
    for n in range(N):
        S += pw / (2 * n + 7); pw *= tau
    return S + pw / (2 * N + 7), S + pw / ((2 * N + 7) * (1 - tau))
def run(eps, gmax=Fr(99, 100)):
    cache = {}; Ns = []
    def M(g):
        if g not in cache:
            N = Nfor(g*g, eps); Ns.append(N); cache[g] = enc(g * g, N)
        return cache[g]
    stack, cells, worst = [(Fr(0), gmax, 0)], [], None
    while stack:
        a, b, d = stack.pop()
        v = -hi(EIm, (a * a, b * b), (M(a)[0], M(b)[1]))
        if v > 0:
            cells.append((a, b, v))
        else:
            if d > 40: return None
            m = (a + b) / 2
            stack += [(m, b, d + 1), (a, m, d + 1)]
    w = min(cells, key=lambda c: c[2])
    return len(cells), float(w[2]), float(w[0]), sum(Ns), max(Ns)
for e in sys.argv[1:]:
    t = time.time(); print(e, run(Fr(1, 10**int(e))), time.time() - t, flush=True)
