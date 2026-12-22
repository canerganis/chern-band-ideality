"""Grid refinement of T_E for the two local search models (the families: out_e8b_family_b.txt).
Periodic trapezoid rule, analytic derivatives. Differences between grids are an observation, not an error bound.
usage: python e3_grid.py e3_best_models.json"""
import sys, json
import numpy as np

def T_model(m, N):
    d = 2
    C0, C, S = [(lambda A: (A + np.swapaxes(A, -1, -2)) / 2)(np.array(m[x])) for x in ("C0", "C", "S")]
    Rs = [(a, c) for a in range(-d, d + 1) for c in range(-d, d + 1) if a > 0 or (a == 0 and c > 0)]
    k = np.arange(N) * 2 * np.pi / N; E = 0.0
    for ch in np.array_split(k, max(1, N // 64)):
        X, Y = np.meshgrid(ch, k, indexing="ij")
        H = np.broadcast_to(C0, X.shape + (3, 3)).copy(); Hx = np.zeros_like(H); Hy = np.zeros_like(H)
        for i, (a, c) in enumerate(Rs):
            t = a * X + c * Y; co = np.cos(t)[..., None, None]; si = np.sin(t)[..., None, None]
            H += co * C[i] + si * S[i]; D = co * S[i] - si * C[i]; Hx += a * D; Hy += c * D
        w, V = np.linalg.eigh(H)
        for G in (Hx, Hy):
            v = np.einsum("...im,...ij,...j->...m", V, G, V[..., 0])
            E += ((v[..., 1] / (w[..., 1] - w[..., 0])) ** 2 + (v[..., 2] / (w[..., 2] - w[..., 0])) ** 2).sum()
    return E * (2 * np.pi / N) ** 2 / (8 * np.pi) - 1

if __name__ == "__main__":
    ms = json.load(open(sys.argv[1]))["models"]
    for f in ("r0.04", "r0.01"):
        print(f, " ".join(f"N={N}: {T_model(ms[f], N):.8f}" for N in (256, 512, 1024, 1536)), flush=True)
