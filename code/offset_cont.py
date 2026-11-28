"""Continue the displaced-orbital optimum to smaller r (test of kappa_disp = 0.000973
and of |delta| = 0.728 sqrt(r)). Starts from out_offset_r0.03.npy."""
import json, math
import numpy as np
import offset as off
import twoband as tb
from offset_check import fd_T

off.FREE = True
L = 256
B = tb.basis(1, L)
y = np.load("out_offset_r0.03.npy")
rows = []
for r0 in (0.02, 0.013, 0.0085, 0.0055, 0.0036):
    y = tb.solve(y, r0, B)
    T, C, r, _ = fd_T(y, 3 * L)
    row = dict(r0=r0, r=r, T=T, C=C, T_over_r=T / r, delta=[float(y[27]), float(y[28])],
               delta_over_sqrt_r=float(np.hypot(y[27], y[28]) / math.sqrt(r)))
    rows.append(row)
    print(json.dumps(row), flush=True)
    np.save(f"out_offset_r{r0}.npy", y)
json.dump(rows, open("out_offset_cont.json", "w"), indent=1)
