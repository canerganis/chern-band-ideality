"""Honeycomb free optimisation, upward in r from the Haldane-type start."""
import json, sys
import torch
import twoband as tb
import honey_opt as ho

L = 120
B, B2 = ho.basis(L), ho.basis(2 * L)
theta = ho.start(1.2)
rows = []
for r0 in (0.08, 0.12, 0.18, 0.26, 0.36, 0.48, 0.62, 0.78, 0.95):
    theta = tb.solve(theta, r0, B)
    E, deg, _, r = ho.measure(torch.tensor(theta), B2)
    T = E.item() - abs(deg.item())
    row = dict(r0=r0, r=r.item(), T=T, T_over_r=T / r.item(), deg=deg.item())
    rows.append(row); print(json.dumps(row), flush=True)
    if abs(abs(deg.item()) - 1) > 1e-2: break
json.dump(rows, open("out_honey_up.json", "w"), indent=1)
