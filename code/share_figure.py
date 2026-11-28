"""Share figure, dark version: headline and formula on the left, the trade-off plot on the right.

Data: two band optimum from the T*(r) table of the project log (twoband.py); middle band family from
three_band.md (T = c rho^2, r = D/W) and the free optimisation point of nband_mid.py.
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE = "#3987e5", "#d95926"          # validated dark-surface pair
INK, INK2, GRID, SURF = "#f0efec", "#c3c2b7", "#343432", "#1a1a19"

r2 = np.array([0.0045, 0.017, 0.054, 0.146, 0.285, 0.504, 0.762, 0.943])
T2 = np.array([0.00290, 0.0106, 0.0321, 0.0803, 0.1448, 0.2343, 0.3296, 0.3937])
r3 = np.array([0.00582, 0.00831, 0.01164, 0.01662])
T3 = np.array([0.4501 * 0.035 ** 2, 0.4499 * 0.05 ** 2, 0.4490 * 0.07 ** 2, 0.4470 * 0.10 ** 2])
r3o, T3o = 0.02205, 1.98e-3

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 16, "mathtext.fontset": "dejavusans"})
fig = plt.figure(figsize=(16, 9), dpi=120)
fig.patch.set_facecolor(SURF)

# ---- left: the claim
fig.text(0.055, 0.86, "AI DISCOVERY RUN  ·  3 DAYS  ·  97 PAGES OF PROOF", fontsize=15, color=INK2, fontweight="bold")
fig.text(0.055, 0.70, "Ideal or\nwidely gapped.\nNot both.", fontsize=50, color=INK, fontweight="bold", linespacing=1.08, va="center")
fig.text(0.055, 0.435, r"$T \;\geq\; \dfrac{2}{\pi d^{2}} \times \dfrac{\mathrm{gap}}{\mathrm{bandwidth}}$", fontsize=30, color=INK, va="center")
fig.text(0.055, 0.255, "31/48", fontsize=92, color=BLUE, fontweight="bold", va="center")
fig.text(0.055, 0.125, "the exact constant for nearest\nand diagonal hopping", fontsize=18, color=INK2, va="center", linespacing=1.3)
fig.text(0.055, 0.04, "T = distance from an ideal (Landau level like) band", fontsize=12.5, color=INK2)

# ---- right: the plot
ax = fig.add_axes([0.50, 0.14, 0.46, 0.74])
ax.set_facecolor(SURF)
rr = np.logspace(np.log10(0.003), 0, 200)
ax.plot(rr, (31 / 48) * rr, color=BLUE, lw=3, zorder=3)
ax.plot(r2, T2, "o", color=BLUE, ms=11, mec=SURF, mew=2, zorder=4)
rm = np.logspace(np.log10(0.003), np.log10(0.06), 100)
ax.plot(rm, 16.3 * rm ** 2, color=ORANGE, lw=3, zorder=3)
ax.plot(r3, T3, "s", color=ORANGE, ms=11, mec=SURF, mew=2, zorder=4)
ax.plot([r3o], [T3o], "D", color=ORANGE, ms=12, mec=SURF, mew=2, zorder=4)
rf = np.logspace(np.log10(0.003), np.log10(0.08), 100)
ax.plot(rf, (2 / np.pi) * rf ** 2, color=INK2, lw=1.5, ls=(0, (5, 4)), zorder=2)
ax.fill_between(rf, 1e-6, (2 / np.pi) * rf ** 2, color=INK2, alpha=0.10, lw=0, zorder=1)

ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(0.003, 1.0); ax.set_ylim(4e-6, 1.0)
ax.grid(True, which="major", color=GRID, lw=1); ax.set_axisbelow(True)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
for s in ("left", "bottom"):
    ax.spines[s].set_color(GRID)
ax.tick_params(colors=INK2, length=0, labelsize=14)
ax.set_xlabel("band gap / bandwidth", color=INK2, labelpad=10, fontsize=16)
ax.set_ylabel("distance from ideal, T", color=INK2, labelpad=8, fontsize=16)

ax.text(0.19, 0.30, "lowest band\nlinear law", color=INK, fontsize=17, va="bottom", ha="right", fontweight="bold")
ax.text(0.036, 5.5e-3, "middle band escapes:\nsquare law", color=INK, fontsize=17, va="center", ha="left", fontweight="bold")
ax.text(0.072, 1.15e-5, "forbidden for every band", color=INK2, fontsize=14, ha="right", va="bottom")
ax.plot([], [], "o-", color=BLUE, lw=3, ms=9, label="lowest band, two orbitals")
ax.plot([], [], "s-", color=ORANGE, lw=3, ms=9, label="middle band, three orbitals")
ax.legend(loc="upper left", frameon=False, fontsize=13.5, labelcolor=INK)

fig.savefig("paper/share_figure.png", facecolor=SURF)
print("ok")
