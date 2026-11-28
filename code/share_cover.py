"""Cover image for the X article, 5:2 (2000 x 800). Same data and palette as share_figure.py."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE = "#3987e5", "#d95926"
INK, INK2, GRID, SURF = "#f0efec", "#c3c2b7", "#343432", "#1a1a19"

r2 = np.array([0.0045, 0.017, 0.054, 0.146, 0.285, 0.504, 0.762, 0.943])
T2 = np.array([0.00290, 0.0106, 0.0321, 0.0803, 0.1448, 0.2343, 0.3296, 0.3937])
r3 = np.array([0.00582, 0.00831, 0.01164, 0.01662])
T3 = np.array([0.4501 * 0.035 ** 2, 0.4499 * 0.05 ** 2, 0.4490 * 0.07 ** 2, 0.4470 * 0.10 ** 2])
r3o, T3o = 0.02205, 1.98e-3

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 15, "mathtext.fontset": "dejavusans"})
fig = plt.figure(figsize=(16, 6.4), dpi=125)
fig.patch.set_facecolor(SURF)

fig.text(0.045, 0.875, "3 DAYS  ·  3 AI MODELS  ·  1 OPEN PHYSICS PROBLEM", fontsize=14, color=INK2, fontweight="bold")
fig.text(0.045, 0.665, "Ideal or widely gapped.\nNot both.", fontsize=39, color=INK, fontweight="bold", linespacing=1.1, va="center")
fig.text(0.045, 0.27, "31/48", fontsize=80, color=BLUE, fontweight="bold", va="center")
fig.text(0.33, 0.315, r"$T \;\geq\; \dfrac{2}{\pi d^{2}} \times \dfrac{\mathrm{gap}}{\mathrm{bandwidth}}$", fontsize=22, color=INK, va="center")
fig.text(0.33, 0.165, "exact constant for nearest\nand diagonal hopping", fontsize=15, color=INK2, va="center", linespacing=1.3)

ax = fig.add_axes([0.595, 0.16, 0.375, 0.74])
ax.set_facecolor(SURF)
rr = np.logspace(np.log10(0.003), 0, 200)
ax.plot(rr, (31 / 48) * rr, color=BLUE, lw=3, zorder=3)
ax.plot(r2, T2, "o", color=BLUE, ms=10, mec=SURF, mew=2, zorder=4)
rm = np.logspace(np.log10(0.003), np.log10(0.06), 100)
ax.plot(rm, 16.3 * rm ** 2, color=ORANGE, lw=3, zorder=3)
ax.plot(r3, T3, "s", color=ORANGE, ms=10, mec=SURF, mew=2, zorder=4)
ax.plot([r3o], [T3o], "D", color=ORANGE, ms=11, mec=SURF, mew=2, zorder=4)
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
ax.tick_params(colors=INK2, length=0, labelsize=12)
ax.set_xlabel("band gap / bandwidth", color=INK2, labelpad=6, fontsize=14)
ax.set_ylabel("distance from ideal, T", color=INK2, labelpad=6, fontsize=14)
ax.text(0.2, 0.33, "lowest band\nlinear law", color=INK, fontsize=14, va="bottom", ha="right", fontweight="bold")
ax.text(0.085, 9e-3, "middle band:\nsquare law", color=INK, fontsize=14, va="center", ha="left", fontweight="bold")
ax.text(0.07, 1.2e-5, "forbidden", color=INK2, fontsize=12.5, ha="right", va="bottom")

fig.savefig("paper/x_article_cover.png", facecolor=SURF)
print("ok")
