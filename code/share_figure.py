"""Figure for sharing: distance from ideal (T) against gap/bandwidth (r), range one, same-position orbitals.

Data: two band optimum from the T*(r) table of README (twoband.py); middle band family from three_band.md
(T = c rho^2, r = D/W) and the free optimisation point of nband_mid.py.
"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE = "#2a78d6", "#eb6834"
INK, INK2, GRID, SURF = "#0b0b0b", "#52514e", "#e4e3df", "#fcfcfb"

r2 = np.array([0.0045, 0.017, 0.054, 0.146, 0.285, 0.504, 0.762, 0.943])
T2 = np.array([0.00290, 0.0106, 0.0321, 0.0803, 0.1448, 0.2343, 0.3296, 0.3937])
r3 = np.array([0.00582, 0.00831, 0.01164, 0.01662])
T3 = np.array([0.4501 * 0.035 ** 2, 0.4499 * 0.05 ** 2, 0.4490 * 0.07 ** 2, 0.4470 * 0.10 ** 2])
r3o, T3o = 0.02205, 1.98e-3

plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 15})
fig, ax = plt.subplots(figsize=(16, 9), dpi=120)
fig.patch.set_facecolor(SURF); ax.set_facecolor(SURF)
rr = np.logspace(np.log10(0.003), 0, 200)

ax.plot(rr, (31 / 48) * rr, color=BLUE, lw=2, zorder=3)
ax.plot(r2, T2, "o", color=BLUE, ms=9, mec=SURF, mew=2, zorder=4)
rm = np.logspace(np.log10(0.003), np.log10(0.06), 100)
ax.plot(rm, 16.3 * rm ** 2, color=ORANGE, lw=2, zorder=3)
ax.plot(r3, T3, "s", color=ORANGE, ms=9, mec=SURF, mew=2, zorder=4)
ax.plot([r3o], [T3o], "D", color=ORANGE, ms=10, mec=SURF, mew=2, zorder=4)
rf = np.logspace(np.log10(0.003), np.log10(0.08), 100)
ax.plot(rf, (2 / np.pi) * rf ** 2, color=INK2, lw=1.5, ls=(0, (5, 4)), zorder=2)
ax.fill_between(rf, 1e-6, (2 / np.pi) * rf ** 2, color=INK2, alpha=0.08, lw=0, zorder=1)

ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(0.003, 1.0); ax.set_ylim(4e-6, 1.0)
ax.grid(True, which="major", color=GRID, lw=1); ax.set_axisbelow(True)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
for s in ("left", "bottom"):
    ax.spines[s].set_color(GRID)
ax.tick_params(colors=INK2, length=0, labelsize=14)
ax.set_xlabel("band gap / total bandwidth", color=INK2, labelpad=10)
ax.set_ylabel("distance from an ideal band, T", color=INK2, labelpad=10)

ax.text(0.2, 0.3, "lowest band\nT → (31/48) × gap ratio  (exact constant)", color=INK, fontsize=15, va="bottom", ha="right")
ax.text(0.03, 9e-3, "middle band\nT ∝ (gap ratio)²", color=INK, fontsize=15, va="top", ha="left")
ax.annotate("optimised model", xy=(r3o, T3o), xytext=(0.04, 7e-4), color=INK2, fontsize=13, va="center",
            arrowprops=dict(arrowstyle="-", color=INK2, lw=1))
ax.text(0.085, 1.2e-5, "no band of any kind below this line\n(proved for small gap ratio)", color=INK2, fontsize=13, ha="left", va="bottom")
ax.plot([], [], "o-", color=BLUE, lw=2, ms=8, label="lowest band (two orbitals)")
ax.plot([], [], "s-", color=ORANGE, lw=2, ms=8, label="middle band (three orbitals)")
ax.legend(loc="upper left", frameon=False, fontsize=14, labelcolor=INK)

fig.suptitle("A short range lattice band cannot be ideal and widely gapped at once", x=0.065, y=0.965, ha="left",
             fontsize=22, color=INK, fontweight="bold")
fig.text(0.065, 0.895, "Chern number 1, all orbitals at one site, nearest and diagonal hopping. Points: computed models. Lines: proved asymptotic laws.",
         fontsize=13.5, color=INK2, ha="left")
fig.text(0.065, 0.02, "Draft, AI produced, not yet read by an independent expert. M. C. Erganis, 2026.", fontsize=11.5, color=INK2, ha="left")
fig.subplots_adjust(left=0.085, right=0.97, top=0.86, bottom=0.12)
fig.savefig("paper/share_figure.png", facecolor=SURF)
print("ok")
