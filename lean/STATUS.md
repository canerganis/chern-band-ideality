# qgeo Lean: status (2026-12-01, main theorem proved)

Goal: Lean 4 + Mathlib proof of Proposition `appK:prop5` of `qgeo/paper/app_kappa1.tex`:
`κ(A) > 31/48` for `A > 0`, `A ≠ 1/2`, with `L` defined as the integral and `j0, j1, j2` the
closed forms of Lemma `appK:closed`.

**Done.** `Qgeo.kappa_gt` is proved with no `sorry`, no new axiom, no `native_decide`:

```
'Qgeo.kappa_B2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_region_I' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_region_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappat_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_tendsto_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Toolchain: Lean 4.36.0, Mathlib tag `v4.36.0`. Build (PowerShell), about 1.5 minutes with a warm
cache; the two kernel certificates (`Qgeo/Cert.lean`) take about 1.5 minutes more when rebuilt:

```
$env:PATH = "<home>\.elan\bin;" + $env:PATH
cd "<home>\Projects\New materials formula\lean"
lake exe cache get   # only once, fetches the Mathlib build cache
lake build
```

## What is proved, what is only stated

Proved: the inequality for the definitions in `Qgeo/Defs.lean` (about 40 lines, the only thing a
reader has to trust besides Lean and Mathlib). Not formalized, and not claimed: the reduction from
the band problem to this inequality, the identification of the closed forms with the torus
integrals (`exact_J_A.py`).

The equality case is in `Equality.lean` (optional variant): `κt` uses the forms of eq. `appK:33`
(`A j_k = ρ̂_k - A² σ̂_k t L₃`), which are defined at `A = 1/2`. Proved: `κt = κ` for `A ≠ 1/2`,
`κt(1/2) = 31/48`, `kappat_min` (`31/48 ≤ κt A` for `A > 0`, equality iff `A = 1/2`, the full
Proposition `appK:prop5`), and `kappa_tendsto_half` (the closed-form `κ` tends to `31/48` as
`A → 1/2`), via `|L₃(t) - 1/7| ≤ (2/9)|t|`.

## Files

| File | Content |
|---|---|
| `Defs.lean` | `L`, `j0`, `j1`, `j2`, `Φ`, `κ` |
| `PartA.lean` | eq. `appK:32`, `appK:33`, `E_I`, `E_II`, `W = LU + ωV`, `Y₁` (all identities of Part A) |
| `BoxBound.lean` | corner bounds of a polynomial on a box, soundness |
| `RegionB2.lean` | B2, `1/2 < A ≤ 1` (one box, no transcendental enclosure) |
| `Checker.lean` | computable `ℚ` enclosures and the bisection checker |
| `Integrals.lean` | `I m t = ∫₀¹ s^(2m)/(1+ts²)`: step identity, partial sums, bounds, monotonicity |
| `Enclosure.lean` | `2g L(-g²) = log((1+g)/(1-g))`, `h L(h²) = arctan h` (FTC), soundness of every enclosure and of the bisection |
| `Cert.lean` | `certB1`, `certB2p`: the checkers run by `decide +kernel` |
| `Regions.lean` | B1, B3, B2', B4, `j₂ > 0` on `(0,1/2)` and `(1,∞)`, assembly of the two regions |
| `Main.lean` | `Qgeo.kappa_gt` and `#print axioms` |
| `Equality.lean` | the `A = 1/2` variant: `kappat_min`, `kappa_tendsto_half` |

## How the pieces are done (deviations from `cert_kappa1.py`)

| Piece | Lean | Certificate |
|---|---|---|
| B3 `0 < A ≤ 199/20000` | one box, `Λ = A L ≤ (199/20000)·2.134 + 1/42` from the finite geometric expansion | `Λ₀` from `ln 200` |
| B1 `[199/20000, 1/2)` | bisection in `g ∈ [0, 99/100]`; `L₃(-g²)` by its series for `g < 1/2`, through `log` (argument reduction by powers of 2, `log 2 = (2/3) L(-1/9)`) for `g ≥ 1/2`; 519 cells, simulated: same cells as the certificate | `artanh` series |
| B2 `(1/2, 1]` | one box `[0,1] × [0,1/7]` | `M ∈ [L₃(1), 1/7]` |
| B2' `(1, 65/2]` | bisection in `h ∈ [1, 8]`, `arctan` reduced as in the appendix, `π` from Mathlib `pi_gt_d20`, `pi_lt_d20`; 103 cells (simulated) | `π` from Machin |
| B4 `A ≥ 65/2` | one box, `L ≤ L(64) = arctan 8 / 8 < π/16 < 1/5` | `L₁ = arctan(8)/8` enclosed |
| `j₂ > 0` | from the closed forms (`A j₂ = ρ̂₂ - A²σ̂₂ t L₃`, `ρ̂₂ ≥ 2/3`, the `L₃` term `≤ 1/7`) on `(0,1/2)`; from `L ≥ 0` on `(1,∞)` | taken from the integral representation |

Every side condition the soundness proofs need (`0 ≤ a ≤ b < 1`, lower ends of boxes `≥ 0`) is
tested inside the `Bool` checker, so nothing about the cell list is assumed.

## Findings

No error found. What that covers: the Part A identities and the five sign conditions B1 to B4 of
Step 3 are proved independently in Lean, and `Defs.lean` was compared line by line with Lemma
`appK:closed`, Definition `appK:defkappa` and the definition of `L_n` in the appendix. What it
does not cover: the code of `cert_kappa1.py` was not audited (its enclosures are replaced, not
re-run); the appendix's hand bound for `Λ₀` (the `x ln(2/x)` argument) was replaced by the
log-free bound, not verified. Two inputs the appendix takes from outside the closed forms are
proved here from the definitions: `j₂ > 0` (the certificate does not check it) and the
monotonicity and a priori bounds of `L`, `L₃`.

Cell counts: Lean only proves that each bisection returns `true`. The counts come from Python
mirrors of the same algorithm with the same parameters: B1 519 cells, smallest margin about
`1.49e-5` near `g ≈ 0.984` (`sim/simB1log.py 12 20 30`), B2' 103 cells, smallest margin about
`0.0216` (`sim/simB2p.py`, `N = 20`), the same counts as the certificate.

Simulation scripts used to choose the method: `sim/simB1log.py` (the B1 checker as implemented),
`sim/simB2p.py`, `sim/simB34.py`; `sim/simB1.py`, `sim/simB1b.py` are the rejected pure-series
variant for B1 (it needs 400 to 700 terms per point).
