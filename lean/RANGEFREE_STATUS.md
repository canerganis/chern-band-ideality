# Range-free bound, conditional form: status (2026-12-12)

Files (new, `lean/Qgeo/`; in the root import `Qgeo.lean` since 2026-12-13, see "Root build" at the end):

| File | Lines | sha256 | Content |
|---|---|---|---|
| `RangeFree.lean` | 483 | `2c17ac017111a5d570f1373617cb9946183fbbc868165f19b93b745ccc072a70` | from displays of the paper to `liminf T_j ã_j / min|h_j| ≥ A_cell/π` |
| `RangeFreeBox.lean` | 60 | `b21e683ca088ca1d31376553b7738e7b159daad9d9d1df17942c4346cc573b8a` | joins it with `Bernstein.lean`: `liminf T_j / r_j ≥ 2/(π d²)` on the square lattice |

See `BERNSTEIN_STATUS.md` for `Bernstein.lean`.

Note for readers of the public repository (2026-12-14):

* Corollary 3.8 (`cor:rangefree`) and the `MT` line numbers refer to a draft of version 5 of `main.tex`, which
  is not in the public repository yet. In version 4 the same inequality is in the paper without a label of its
  own: the first inequality of the last display in the proof of Theorem U′ (`app_unconditional.tex` line 316,
  `T_j/r_j ≥ 4π/(A_BZ a)(1 − o(1)) = A_cell/(π a)(1 − o(1))`, before `a ≤ a*(S)` is used), and on the square
  lattice the sentence of Theorem U that begins with "Moreover". The corollary adds no mathematics to these.
* The `AU` line numbers refer to `paper/app_unconditional.tex`, which is the same file in versions 4 and 5.
* The `colab/` folder named below is a local bridge to a Colab VM and is not in the public repository.
  `lake build` in `lean/` runs the same check on any machine with Lean 4 and Mathlib.

## What this is

A theorem CONDITIONAL on displayed lines of the paper. It is NOT a Lean proof of Corollary 3.8
(`cor:rangefree`) or of Theorems 3.1 and 3.7. The band map `h`, the functional `T`, the blow-up and the
bubble are not formalised. Everything in the files is about real sequences and constants.

What a reader gets: accept the displays listed below, and the statement follows in Lean, with every
constant checked (`π`, the factors 2, `A_BZ = 4π²/A_cell`, the cancellation of `|μ|` and of the pole
factor `P`).

## Main statements

`Qgeo.RangeFree.rangefree`: under `Hyp`, `(A_cell/π : EReal) ≤ liminf_j (T j * atil j / lo j)`.
`Qgeo.RangeFree.rangefree_eventually`: under `Hyp`, for every `c < A_cell/π`, eventually
`c < T j * atil j / lo j`.
`Qgeo.RangeFree.liminf_T_div_r`, `liminf_T_div_r_astar`: `liminf T_j/r_j ≥ A_cell/(π a)`, and
`≥ A_cell/(π a*)` when `a ≤ a*`.
`Qgeo.RangeFree.lattice_lower_bound`: `T_j ≥ (2π λ_j²/(A_BZ |μ|²))(1 − o(1))` from H1 to H3.
`Qgeo.RangeFree.ratio_upper_bound`: `r_j ≤ (λ_j²/(2|μ|²))(a + o(1))` from H4, H5.
`Qgeo.RangeFree.witness`: explicit sequences (`λ_j = 1/(j+1)`, any `A_cell, |μ|, S₀, a, P > 0`) satisfy
all of `Hyp` and have `T_j ã_j / min|h_j| = A_cell/π` for every `j`. So the hypotheses are jointly
satisfiable and the constant is exactly what they give.
`Qgeo.RangeFreeBox.liminf_T_div_r_box`: `Hyp` with `A_cell = 1`, plus a function `f` with Fourier support
in the box `[-d,d]²`, `0 ≤ f ≤ 1`, whose pure second partials at a point equal `a`, give
`(2/(π d²) : EReal) ≤ liminf_j T_j/r_j`.

The liminf is taken in `EReal`, so it is the mathematical liminf also when the ratio is unbounded.

## Hypotheses (`Hyp`) and where they are in the paper

`PU` = `qgeo/proof_unconditional.md`, `AU` = `qgeo/paper/app_unconditional.tex`, `MT` = `qgeo/paper/main.tex`.
Case covered: aligned bubble (`e_∞ = ẑ`), constant bubble factor `S₀ > 0`, any lattice.

| Hypothesis | Content | Source |
|---|---|---|
| H1 | `√T_j·[√(π/2)·√I_j + (C_ε/2)·√X_j] ≥ (π λ_j/|μ|)·P·(1 + δ_j)`, eventually, `δ_j → 0` | the "Combining" display of Step 2: AU 233 to 236, PU 196 |
| H2 | `I_j → A_BZ·P²`, `A_BZ = 4π²/A_cell` | AU 301 and 309, PU 246 and 260 |
| H3 | `X_j → 0` | AU 212, PU 176 |
| H4 | `r_j ≤ M_j (S₀ + η_j)`, eventually, `η_j → 0`, `r_j = lo_j/hi_j` | AU 251, PU 212 |
| H5 | `2 S₀ |μ|² M_j/λ_j² → a`, `a > 0` | AU 264, PU 226 |
| H6 | `ã_j = a·hi_j` | MT 226 |
| signs | `λ_j, lo_j, hi_j, P, |μ|, S₀, A_cell > 0`; `T_j, I_j, X_j, C_ε ≥ 0` | facts of the setting, not displays |

H1 stays the unsquared Cauchy–Schwarz display with `I_j` and `X_j` in it; no hypothesis is the
conclusion or the squared lower bound on `T`.

## What stays on paper

* H1 to H6 themselves: the band map, `T`, the bubble, Lemma 5, Stokes and Cauchy–Schwarz on the torus.
* The existence of the subsequence and of the bubble datum. The index `j` of every sequence in the files
  runs over that subsequence; `a` is a number of its limit profile, not of a single band.
* `|deg n_j| = 1`, the fixed finite hopping set, `r_j → 0`, `T_j/r_j` bounded.
* The reduction to the aligned, constant factor case (the other cases give `T_j/r_j → ∞`).
* For `RangeFreeBox`: that the `a` of `Hyp` is the second partial derivative at the bubble point of a
  limit profile `f` with Fourier support in the box and `0 ≤ f ≤ 1`.

Differences between the Lean hypotheses and the paper's wording, none a different constant or a reversed
inequality: (1) the paper normalises `max|h_j| = 1` and writes `r_j = min|h_j|`, the Lean statement keeps
`lo/hi`; (2) the display H1 is written in the paper for the square lattice only, the general lattice
proof says the argument goes through and changes only `I_j` (H2); (3) the paper has
`(2/(1 − p·e_∞))²` in H2, equal to `P²` in the aligned case; (4) the paper has `a ≥ 0` in general, `a > 0`
is the case of the corollary.

## How it was checked

On Google Colab, not on this computer: CPU runtime, Lean 4.36.0, Mathlib `v4.36.0`, pin files of this
project copied verbatim, `lake build <module>` (applies `autoImplicit = false`). Run by the main session,
independently of the writing agent's own standalone checks. `Qgeo.RangeFreeBox` was built by lake together
with `Qgeo.Bernstein` and `Qgeo.RangeFree`; the other `Qgeo` modules were not built there.

```
LAKE_BEGIN Qgeo.RangeFree sha256 2c17ac017111a5d570f1373617cb9946183fbbc868165f19b93b745ccc072a70
info: Qgeo/RangeFree.lean:471:0: 'Qgeo.RangeFree.ereal_le_liminf_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:472:0: 'Qgeo.RangeFree.eventually_lt_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:473:0: 'Qgeo.RangeFree.lower_bound_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:474:0: 'Qgeo.RangeFree.lattice_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:475:0: 'Qgeo.RangeFree.ratio_upper_alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:476:0: 'Qgeo.RangeFree.ratio_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:477:0: 'Qgeo.RangeFree.core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:478:0: 'Qgeo.RangeFree.liminf_T_div_r' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:479:0: 'Qgeo.RangeFree.liminf_T_div_r_astar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:480:0: 'Qgeo.RangeFree.core_rangefree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:481:0: 'Qgeo.RangeFree.rangefree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:482:0: 'Qgeo.RangeFree.rangefree_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFree.lean:483:0: 'Qgeo.RangeFree.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=42s olean=True errors=0
LOCAL_SHA256 2c17ac017111a5d570f1373617cb9946183fbbc868165f19b93b745ccc072a70 MATCH

LAKE_BEGIN Qgeo.RangeFreeBox sha256 b21e683ca088ca1d31376553b7738e7b159daad9d9d1df17942c4346cc573b8a
ℹ [18254/18255] Built Qgeo.RangeFreeBox (62s)
info: Qgeo/RangeFreeBox.lean:60:0: 'Qgeo.RangeFreeBox.liminf_T_div_r_box' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=88s olean=True errors=0
LOCAL_SHA256 b21e683ca088ca1d31376553b7738e7b159daad9d9d1df17942c4346cc573b8a MATCH
```

Warnings in `RangeFree.lean`: linter notes only (an unused `ring` or `dsimp only`), plus lake's advice
about the module system. Not cleaned up.

Other checks: no `sorry`, `axiom`, `native_decide`, `set_option`, `unsafe` in the files (text scan, 0 hits).
Negative controls: `rangefree` with the constant changed to `2 A_cell/π` is rejected (exit 1);
`liminf_T_div_r_box` with the constant changed to `3/(π d²)` is rejected (exit 1, type mismatch).
Statements were read by the main session against PU Step 2 to 4 and the general lattice changes 2 and 3.

Reproduce (needs the Colab bridge running and a prepared VM, see `colab/colab_check.py`), from `lean/colab`,
in this order because the last module imports the first two:
`python colab_lake_build.py ../Qgeo/Bernstein.lean Qgeo.Bernstein`,
`python colab_lake_build.py ../Qgeo/RangeFree.lean Qgeo.RangeFree`,
`python colab_lake_build.py ../Qgeo/RangeFreeBox.lean Qgeo.RangeFreeBox`.

Appendix line numbers in the table were checked by the main session against
`app_unconditional.tex` as of 2026-12-12 (lines 212, 235, 251, 264, 301, 309).

## Addendum: the "Combining" display split into its four inputs (2026-12-12, late)

`Qgeo/RangeFreeSplit.lean` (136 lines, sha256 `3bd32bf9c7376dab5ab916f3db9b338a3c18a19b8729f51be9c0d384e44d6291`,
imports `Qgeo.RangeFree`, not in the root import, not committed). Written by the main session.

H1 is no longer a hypothesis there. `HypSplit` replaces it by the four facts from which the paper obtains
it, with `A_j = |∫_{Ω_j} ∂_z w'_j|`, `B_j = |∮_{circle} w'_j dz̄|`, `D_j = |∮_{∂X_j} w'_j dz̄|` as real sequences:

| Field | Content | Source (AU = `app_unconditional.tex`) | Tool |
|---|---|---|---|
| `stokes` | `A_j ≥ B_j/2 − D_j/2` | AU 216 | Stokes on `Ω_j` |
| `degzero` | `D_j ≤ C_ε √X_j √T_j` | AU 210 | Lemma `appU:degzero` |
| `circle` | `B_j/2 ≥ (π λ_j/|μ|)·P·(1 + δ_j)` (the paper has equality) | AU 225 | residue on the circle, bubble convergence |
| `cs` | `A_j ≤ √(π/2) √T_j √I_j` | AU 233 | Cauchy Schwarz |

`combining`: the four give H1. `HypSplit.toHyp`: `HypSplit` gives `Hyp`. `rangefree_split`: `HypSplit` gives
`(A_cell/π : EReal) ≤ liminf T_j ã_j / min|h_j|`. Still conditional: `Ω_j`, `X_j` and the integrals are not
formalised.

```
LAKE_BEGIN Qgeo.RangeFreeSplit sha256 3bd32bf9c7376dab5ab916f3db9b338a3c18a19b8729f51be9c0d384e44d6291
ℹ [18252/18253] Built Qgeo.RangeFreeSplit (101s)
info: Qgeo/RangeFreeSplit.lean:134:0: 'Qgeo.RangeFreeSplit.combining' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFreeSplit.lean:135:0: 'Qgeo.RangeFreeSplit.HypSplit.toHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFreeSplit.lean:136:0: 'Qgeo.RangeFreeSplit.rangefree_split' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=116s olean=True errors=0
LOCAL_SHA256 3bd32bf9c7376dab5ab916f3db9b338a3c18a19b8729f51be9c0d384e44d6291 MATCH
```

Reproduce after the three builds above: `python colab_lake_build.py ../Qgeo/RangeFreeSplit.lean Qgeo.RangeFreeSplit`.

Negative control for the split: `combining` with `C/2` changed to `C/4` is rejected (exit 1).

## Addendum: the Cauchy Schwarz input proved (2026-12-12, late)

`Qgeo/WeightedCS.lean` (233 lines, sha256 `cb1de2536736bb672d2b8ec1f7f758abf922b07778f5c8c6aa1562dc8f002354`,
`import Mathlib` only, written by a subagent, not in the root import, not committed).

The field `cs` of `HypSplit` (AU 233) is a theorem here, in abstract measure theoretic form. With
`e g w x = (2/π)·‖g x‖²/(1 + ‖w x‖²)²` and `W w x = (1 + ‖w x‖²)²`, for any measure `μ`, any set `Ω`, any
`g w : α → ℂ`:

`norm_setIntegral_le`: if `e g w` and `W w` are integrable on `Ω`, then
`‖∫_Ω g‖ ≤ √(π/2)·√(∫_Ω e)·√(∫_Ω W)`.
`cs_of_le`, `cs_eventually`: with `A = ‖∫_Ω g‖`, `∫_Ω e ≤ T`, `I = ∫_Ω W`, the inequality
`A ≤ √(π/2)·√T·√I`, the second in exactly the shape of the field `cs`.
`sanity_equality`, `constant_sharp`: a one point example with equality; no constant below `√(π/2)` works.

The two integrability hypotheses are needed (Mathlib's integral of a non integrable function is 0). In the
paper they hold because `e_j` is continuous on the compact torus and `(1+|w'_j|²)² ≤ (1+ω₊²)²` on `Ω_j`
(AU 228). Still on paper: the (S2) identity for `e`, that `T_j` is the integral of `e_j ≥ 0` over the whole
torus (which gives `∫_Ω e ≤ T`), and the identification of `g` with `∂_z w'_j`.

```
LAKE_BEGIN Qgeo.WeightedCS sha256 cb1de2536736bb672d2b8ec1f7f758abf922b07778f5c8c6aa1562dc8f002354
info: Qgeo/WeightedCS.lean:228:0: 'Qgeo.WeightedCS.norm_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/WeightedCS.lean:229:0: 'Qgeo.WeightedCS.norm_setIntegral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/WeightedCS.lean:230:0: 'Qgeo.WeightedCS.cs_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/WeightedCS.lean:231:0: 'Qgeo.WeightedCS.cs_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/WeightedCS.lean:232:0: 'Qgeo.WeightedCS.sanity_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/WeightedCS.lean:233:0: 'Qgeo.WeightedCS.constant_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=183s olean=True errors=0
LOCAL_SHA256 cb1de2536736bb672d2b8ec1f7f758abf922b07778f5c8c6aa1562dc8f002354 MATCH
```

Built by the main session with `lake build` on Colab, independently of the subagent's standalone check.
Negative control: `norm_integral_le` with `π/2` changed to `π/3` is rejected (exit 1, 2 errors).
Reproduce: `python colab_lake_build.py ../Qgeo/WeightedCS.lean Qgeo.WeightedCS`.

## Addendum: the circle term proved (2026-12-12, late)

`Qgeo/CircleTerm.lean` (339 lines, sha256 `5f2b9f05794428248a63d1a8fb22b68cbd3e3aec9a0b219cb2c515a56fa45c9a`,
`import Mathlib` only, written by a subagent, not in the root import, not committed).

The field `circle` of `HypSplit` (AU 219 to 225) is a theorem here, given uniform convergence on the circle.
Definitions: `cbarIntegral f c R = ∫ θ in 0..2π, conj (deriv (circleMap c R) θ) * f (circleMap c R θ)`, the
paper's `∮ f dκ̄` on the counterclockwise circle, and
`wN α β μ κp κ = β / conj α + 1 / (conj α ^ 2 * conj μ * (conj κ - conj κp))`.

`cbarIntegral_wN`: for `α ≠ 0`, `μ ≠ 0`, `κp` in the open disc, the integral is `-2πi / (ᾱ² μ̄)`.
`half_norm_cbarIntegral_wN`: half its modulus is `π / (|α|² |μ|)`. `inv_normSq_eq`: `1/|α|² = 1 + |β/ᾱ|²`
when `|α|² + |β|² = 1`. `cbarIntegral_affine`: the change of variables `κ ↦ c_j + λ κ`.
`circle_term_scaled`: if the rescaled functions are continuous on the circle and converge uniformly on it to
`wN`, there is `δ_j → 0` with `(π λ_j/|μ|)·(1/|α|²)·(1 + δ_j) = |∮_{c_j + λ_j ∂O} W_j dz̄| / 2` for all `j`.
`wN_eq_mobius`: the algebra of AU 221 to 223.

Still on paper: the uniform convergence itself (it comes from the bubble), that `wN` is the coordinate of
`R₁N_μ`, and `1/|α|² = 2/(1 − p·ẑ)`.

`lake build Qgeo.CircleTerm` on Colab by the main session: `LAKE_END exit=0 time=285s olean=True errors=0`,
ten `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`, LOCAL_SHA256 MATCH.
Negative control: `cbarIntegral_wN` with the sign of the value flipped is rejected (exit 1, 2 errors).
Reproduce: `python colab_lake_build.py ../Qgeo/CircleTerm.lean Qgeo.CircleTerm`.

State of the four inputs of the "Combining" display after these two files: `cs` proved (abstract form),
`circle` proved given uniform convergence on the circle, `stokes` and `degzero` on paper.

## Addendum: the pieces joined in one theorem (2026-12-12, late)

`Qgeo/RangeFreeAssembled.lean` (289 lines, sha256 `39b275c638aa272c5a7150c1b6d1ec88501ee62a18ac3757cacce63f32fa6012`,
imports `Qgeo.RangeFreeSplit`, `Qgeo.WeightedCS`, `Qgeo.CircleTerm`; written by a subagent, not in the root
import, not committed).

`rangefree_assembled`: under `HypAssembled`, `(A_cell/π : EReal) ≤ liminf T_j ã_j / min|h_j|`. Compared with
`Hyp`, the display H1 is gone and no `δ` appears. `B_j` is `‖cbarIntegral (Wb j) (c_j + λ_j c) (λ_j R)‖`, `A_j`
is `‖∫_{Ω_j} g_j‖`, `|μ|` is `‖μ‖` and `P` is `1/‖α‖²`.

What is still a hypothesis, and the tool behind each one:

| Field | Tool or fact | Source |
|---|---|---|
| `stokes` | Stokes on `Ω_j` | AU 216 |
| `degzero` | Lemma `appU:degzero` | AU 210 |
| `W_cont`, `W_unif` | uniform convergence of the rescaled coordinate on the circle (bubble) | AU 219 |
| `α_ne`, `μ_ne`, `κp_mem` | geometry of `R₁` and of the cap; `wN` is the coordinate of `R₁N_μ`; `1/|α|² = 2/(1 − p·ẑ)` | AU 221 to 225 |
| `e_int`, `W_int` | integrability on `Ω_j` (continuity, the bound of AU 228) | AU 228 |
| `A_eq`, `I_eq` | definitions of `A_j`, `I_j` | AU 216, 229 |
| `e_le_T` | (S2) identity for `e`, `T_j = ∫ e_j` over the torus, `e_j ≥ 0` | (S2), AU 233 |
| `H2` | dominated convergence for `I_j`, in the aligned case `e_∞ = ẑ` | AU 229, 241, 260 |
| `H3` to `H6`, `η_lim`, signs | as in the table above | |

Two identifications are not expressed in the structure and stay on paper: that `g_j` is `∂_z w'_j`, and that
the function `w_j` on the measure space and the function `Wb j` on the plane are the same coordinate `w'_j`.
In the structure the measure side and the circle side meet only through `stokes`.

`witness`: the hypotheses are jointly satisfiable (one point space with a Dirac mass, `Wb j = wN 1 0 1 0`,
`λ_j = 1`, `T_j = j + 1`). It shows the structure is not contradictory. It does not test the constant, since
`T_j` grows there; sharpness of `A_cell/π` is shown only at the level of real sequences by
`Qgeo.RangeFree.witness`.

```
LAKE_BEGIN Qgeo.RangeFreeAssembled sha256 39b275c638aa272c5a7150c1b6d1ec88501ee62a18ac3757cacce63f32fa6012
info: Qgeo/RangeFreeAssembled.lean:288:0: 'Qgeo.RangeFreeAssembled.rangefree_assembled' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/RangeFreeAssembled.lean:289:0: 'Qgeo.RangeFreeAssembled.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=14s olean=True errors=0
LOCAL_SHA256 39b275c638aa272c5a7150c1b6d1ec88501ee62a18ac3757cacce63f32fa6012 MATCH
```

(The 14 s is a replay; the subagent's first build of the same sha took 289 s.) Negative control: the conclusion
with `2 * A_cell / π` is rejected (exit 1, 3 errors).

Reproduce, in this order, from `lean/colab` after `colab_check.py setup`:
`colab_lake_build.py ../Qgeo/RangeFree.lean Qgeo.RangeFree`, then `RangeFreeSplit`, `WeightedCS`, `CircleTerm`,
`RangeFreeAssembled` in the same way.

Wording that is allowed: "the lower bound is machine checked conditional on the listed facts of the paper's
proof". Not allowed: that the general statement is proved in Lean.

Docstrings (2026-12-13): `RangeFreeAssembled.lean` and `RangeFreeSplit.lean` now state that the case covered
is the aligned one (`e_∞ = ẑ`, constant bubble factor). `H2` is written with `(1/‖α‖²)²`, which is the
paper's limit only when `e_∞ = ẑ` (AU 229, 241, 260). Only comments changed; the sha256 values above are
those before the edit. New values:

| File | Lines | sha256 |
|---|---|---|
| `RangeFreeSplit.lean` | 140 | `d35797a248f617fce3f0d883101c5530c294eda959d972ea4fc512cacb45665e` |
| `RangeFreeAssembled.lean` | 294 | `557e9127e57647fbc50ebe883a8f80f76f582b79ac640b7e29dda75ba9cbbac2` |

## Root build (2026-12-13)

`Qgeo.lean` now also imports `Qgeo.RangeFreeBox` and `Qgeo.RangeFreeAssembled`, which pulls in every file
above. Full `lake build` of the root on Colab (`colab/colab_root_build.py`, all 40 files of `Qgeo.lean` and
`Qgeo/*.lean` packed together):

```
ROOT_BEGIN files 40 sha256 d2daf6079d3939580eac9fbe5903d0759e1d9fa566a63a623e7a95a042efbfb8
AXIOM_LINES 77 NONSTANDARD 0
ROOT_END exit=0 time=42s errors=0 oleans=39
LOCAL files 40 sha256 d2daf6079d3939580eac9fbe5903d0759e1d9fa566a63a623e7a95a042efbfb8
```

The 42 s is a replay after the first run of the same pack (over 50 min, it outlived the bridge timeout).
Every `#print axioms` line in the tree shows only `propext`, `Classical.choice`, `Quot.sound`.
