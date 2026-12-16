# Batch 3 (2026-12-14): constants and finite steps of the paper

New files in `Qgeo/`. Each was written against a statement fixed beforehand from the paper,
compiled on Google Colab (Lean 4.36.0, Mathlib v4.36.0) with `colab/colab_lake_build.py`
by the orchestrating session itself (not only by the writer), the sha256 that Colab
compiled was compared with the local file, and one wrong-constant control per main
statement was compiled and had to fail. No `sorry`, `axiom`, `native_decide`, `unsafe`,
`set_option`. Axioms printed by `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound` only.

Notes on the checks. (1) The sha256 in each section is that of the bytes Colab compiled in
that check, which is the local working file. Fifteen of the files were written with CRLF
line endings; git stores them with LF, so `git show HEAD:<path> | sha256sum` differs for
those. The aggregate build at the end of this file compiles the LF bytes that git stores
and lists their sha256 next to the working file sha256. (2) Where the writer had already built the same bytes on the
same Colab VM, the orchestrator's `lake build` is a cache replay for that sha (about 30 s),
not a second compilation; the wrong-statement controls are always real compilations. A
fresh compilation of every file of this batch together is the aggregate build recorded at
the end of this file.

**Root import done (2026-12-16).** `Qgeo.lean` imports these files through
`Qgeo/Batch3All.lean`, so a plain `lake build` covers them together with the older files.
Build record: the last section of this file. Sections written before that date call the root
import pending; that is no longer so. Each file was also built as a `lake` module on its own.

What these files are and are not: they certify explicit constants, finite dimensional
statements and conditional steps. They do not add any analytic theorem of the paper
(Theorems R, S, D, Q, U, the bubbling and degree arguments stay on paper).

## Qgeo/FreeBubble.lean

Paper: `main.tex`, Appendix `app:V` (line 848) and the sketch of Theorem V (line 345).

| Lean | Statement |
|---|---|
| `integral_bubble_density` | `∫_{ℝ²} 2/(1+x²+y²)² = 2π` |
| `integral_bubble_density_sq` | `∫_{ℝ²} (2/(1+x²+y²)²)² = 4π/3` |
| `two_thirds` | `(1/(2π)) · ∫ (2/(1+x²+y²)²)² = 2/3` |
| `polar_form_app_V` | `8π ∫₀^∞ ϱ (1+ϱ²)⁻⁴ dϱ = 4π/3`, the display in `app:V` |
| `integrable_bubble_density`, `integrable_bubble_density_sq` | both densities are integrable |

Meaning: the number `2/3` in Theorem V is the value of the explicit bubble integral.
Not covered: that the curvature of a band concentrates on this bubble (Theorems R, S),
and the lower semicontinuity step.

Check: `LAKE_END exit=0 errors=0`, sha256
`23d61eddb7d6c38f74e29f54e84c0375594b7e92c9c1eee3c0b12e8c5ec4ab64` MATCH.
Control: `4π/3` replaced by `4π/5` in `integral_bubble_density_sq`: rejected
(`unsolved goals`, exit 1).

## Qgeo/AStarNN.lean

Paper: `app_unconditional.tex`, the paragraph on `a*(S)` (line 321), items (1) and (3).

Definitions (fixed before the proof was written): `IsAdmissible S f` says `f` is a real
trigonometric polynomial with Fourier support in the finite set `S ⊂ ℝ²`
(`f(x,y) = Σ_{R∈S} Re(c_R e^{i R·(x,y)})`) and `0 ≤ f ≤ 1`. `isoCurvatures S` is the set
of `a` such that some admissible `f` has a zero at a point where its Hessian is `a·I`
(second derivatives `a`, `a`, mixed derivatives `0`, all as Mathlib `deriv`).

| Lean | Statement |
|---|---|
| `isoCurvatures_squareNN` | `IsGreatest (isoCurvatures {(0,0),(1,0),(0,1)}) (1/4)` |
| `isoCurvatures_triNN` | `IsGreatest (isoCurvatures {(0,0),(1,0),(1/2,√3/2),(1/2,−√3/2)}) (1/3)` |
| `isoCurvatures_skewSet` | `isoCurvatures {(0,0),(1,0),(1,1)} = {0}` |

Meaning: `a* = 1/4` for square nearest neighbour hopping and `a* = 1/3` for triangular
nearest neighbour hopping are exact, attained maxima; the skew set has no positive
isotropic curvature (the Lean statement `= {0}` is stronger than the paper's "no positive").
Not covered: the numerical LP values of `a*` for larger sets.

Check: `LAKE_END exit=0 errors=0`, sha256
`08356bf4ede991f756c0db7041b3eb09ef9d9a7ea7885b16cd063fcb183ef89a` MATCH.
Controls: `1/4 → 1/5` and `1/3 → 1/2` in the two `IsGreatest` statements: both rejected (exit 1).

## Qgeo/AStarBounds.lean

Imports `Qgeo.AStarNN` and `Qgeo.RangeFree`. **Conditional**, in the same sense as
`RangeFreeBox.lean`: the hypothesis `Qgeo.RangeFree.Hyp` packages the analytic steps of
Corollary 3.8 that stay on paper (see `RANGEFREE_STATUS.md`). Under `Hyp`:

| Lean | Statement |
|---|---|
| `liminf_T_div_r_squareNN` | cell area 1, `a ∈ isoCurvatures squareNN` ⟹ `4/π ≤ liminf T_j/r_j` |
| `liminf_T_div_r_triNN` | cell area `√3/2`, `a ∈ isoCurvatures triNN` ⟹ `3√3/(2π) ≤ liminf T_j/r_j` |

Wording that is allowed: "conditional on the listed steps, the constants `4/π` and
`3√3/(2π)` follow". Not allowed: "the nearest neighbour bound is proved in Lean".

Check: `LAKE_END exit=0 errors=0`, sha256
`c4fd2da0f329dfc5f6bb7fd5f4bbdf480559f07d5119ab663199206ccb944c68` MATCH.
Control: `4/π → 5/π`: rejected (`Type mismatch`, exit 1).

## Qgeo/SymA0Value.lean

Imports `Qgeo.SymMain`; uses the library's own `J`, `qb`, `pA`, `pbar`, `Q`.
Paper: Section `appK:sec:A0` ("(appK:31) alone is not enough"). Before this file the
statement below was numerical only (`SYM_STATUS.md`, "Açık kalanlar").

| Lean | Statement |
|---|---|
| `J_qb_A0` | for every real `b`: `J(q_b, p⁽⁰⁾) = π(1/3 − 2b/3 + 2b²)` |
| `J_qb_A0_half` | `b = 1/2` gives `π/2`, the existing `J_A0` |
| `scaled_A0` | `(p̄/π)·J(q_b, p⁽⁰⁾) = 2/3 − 4b/3 + 4b²` |
| `value_one_sixth` | at `b = 1/6` the value is `5/9` |
| `not_forall_bound_A0` | `¬ ∀ q ∈ Q, 31/48 ≤ (p̄/π)·J(q, p⁽⁰⁾)` |
| `inf_qb_A0` | `5/9 ≤ (p̄/π)·J(q_b, p⁽⁰⁾)` for every `b` |

Meaning: at `A = 0` the reduced bound `31/48` fails on the full class `Q`
(`5/9 < 31/48`), so the hypothesis `h0` (`∇q̃(π, π) = 0`) of `Qgeo.Sym.reduced_bound`
cannot be dropped. This is not a gap in the paper: the paper closes `A = 0` by Steps 1
and 2 of Lemma `appK:A0`, which stay on paper. `SymMain.lean` and `SYM_STATUS.md` still
call the counterexample numerical; they were not edited in this batch.

Check: `LAKE_END exit=0 errors=0`, sha256
`706c7e560d56542ebccc80b42241e4f181c9365167154cecf13f971a049c5bc1` MATCH.
Controls (each built as a lake module): coefficient `2b/3 → b/3` in `J_qb_A0`,
`5/9 → 5/8` in `value_one_sixth`, `5/9 → 4/7` in `inf_qb_A0`: all three rejected (exit 1).

## Qgeo/NormalForm.lean

Imports `Qgeo.SymMain`. Paper: `app_kappa1.tex`, Section `appK:sec:normal`, lines 97 to 113
and 146 to 158. `SYM_STATUS.md` listed the normal form derivation as not in Lean.

| Lean | Statement |
|---|---|
| `normal_form_iff` | a real range one polynomial `f` has `f(0) = 0`, `∇f(0) = 0`, `Hess f(0) = I` if and only if `f = pN A s₁ s₂` for some real `A, s₁, s₂` |
| `J_smul` (and `J_scale`) | `J(c·q, a·p) = (‖c‖²/a²)·J(q, p)` for `a > 0`, every complex `c` |
| `pbar_smul` | `pbar(a·p) = a·pbar p` for `a ≥ 0` |
| `reduced_bound_original` | `f` real, range one, `f ≥ 0`, `f(0) = 0`, `∇f(0) = 0`, `Hess f(0) = a·I`, `a > 0`; `q` range one, `q(0) = 0`, `∂_z̄q(0) = 0`, `∂_z q(0) ≠ 0`. Then `31/48 ≤ (a·max f/(π·|∂_z q(0)|²))·J(q, f)` |
| `reduced_bound_original_instance` | an explicit pair satisfying all hypotheses |

`reduced_bound_original` carries the same clause as `Qgeo.Sym.reduced_bound_normal` for the
degenerate case: if `f = a·p⁽⁰⁾` then `∇q(π, π) = 0` is assumed (Steps 1 and 2 of Lemma
`appK:A0`, on paper). Meaning: the paper's display (appK:31) together with the reduced bound,
in the original variables. With the paper's normalisation `max f = 1` it reads
`a J(q,f)/(π ℓ²) ≥ 31/48`. Not covered: Proposition `appK:R` (that a sequence has such a limit
pair and that `liminf T/r ≥ a J/(π ℓ²)`), which stays on paper. So this is not Theorem K.

Check: `LAKE_END exit=0 errors=0`, sha256
`59291ccc137347d88010328ad11feca4452e0a0d2e2de33e33c4d1f7599ddad8` MATCH.
Controls (lake modules): `31/48 → 32/48`; `pN A s₁ s₂ → pN A s₁ 0` in `normal_form_iff`;
`‖c‖²/a² → ‖c‖²/a` in `J_smul`: all three rejected (exit 1).

## Qgeo/ChebFactor.lean

`import Mathlib` only. Paper: `main.tex`, proof of Theorem `thm:rangeD`, lines 639 to 647
(the multiplier `s_d(c) = (1 − T_d(c))/(d²(1 − c))`).

| Lean | Statement |
|---|---|
| `chebFactor` | the polynomial `s_d`, defined as `(1/d²)·((T_d − 1) /ₘ (X − 1))` |
| `cheb_factor` | degree `≤ d − 1`; `(1 − c)·s_d(c) = (1 − T_d(c))/d²`; `s_d(1) = 1`; `s_d ≥ 0` on `[−1, 1]`; `(1 − c)·s_d(c) ≤ 2/d²` on `[−1, 1]`, with equality at some point |
| `chebFactor_natDegree` | the degree is exactly `d − 1` |
| `chebFactor_eval_eq_zero_iff`, `chebFactor_zero_at_cos`, `chebFactor_zero_le_cos` | the zeros: `s_d(c) = 0` iff `c ≠ 1` and `T_d(c) = 1`; `cos(2π/d)` is a zero; every zero in `[−1, 1]` is `≤ cos(2π/d)` (`d ≥ 2`) |
| `p_ge_of_le_cos`, `eps_mul_p_ge` | `c ≤ cos(2π/d)` gives `1 − c ≥ 2 sin²(π/d)`, and with `ε = ρ²/(2 sin²(π/d))`, `ε(1 − c) ≥ ρ²` |
| `chebFactor_small_near_zeros` | for every `δ > 0` there is `η > 0`: `s_d(c) < η` on `[−1, 1]` forces `c ≤ cos(2π/d) + δ` |
| `chebFactor_core` | `|s_d(c) − 1| ≤ K(1 − c)` on `[−1, 1]` for some `K` |
| `chebFactor_shift_max` | `(s_d(c) + ε)(1 − c) ≤ 2/d² + 2ε` |
| `torus_cheb_profile` | with `c = (1 + cos x)(1 + cos y)/2 − 1`: `0 ≤ (1 − c)·s_d(c) ≤ 2/d²` for all `x, y`, equality at `(π/d, 0)` |

Meaning: the facts about the range factor that the minimum and maximum arguments of
Theorem `thm:rangeD` use. Not covered: that `s_d(c)·g` has range `d` (harmonic degree), the
family `g_ρ` itself, the limit `T/r`, so not Theorem `thm:rangeD`.

Check: `LAKE_END exit=0 errors=0`, sha256
`3a1039fe11d157e0981bf44bc7ee179bab35003d1f3b4fa075d7973ba4306860` MATCH.
Controls: `2/d² → 1/d²` in `chebFactor_mul_le` (rejected, `linarith failed`);
`s_d(1) = 1 → 2` (rejected, `unsolved goals`); `cos(2π/d) → cos(3π/d)` in
`chebFactor_zero_le_cos` (rejected, by a heartbeat timeout of the old proof, exit 1).

## Qgeo/SymEquality.lean

Imports `Qgeo.SymMain`. Paper: `app_kappa1.tex`, Corollary `appK:K2` (lines 368 to 373) in
reduced form, the gauge remark (line 375), Lemma `appK:B1` (lines 31 to 36) for the one
profile needed.

| Lean | Statement |
|---|---|
| `equality_iff` | for `A > 0` and `q ∈ 𝒬`: `(p̄/π)·J(q, p_A) = 31/48` if and only if `A = 1/2` and `q = q_{11/32} + c·p_{1/2}` for some `c ∈ ℂ` |
| `gauge_c_zero`, `gauge_unique` | if in addition `∫ p_{1/2}·q = 0` over the square, then `c = 0`, so `q = q_{11/32}` |
| `kernel` | `∂_z(e/p_{1/2}) = 0` on `(−π, π)² ∩ {p > 0}` for a range one `e` forces `e = c·p_{1/2}` |
| `nonvacuous` | `q_{11/32}` satisfies all hypotheses, and every `q_{11/32} + c·p_{1/2}` lies in `𝒬` with equality |

Meaning: the minimiser of the reduced range one problem is unique up to the stated gauge;
this is the "unique limiting profile" of the paper in reduced form. No finiteness or
integrability of `J` is assumed. Route: where the paper uses the vanishing cross term at a
minimiser, the Lean proof uses the parallelogram law in `[0, ∞]`; where the paper uses
Lemma B1 in general, the Lean proof evaluates at eight points (an 8 by 9 linear system of
rank 8). Not covered: Proposition `appK:R` and the normalisations that lead to the reduced
problem, the derivation of `∫ p q̃ = 0` from (R0), and `A = 0` (Lemma `appK:A0`). So this is
the equality case of the reduced inequality, not of Theorem K itself.

Check: `LAKE_END exit=0 errors=0`, sha256
`784ee846f376b1a7bbb6889216be7f3e35b3832708dbf96c4b94138fe8b8f4a6` MATCH.
Controls (lake modules): `31/48 → 30/48` and `q_{11/32} → q_{10/32}` in `equality_iff`:
both rejected (exit 1).

## Qgeo/PolyRigidity.lean

`import Mathlib` only. Paper: `app_unconditional.tex`, Lemma `appU:C2` (lines 77 to 83), with
`B_μ`, `N_μ` of (S5), line 31. `G` is a triple of real polynomials in two variables
(`MvPolynomial (Fin 2) ℝ`), `κ = x + iy`.

| Lean | Statement |
|---|---|
| `appU_C2` | `G ≠ 0`, `μ ≠ 0`, `G/|G| = N_μ` wherever `G ≠ 0`. Then `G = S·B_μ` as polynomials, with `S ≥ 0` everywhere and `S ≠ 0` |
| `appU_C2_pointwise` | the same as an identity of functions on `ℝ²` |
| `appU_C2_general` | the same without the hypothesis `μ ≠ 0` |
| `instance_B`, `instance_xsq`, `instance_xsq_S` | `G = B_μ` and `G = x²·B_μ` satisfy the hypotheses; for the second the lemma returns exactly `S = x²`, not constant |
| `muZero_instance` | the hypotheses can hold at `μ = 0` and the conclusion still holds |

Meaning: Lemma `appU:C2` is fully checked; nothing of this lemma stays on paper. The proof
differs from the paper's (no divisibility argument: `S = (G₁B₁ + G₂B₂)/4 − G₃` works
directly). Remark for the paper, not an error: the hypothesis `μ ≠ 0` is not needed for this
lemma (it is needed elsewhere, where `N_μ` must be a diffeomorphism). Not covered: the use of
the lemma inside Lemma `appU:structure`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`,
sha256 `2c1d0f320f745cba7fc3d59f8d8f4692f6b8ee2789fde0aa841594dc90d6fc52` MATCH.
Control (one file, two edits): `S ≥ 0 → S > 0` in `appU_C2_general` and `S = x² → x³` in
`instance_xsq_S`: each edited declaration rejected (exit 1).

## Qgeo/ThreeBand.lean

`import Mathlib` only. Paper: `main.tex`, Section `sec:three`, Theorem `thm:three`
(lines 349 to 371), with Lemma `lem:3char` (line 731). `H μ κ ρ kx ky` is the paper's
three by three matrix, `Hflat = H + m·1`, `cκ`, `ρ₁` as in line 357. "Sorted spectrum"
means real `E₁ ≤ E₂ ≤ E₃` with `charpoly = (X − E₁)(X − E₂)(X − E₃)`;
`exists_sorted_spectrum` shows every Hermitian three by three matrix has one.

| Lean | Statement |
|---|---|
| `middle_gap` | for `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁`, every `k`: `E₂ − E₁ ≥ ρ`, `E₃ − E₂ ≥ ρ`, `E₂ ≥ −m`, both gaps strictly larger than `ρ` unless `cos k_x = cos k_y = 1` |
| `spectrum_at_zero` | at `k = 0` the spectrum is `−ρ, 0, ρ` |
| `gap_isLeast` | `ρ` is the least value of `min(E₂ − E₁, E₃ − E₂)` over `k` |
| `flat_location` | for `Hflat`: `s₁ ≤ −ρ`, `0 ≤ s₂ ≤ ρ`, `ρ ≤ s₃` at every `k`, with `(−ρ, 0, ρ)` at `k = 0` |
| `flat_width` | on `|k_x|, |k_y| ≤ π`: `0 ≤ s₂ ≤ max(3μ/2, (21/5)/((κ − 1)μ))·ρ²` |

Meaning: of Theorem `thm:three`, part (a) "the middle band is isolated, its gap is `D = ρ`
exactly, attained at `k = 0` and nowhere else", and of part (d) the width bound
`w(ρ) ≤ C_w ρ²` with the paper's `C_w` (and that the lower indirect gap is at least `ρ`).
Not covered: the Chern number, `|W(ρ) − W₀| ≤ 2ρ` and `W₀ ≥ 4(κ + 1)μ`, parts (b) and (c)
(the limit `T/ρ²`), the limit `w(ρ)/ρ²`, the exact upper indirect gap. So this is not
Theorem `thm:three`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`,
sha256 `923b90cca49e725f6190d44c44c5810f8008ad388a623d7183989f40ba5e8184` MATCH.
Controls: `ρ ≤ E₂ − E₁ → 2ρ ≤ E₂ − E₁` in `middle_gap` (rejected, `linarith failed`);
`ρ² → ρ³` in `flat_width` (rejected, exit 1).

## Qgeo/CurvatureBound.lean (conditional on the listed paper inputs)

`import Mathlib` only. Paper: `main.tex`, Theorem `thm:V` (lines 338 to 339), proof lines
836 to 848. Stated on an abstract measure space: `μ` with total mass `4π²`, functions
`tr g`, `e_z`, `F`; `mean`, `sigmaSq` (relative variance of `F`) defined in the file.

| Lean | Statement |
|---|---|
| `one_add_sigmaSq` | `∫F = 2π` gives `1 + σ_F² = ∫F²` (the normalisation used in the proof) |
| `one_le_integral_sq` | `∫F² ≥ 1` (Cauchy Schwarz on area `4π²`) |
| `setIntegral_F_ge`, `disc_bound` | on a set `D` with `∫_D tr g = π`: `∫_D F ≥ π − 2πT`, and for `T ≤ 1/4` then `∫F² ≥ π/(4λ²)` |
| `thm_V_a` | hypotheses: area `4π²`; `F = tr g − 4e_z`, `e_z ≥ 0`, `∫F = 2π`, `T = (2/π)∫e_z`; integrability; and a set `D` of measure `πλ²` with `∫_D tr g = π` and `c_N λ² ≤ T`, `c_N > 0`. Conclusion: `T(1 + σ_F²) ≥ c'_N = min(1/4, πc_N/4) > 0` |
| `thm_V_b` | `liminf λ_j²A_j ≥ 4π/3` and `liminf T_j/λ_j² ≥ 1/(2π)` give `liminf T_jA_j ≥ 2/3` (in `EReal`) |
| `witness_a`, `witness_b` | explicit instances satisfying all hypotheses of `thm_V_a` and of `thm_V_b` together |
| `sanity_whole`, `sanity_disc` | two checks of the definitions on a one point space |

Allowed wording: "Theorem V (a) is Lean checked conditional on the existence of the disc of
Lemma `lem:lambdapi` and on Theorem R (`T ≥ c_N λ²`); Theorem V (b) is Lean checked
conditional on the two liminf inputs (lower semicontinuity at the bubble, and Theorem S)."
Not allowed: "Theorem V is proved in Lean". The geometric content (that `tr g`, `e_z`, `F`
of a band satisfy the relations, the disc, Theorem R, Theorem S) is hypothesis here.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `4ec0014a7ee726cd8e9b9afd0e2961d6435133b2777d0b062002a9f288d9a68e` MATCH.
Control (one file, two edits, a real compilation): `c'_N = min(1/4, ·) → min(1/2, ·)`
(`thm_V_a` rejected, by a `whnf` heartbeat timeout of the old proof and not by a type
mismatch) and `2/3 → 3/4` in `thm_V_b` (rejected, type mismatch).

## Qgeo/BoxSharp.lean

Imports `Qgeo.Bernstein`. Paper: `main.tex` line 223, "For the square box of range `d`,
`a* = d²/2`". `BERNSTEIN_STATUS.md` lists as not in Lean: "`a*(box_d) ≥ d²/2` in two
variables: `boxExtremal_spec` does not prove that the extremal function has Fourier support
in the box". This file closes that item.

| Lean | Statement |
|---|---|
| `boxExtremal_box_support` | `boxExtremal d` is a real part of a trigonometric sum with frequencies in `[−d, d]²`, in the form `Qgeo.Bernstein` uses |
| `boxCurvatures d` | the set of `a` such that some `f` with box `d` support, `0 ≤ f ≤ 1`, a zero, has Hessian `a·I` at that zero |
| `boxCurvatures_isGreatest` | `IsGreatest (boxCurvatures d) (d²/2)` |

Meaning: `a*(box_d) = d²/2` as a maximum over the admissible class, both directions, for
every `d`. `BERNSTEIN_STATUS.md` was not edited (it belongs to the other session's files);
its "not covered" line for this item is now out of date.

Check: `LAKE_END exit=0 errors=0`, sha256
`2c2139115e66c4f1b34bdd1a8b4b59b8264c92aea50ba421507921d175d6408f` MATCH.
Control (lake module): `d²/2 → d²/3` in `boxCurvatures_isGreatest`: rejected (exit 1).

## Qgeo/FprimeConst.lean

`import Mathlib` only. Paper: `main.tex`, appendix `app:Fprime` (lines 852 to 873):
Lemma `lem:Q1` and the constants of the proof of Theorem `thm:Fprime`.

| Lean | Statement |
|---|---|
| `lemma_Q1` | Lemma `lem:Q1` in full, for a symmetric operator `M` on a complex inner product space with `0 ≤ M ≤ W`, `Mψ = 0`, `M ≥ D(1 − |ψ⟩⟨ψ|)` as quadratic forms, `(â, b̂)` orthonormal: for `δ² ≤ 1/2`, (i) `t' ≥ 3/4 → v ≤ 6Wδ²`, (ii) `t' ≤ 1/4 → v ≥ D/4 − 10Wδ²`; (iii) `|v| ≤ W` |
| `vdiff_shift` | Step 1: `v` does not change when `H` is shifted by `E₁·1` |
| `step4` | from the display `(D/8)(1 − 5216C_QT) ≤ 2728C_QWT + d²Wρ²/4`, `T ≤ 1/(2·10⁴C_Q)` and `ρ² ≤ 9T/c_N`: `D/W ≤ (43648C_Q + 36d²/c_N)T` |
| `steps3_4_chain` | the elementary pieces of Steps 3 and 4 chained: from the averaged inputs (hypotheses) to `D/W ≤ (43648C_Q + 36d²/c_N)T` |
| `Fprime_constant` | if Steps 1 to 4 give `r ≤ (43648C_Q + 36d²/c_N)T` for `T ≤ δ'`, then `T ≥ c·r` with `c = min(δ_Q, 1/(2·10⁴C_Q), 1/(43648C_Q + 36d²/c_N))` |
| `embedded_case`, `large_T`, `rho_sq_bound` | the case `3.2λ ≥ π` (line 854), the opening (line 863), `ρ² ≤ 9T/c_N` from Theorem R |
| numerical facts | each number of the referee list at line 873: `4/53`, `1225/1481 > 0.82`, `16384/π < 5216`, `32/π < 11`, `64.75 < 65`, `55 + 2608 + 65 = 2728`, `16·2728 = 43648`, and the thresholds of Step 2 |
| `good_point`, `tL_inner`, `tL_outer`, `density_bound`, `arc_bound`, `beta1_bound`, `mean_delta_bound`, `step3_left`, `step3_right`, `step3_assembly` | the elementary steps, each with its analytic input as hypothesis |

Meaning: Lemma `lem:Q1` is fully checked. For the proof of Theorem F′, every constant and
every elementary inequality is checked; the analytic inputs are hypotheses: the mean value
inequality and `|Δu| ≤ d²W`, the averaging over `B`, Chebyshev's inequality and the arc
geometry, (Q), Theorem R, and the two projector inequalities of Step 2. So this is not
Theorem F′. Remark for the paper, not an error: at line 854 the case `3.2λ ≥ π` needs
`c ≤ c_N(π/3.2)²`, which holds for `d ≥ 1` but is not written out.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(357 s), sha256 `6cf99db3ee3982f6978f6053c3166f61a1513d0533d371c87edff0896328e4de` MATCH.
Control (one file, two edits): `6W → 5W` in `lemma_Q1` (rejected, type mismatch at its
last line) and `43648 → 43647` in `step4` (rejected; `steps3_4_chain`, which uses it,
fails too).

## Qgeo/Densities.lean

`import Mathlib` only. Paper: `main.tex` lines 115 to 121 (the densities of a band) and
`app_unconditional.tex` (S2). The Wirtinger derivatives of `ψ` at a point are given vectors
`ψx, ψy` in a complex inner product space, `Q = 1 − |ψ⟩⟨ψ|`.

| Lean | Statement |
|---|---|
| `trg_eq_two_mul`, `F_eq_two_mul` | `tr g = 2(e_z + e_z̄)`, `F = 2(e_z̄ − e_z)` for unit `ψ` |
| `trg_sub_F`, `trg_add_F`, `abs_F_le_trg` | `tr g − F = 4e_z`, `tr g + F = 4e_z̄`, `|F| ≤ tr g` |
| `n_mem_sphere`, `stereo_n` | the stereographic map: `n(w)` is a unit vector and `(n₁ + in₂)/(1 + n₃) = w` |
| `gradSq_eq`, `half_gradSq_eq` | for a differentiable `w(x, y)`: `|∇n|² = 8(|∂_z w|² + |∂_z̄ w|²)/(1 + |w|²)²` and (S2) `½|∇n|² = 𝒥 + 4πe` |
| `Jd_eq_neg_triple` | orientation: `𝒥 = −n·(∂ₓn × ∂ᵧn)` |
| `trg_psi2`, `F_psi2`, `ed_psi2`, `ez_psi2`, `ezb_psi2` | the two band link, for `ψ = (1, w)/√(1 + |w|²)` with honest derivatives: `tr g = |∇n|²/4`, `F = 𝒥/2`, `e = (2/π)e_z` |

Meaning: the pointwise dictionary between the band quantities (`tr g`, `F`, `e_z`) and the
map quantities (`|∇n|²`, `𝒥`, `e`) for `N = 2`, with the paper's signs and factors. Not
covered: anything integrated (the Chern number, `T`), and `N > 2`.

Check: `LAKE_END exit=0 errors=0`, sha256
`2107557862f4f1a220edc70991e8aae107b6a5d3b9954d3f44b28b6a68dcc042` MATCH.
Controls: sign of `F` flipped in `F_eq_two_mul` (rejected, `unsolved goals`); `4π → 2π` in
`half_gradSq_eq` (rejected); `/4 → /2` in `trg_psi2` (rejected, type mismatch).

## Qgeo/SymA0Div.lean

Imports `Qgeo.SymA0Value`. Paper: `app_kappa1.tex`, Lemma `appK:A0`, Step 2 (lines 249 to
259). `k₁ = (π, π)`, `p⁽⁰⁾ = pA 0`.

| Lean | Statement |
|---|---|
| `J_A0_top_of_ne` | `q` of range one with `q(k₁) ≠ 0`: `J(q, p⁽⁰⁾) = ∞` |
| `J_A0_top_of_dzb` | `q` of range one with `q(k₁) = 0`, `∂_z̄ q(k₁) ≠ 0`: `J(q, p⁽⁰⁾) = ∞` |
| `A0_vanish` | `J(q, p⁽⁰⁾) < ∞` forces `q(k₁) = 0` and `∂_z̄ q(k₁) = 0` |
| `bound_A0_dz` | for `q ∈ 𝒬` with `∂_z q(k₁) = 0`: `(p̄/π)·J(q, p⁽⁰⁾) ≥ 1` |
| `reduced_bound_dz` | `reduced_bound` with its clause weakened to `A = 0 → ∂_z q(k₁) = 0` |
| `not_forall_bound_A0_one` | the remaining hypothesis cannot be dropped: `q_{1/6}` has value `5/9 < 1` and `∂_z q_{1/6}(k₁) = −2/3` |
| `dvEx1_top`, `dvEx2_top`, `dvEx2_bound`, `dvEx2_not_old`, `dv_half_*` | instances for each statement; `dvEx2` satisfies `bound_A0_dz` but not the hypotheses of the old `bound_A0` |

Meaning: of Step 2 of Lemma `appK:A0`, the two divergence cases are now checked. What stays
on paper of that step is only the subcase `q̃(k₁) = 0`, `β₁ = 0`, `α₁ ≠ 0` (the contour
argument with the sequence of maps), which is exactly the hypothesis `∂_z q(k₁) = 0`.
Step 1 of the lemma also stays on paper. The exact splitting of the numerator near `k₁`
was found with a sympy script and is checked in Lean by `linear_combination`; the script is
not part of the proof.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `5e0f537d96a40da0972c760c74973a920d8c701abffda84174982a2247f21b00` MATCH.
Control (one lake module, two edits, a real compilation): hypothesis `q(π, π) ≠ 0` replaced
by `q(π, 0) ≠ 0` in `J_A0_top_of_ne` (rejected at its proof), hypothesis `∂_z q(k₁) = 0`
replaced by `∂_z̄ q(k₁) = 0` in `bound_A0_dz` (rejected at its proof; that statement is
false by `q_{1/6}`).

## Qgeo/TheoremKChain.lean (conditional on the listed paper inputs)

Imports `Qgeo.NormalForm`, `Qgeo.SymEquality`, `Qgeo.SymA0Div`. Paper: `app_kappa1.tex`,
Proposition `appK:R` (lines 57 to 91), Steps 2 to 5, and the combination with the reduced
bound.

| Lean | Statement |
|---|---|
| `Hyp` | the hypotheses of Part A, one field per display of the paper: positivity of `r_j, M_j, λ_j, ρ_j, S₀, a`, `μ' ≠ 0`, `J > 0`; display (appK:22) (three limits); `q_j(c_j) → q(k₀)` and the same for `∂_z`, `∂_z̄`; Lemma `appK:U2` (`M_j/λ_j² → a/(2S₀|μ|²)`, `|h_j(c_j)|/M_j → S₀`, `λ_j → 0`); `r_j ≤ |h_j(c_j)|`; Lemma `appK:LB` (`liminf T_j/ρ_j² ≥ J/2π`); `T_j/r_j → 𝓛` |
| `reduction` | from `Hyp`: (R2) `∂_z q(k₀) ≠ 0`, `∂_z̄ q(k₀) = 0`, `q(k₀) = 0`; (R3) eventually `r_j ≤ (ρ_j²ℓ²/(2a))(1 + ε)` for every `ε > 0`; (R4) `J < ∞` and `(a/(πℓ²))J ≤ 𝓛` |
| `theoremK` | `f` real of range one, `f ≥ 0`, `max f = 1`, `f(0) = 0`, `Hess f(0) = aI`; `q` of range one; `Hyp` with `q(0)`, `∂_z q(0)`, `∂_z̄ q(0)`, `J(q, f)`; and the clause of `reduced_bound_original`. Then `31/48 ≤ 𝓛` |
| `theoremK_dz` | the same with the weaker clause `f = a·p⁽⁰⁾ → ∂_z q(π, π) = 0` |
| `witnessA`, `witnessA_tight` | sequences satisfying all of `Hyp`, with equality in (R3), Lemma LB and (R4) |
| `instanceB`, `theoremK_instance` | all hypotheses of `theoremK` hold together for `f = p_{1/2}/2`, `q = q_{11/32}`, with `𝓛 = 31/48`: the bound is attained by the instance |
| `instanceB0`, `theoremK_dz_instance_deg` | the degenerate branch is not empty: `f = p⁽⁰⁾/2`, `q = q_{1/2}`, `𝓛 = 1` |

Allowed wording: "The range one bound `liminf T/r ≥ 31/48` (Theorem K) is Lean checked
conditional on: Lemma `appK:U2` (the bubble datum, that is Proposition `appU:precise` and
Corollary `appU:U2`), display (appK:22), the `C¹` convergence `q_j → q` with `c_j → k₀`,
Lemma `appK:LB` (including `J > 0`), the translation of `k₀` to the origin, and the contour
subcase of Step 2 of Lemma `appK:A0`." Not allowed: "Theorem K is proved in Lean". The
sequences in the instances are abstract sequences attached to the pair `(q, f)`, not the
sequences of a family of bands; that such band sequences satisfy `Hyp` is the content of
the paper results listed. Step 1 of Proposition `appK:R` (subsequence, frame, gauge) is
not in Lean. Hypothesis audit by the writer: every field of `Hyp` is used; the paper's
`|h_j(c_j)| ≤ M_j` is not needed.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `c6eee89ad47f7af3160faa1a8cac560dd1dd778f8e0eef462ccd4168039277a1` MATCH.
Control (one lake module, two edits, a real compilation): `2a → 3a` in (R3) of `reduction`
(rejected at its proof) and `31/48 → 32/48` in `theoremK_dz` (rejected at its proof).

## Qgeo/FamilyGap.lean

`import Mathlib` only. Paper: `main.tex`, Theorem `thm:family` (line 168) and Step 1 of its
proof (lines 613 to 615). `b = 11/32`, `p`, `q = q_b`, `ν = ρ²/2`,
`h_ρ = (ρ Re q, ρ Im q, p − ν)` in Euclidean `ℝ³`.

| Lean | Statement |
|---|---|
| `p_eq_half`, `p_extrema`, `p_eq_zero_iff_lattice` | `p = 2(1 − cos²(x/2)cos²(y/2))`, `min p = 0`, `max p = 2`, zeros exactly on `2πℤ²` |
| `q_eq_zero_iff` | `q = 0` iff `sin x = sin y = 0` |
| `gap_identity` | `|h|² − ν² = ρ²(|q|² − p) + p²` |
| `K_bound`, `K_sharp`, `K_equality` | `|q|² − p ≥ −(1/2)p²` everywhere, and `1/2` is the least constant (equality at `(π, 0)`, `(0, π)`, `(π, π)`) |
| `min_norm_h` | for `0 < ρ`, `ρ² ≤ 2`: `min|h_ρ| = ρ²/2`, attained at the origin |
| `max_norm_h` | the maximum is attained and `2 − ρ²/2 ≤ max|h_ρ| ≤ 2 + ρ⁴/16` |
| `r_bounds` | `r(ρ) = (ρ²/2)/max|h_ρ|` and `|r − ρ²/4| ≤ (ρ²/4)(ρ²/2)` |

Meaning: Step 1 of the proof of Theorem `thm:family` with explicit constants. The paper
says "there is `K`" and "for small `ρ`"; here `K = 1/2` (sharp) and the statement holds for
all `ρ² ≤ 2`. The proof of `K_bound` is an exact certificate in `a = cos²(x/2)`,
`c = cos²(y/2)`. Not covered: the Chern number, the core and outer estimates of Steps 2
to 4, `T/r → 31/48`, continuity of `r` in `ρ`, Proposition `prop:J`. So this is not
Theorem `thm:family`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(247 s), sha256 `2942c0bc08b0e6dfedc5e0df3ac33514c16b967c024a5486b31f71a1ed0cbc3a` MATCH.
Control (one file, two edits): `K = 1/2 → 1/4` (`K_bound` rejected, `linarith failed`)
and `ρ²/2 → ρ²/3` in `min_norm_h` (rejected, type mismatch).

## Qgeo/RangeDFamily.lean

Imports `Qgeo.Bernstein`, `Qgeo.BoxSharp`, `Qgeo.ChebFactor`, `Qgeo.FamilyGap`. Paper:
`main.tex`, proof of Theorem `thm:rangeD` (lines 636 to 648). The family is
`H d ρ = (s_d(c) + ε)·h_ρ` with `c = 2cos²(k_x/2)cos²(k_y/2) − 1`,
`ε = ρ²/(2 sin²(π/d))` (for `d = 1` Lean's `x/0 = 0` gives `ε = 0`, the paper's
"multiplier 1").

| Lean | Statement |
|---|---|
| `H_range` | for `d ≥ 1`, every `ρ`: each component of `H d ρ` has Fourier support in `[−d, d]²` |
| `norm_H_origin` | `|H(0)| = (1 + ε)ρ²/2` |
| `min_H` | for every `d ≥ 1` there is `ρ₀ ∈ (0, 1]` such that for `0 < ρ ≤ ρ₀` the minimum of `|H|` is exactly `(1 + ε)ρ²/2`, and `|H|` is strictly larger wherever `p ≠ 0` |
| `min_H_two` | for `d = 2` this holds for all `0 < ρ ≤ 1/4` (explicit `ρ₀`) |
| `max_H`, `max_H_tendsto`, `Hmax_isGreatest` | the maximum is attained, `|max|H| − 2/d²| ≤ Cρ` for `0 < ρ ≤ 1`, so `max|H| → 2/d²` as `ρ → 0⁺` |
| `ratio_tendsto` | `r(ρ)/(ρ²d²/4) → 1` as `ρ → 0⁺` |
| `norm_g_ge_lin` | `|h_ρ| ≥ ν + (3/16)p` for `ρ² ≤ 1` (a global bound that replaces the paper's local expansion in the core) |

Meaning: items 2, 3 and the first half of item 4 of the proof of Theorem `thm:rangeD`, and
the sentence "`h` has range `d`", for every `d ≥ 1`. The writer checked the three points
where the paper's argument is terse (order of `η` and `ρ`, the bound near the zeros of
`s_d`, uniformity of `|g_ρ| = p + O(ρ)`) and found no gap. Not covered: item 1
(`T/ρ² → 31/192`, which needs the Chern number and Proposition `prop:J`), hence not
`T/r → 31/(48d²)` and not Theorem `thm:rangeD`. For general `d` the threshold `ρ₀` is
existential.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `78ee6ffb158dc8bc8a0f53e1286b647120a6296f61e9fc5801e38bd7c3d2f30b` MATCH.
Control (one lake module, three edits, a real compilation): `ρ²/2 → ρ²/3` in `min_H`,
`2/d² → 3/d²` in `max_H`, limit `1 → 2` in `ratio_tendsto`: each edited declaration
rejected at its proof.

## Qgeo/FamilyValues.lean

Imports `Qgeo.FamilyGap`, `Qgeo.RangeDFamily`. Paper: `main.tex`, Theorem `thm:family`
(line 168, "`r_h(ρ)` is continuous in `ρ` and takes every small value"; proof line 615),
and the same fact for the range `d` family of Theorem `thm:rangeD`.

| Lean | Statement |
|---|---|
| `continuous_hmax`, `continuous_hmin`, `continuous_r` | for the range one family, `max|h_ρ|`, `min|h_ρ|` and `r(ρ)` are continuous in `ρ` on all of `ℝ` |
| `r_tendsto_zero` | `r(ρ) → 0` as `ρ → 0⁺` |
| `r_every_small_value` | every `x ∈ (0, 7/16]` equals `r(ρ)` for some `ρ ∈ (0, √2]`; that member has `min|h_ρ| = ρ²/2`, vanishes nowhere, and has Fourier support in `[−1, 1]²` |
| `r_small_rho` | for every `ρ₁ > 0`, every `x ∈ (0, r(ρ₁)]` is `r(ρ)` with `ρ ≤ ρ₁` |
| `h_two_pi_zero`, `r_two` | at `ρ = 2` the family vanishes at `(π, 0)`: it leaves the class there |
| `continuous_Hmax`, `continuous_Hmin`, `continuousOn_rD`, `rD_tendsto_zero` | the same continuity facts for the range `d` family, `d ≥ 1` |
| `rangeD_every_small_value` | for every `d ≥ 1` there are `ρ₀ > 0`, `r₀ > 0` such that every `x ∈ (0, r₀]` is `r_d(ρ)` for some `ρ ∈ (0, ρ₀]`, with the exact minimum, nowhere vanishing, Fourier support in `[−d, d]²` |
| `one_eighth_attained`, `two_one_hundredth_attained` | explicit values attained (`1/8` at range one; `1/100` at `d = 2` with `ρ ≤ 1/4`) |

Meaning: the clause "continuous in `ρ` and takes every small value" of Theorem `thm:family`
is checked, with the explicit interval `(0, 7/16]`, and the analogue for the range `d`
family. Membership in the class of `κ⁺` is covered only as "nowhere vanishing" and
"range `d`"; `|deg n| = 1` and `T/r` stay on paper. The header of `Qgeo/FamilyGap.lean`
still lists the continuity of `r` as on paper; that sentence is out of date.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `a1ad217eb332e4cbf01eb38db2bf811924ebf36bcc23b52fc09b3b434b9d06e4` MATCH.
Control (one lake module, two edits, a real compilation): `r(ρ) = x → r(ρ) = −x` in
`r_every_small_value` and `r(2) = 0 → r(2) = 1`: each rejected at its proof.

## Qgeo/TwoBand.lean

`import Mathlib` only. Paper: `main.tex` lines 100 to 128 and 256 (the two band model
`H = h₀·1 + h·σ`, its gap `D`, width `W`, and `r_h = min|h|/max|h|`).

| Lean | Statement |
|---|---|
| `H_isHermitian`, `H_sub_sq` | `H` is Hermitian and `(H − h₀)² = |h|²·1` |
| `mem_spectrum_H_iff`, `spectrum_H`, `hasEigenvalue_H_iff`, `det_eq_zero_iff` | the spectrum of `H` is exactly `{h₀ + |h|, h₀ − |h|}` |
| `Pplus_spec`, `Pminus_spec`, `Pplus_add_Pminus`, `Pplus_mul_Pminus` | `(1 ± n·σ)/2` are idempotent, Hermitian, of trace one, eigenprojectors, complementary |
| `directGap_le`, `le_width`, `gap_ratio_le`, `paper_gap_ratio` | for every `h₀(k)`: `D ≤ 2 min|h|`, `W ≥ 2 max|h|`, `D/W ≤ r_h` (with the paper's `D = min_k(E₊ − E₋)`, `W = max E₊ − min E₋`) |
| `h0_zero_exact` | for `h₀ = 0`: `D = 2 min|h|`, `W = 2 max|h|` exactly |

Meaning: the dictionary between the two band Hamiltonian and the vector `h`, and the
sentence "in general `r ≤ r_h`, with equality for `h₀ = 0`". Not covered: that the range of
`P₊` is the whole eigenspace is given only through the listed properties.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(249 s), sha256 `53f0c3104c4e9f317b3c5ff93b3fb14135d736036f6326251bff9aa02635f9a2` MATCH.
Control (one file, two edits): eigenvalue `h₀ − |h| → h₀ − 2|h|` in `mem_spectrum_H_iff`
(rejected, `unsolved goals`) and `D ≤ 2·lo → D ≤ lo` in `directGap_le` (rejected, type
mismatch).

## Qgeo/KyFan.lean

`import Mathlib` only. Paper: `main.tex`, proof of Lemma `lem:G`, Step 1 (lines 812 to 815):
"By Ky Fan's maximum principle, `tr(Π₁(x)H(k)) ≥ S₁(k)` and `tr(Π_m(x)H(k)) ≥ S_m(k)`, with
equality at `k = x`". Mathlib has no such statement. Eigenvalues in increasing order are
`eigAsc` (Mathlib's sorted eigenvalues reversed), `S_m` the sum of the `m` smallest.

| Lean | Statement |
|---|---|
| `scalar_kyFan` | `μ` increasing, `0 ≤ dᵢ ≤ 1`, `Σdᵢ = m`: `Σ_{i<m} μᵢ ≤ Σ μᵢdᵢ` |
| `kyFan`, `kyFan_matrix` | for a self adjoint `T` on a finite dimensional complex inner product space (a Hermitian matrix) and every orthogonal projector `P` of rank `m` (`P² = P`, `P` symmetric, `tr P = m`): `S_m ≤ Re tr(PT)` |
| `im_trace_comp` | `tr(PT)` is real |
| `kyFan_eq`, `kyFan_matrix_eq`, `spectral_choice_exists` | equality for the projector onto any orthonormal eigenvectors of `E₁, …, E_m` (every choice when eigenvalues repeat), and such vectors exist |
| `rayleigh`, `kyFan_top` | the cases `m = 1` and `m = N` |
| `family_touch`, `family_combination` | for a family `H(k)` over any index type: the two inequalities of the paper for all `k`, equality at `k = x`, and the combination with `c₁, c_m ≥ 0` |
| `instance_3x3`, `degenerate_instance`, `family_instance` | explicit instances (strict and equality cases, a repeated eigenvalue, a family) |

Meaning: the Ky Fan input of Step 1 of Lemma `lem:G` is fully checked. Wording remark for
the paper: the form used is the minimum form (`tr(ΠH) ≥ S_m`), the text says "maximum
principle". Not covered: the rest of Step 1 (the Laplacian bound, the minimum principle).

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(192 s), sha256 `7756da84e645f614be56919427b7a047f514c15464948764694646351a52f21c` MATCH.
Control (one file, two edits): hypothesis `dᵢ ≤ 1 → dᵢ ≤ 2` in `scalar_kyFan` (rejected)
and `tr = 4 → 5` in `instance_3x3` (rejected).

## Qgeo/LemmaGAlgebra.lean (Step 1 of the lemma is a hypothesis)

`import Mathlib` only. Paper: `main.tex`, Lemma `lem:G` (lines 799 to 830). Eigen data is
`SortedEigen H`: a unitary `U`, increasing real `E`, `H U = U diag(E)`; Lean index `j` is
the paper's band `j + 1`. `a_m` is the genuine positive part
`⟨e, cfc (max · 0) (H − E_m) e⟩`, and `am_eq` identifies it with `Σ_{i>m}(E_i − E_m)|c_i|²`.

| Lean | Statement |
|---|---|
| `step2_identity`, `step2_lower`, `step2_phi` | Step 2: `g_e − E₁ = (E₂ − E₁)(1 − t) + Σ_{i≥2}(E_i − E₂)|c_i|² ≥ (E₂ − E₁)(1 − t)` and `φ ≤ −(1 − θ − t)(E₂ − E₁) + θw_m` |
| `step3` | Step 3: `−φ ≤ (E₂ − E₁)(1 − t − θ) + (1 − t)w_m + a_m` |
| `step4`, `lemG`, `lemG_m2` | Step 4 and the lemma: from the Step 1 inequality (hypothesis) and `τ₁ ≤ 1 − θ ≤ τ₂`, `(τ₂ − τ₁)D ≤ θw_m(c) + max_∂[(1 − t)w_m + a_m] + d²Wρ²/2`, with `D` the smallest `E₂ − E₁` on `{c} ∪ ∂D_ρ(c₀)`; the `m = 2` corollary including `τ₂ = 1` |
| `phi_eq_KyFan`, `c1_nonneg`, `c1_add` | `φ = c₁S₁ + c_mS_m − g_e`, `c₁ ≥ 0`, `c₁ + m c_m = 1` |
| `pencil_spectral`, `pencil_affine`, `tau1_mid`, `tau2_mid`, `D_mid` | the three by three pencil of line 830: eigenvalues `−s, 0, s`, `s = √(|q|² + ρ²)`; for the middle band with `e = e₂`: `t = |q|²/(|q|² + ρ²)`, `D = ρ` |
| `remark830_lhs`, `remark830_rhs` | for `R ≥ ρ > 0` the left side is `ρR²/(R² + ρ²) > 0` and the right side analogue is `0` |
| `remark830_literal` | with the literal `a₂` the right side is `ρ²/(2√(R² + ρ²)) > 0`, still smaller than the left side |
| `analog_step1_fails`, `analog_step2_fails`, `analog_step3_holds`, `analogS_step1_holds`, `analogS_steps23_incompatible` | which steps survive for the middle band |

Meaning: Steps 2 to 4 of Lemma `lem:G` are checked for genuine Hermitian matrices; Step 1
(Ky Fan, `‖ΔH‖ ≤ d²W`, the minimum principle) enters as one hypothesis. So the lemma is
checked conditional on Step 1. Existence of a `SortedEigen` for every Hermitian matrix is
not proved in this file.

Remarks for the paper (Lean backed, none changes a result):
1. Line 830, "the analogue of the right side vanishes": true when the band index is
   shifted with the band (`m = 3`, so `w = 0` and `a₃ = 0`) and `d²W` is read as the bound
   on `ΔH`, which is `0` for this pencil. With the literal `a₂` the right side is positive
   (`remark830_literal`); the inequality still fails. The remark needs `ρ > 0`, and `ρ` is
   used both for the matrix entry and for the radius.
2. Line 830, "extremality enters only in Step 2": lowest-ness is also used in the identity
   of line 810 (the Ky Fan coefficients are nonnegative only for the lowest band).
3. Line 827, `m = 2`: the limit `θ → 0` for `τ₂ = 1` is not needed, one `θ` works.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(327 s), sha256 `c82a61f21bf84753fddb5034d8244276febfd5d20b7ed99db9017a9a0f247e06` MATCH.
Control (one file, two edits): `1 − t − θ → 1 − t − 2θ` in `step3` (rejected, and `step4`
after it) and `R² + ρ² → R² + 2ρ²` in `remark830_lhs` (rejected).

## Qgeo/SelectionS.lean (conditional: the Claim of Steps 2 and 3 is a hypothesis)

`import Mathlib` only. Paper: `app_rigidity.tex`, proof of Theorem S (lines 438 to 503):
Step 1 (projection data and the Möbius form), the Selection paragraph (lines 469 to 473),
the Beta fact (line 475), Step 4 (lines 495 to 501) and the conclusion (line 503).
`Π*` is `span{u¹, u²}` with Mathlib's `starProjection`; `kbar0` is the paper's `κ̄₀`.

| Lean | Statement |
|---|---|
| `step1` | for orthonormal `â, b̂` and a projection datum (`u¹, u²` orthonormal, (g1), (g2), (g3)): `⟨u², â + κ̄b̂⟩ = (κ̄ − κ̄₀)⟨u², b̂⟩`, `B ≠ 0`, the ratio equals `A + B/(κ̄ − κ̄₀)` for `κ̄ ≠ κ̄₀`, and `1 + |w_bg|² = |pe|²/|⟨u², e⟩|²` |
| `step4_decomp`, `step4_cases`, `step4_chat` | `e = x_a â + x_b b̂ + v_⊥`, the trichotomy, and `ĉ = v_⊥/|v_⊥|` |
| `case1`, `case2`, `case3` | the three data of Step 4 with their `κ̄₀`, `A`, `B`, `⟨u², e⟩`, `|pe|²` and `Θ` (`1`; `|x_b − t̄x_a|⁴/(|x_a|² + |x_b|²)`; `|x_b − t̄x_c|⁴/(2|x_b|² + x_c²)`) |
| `case2_unbounded`, `case3_unbounded` | in Cases 2 and 3, `Θ` exceeds every bound for `|t|` large |
| `theta_le_one_of_bg_b` | for `e = x b̂`, `|x| = 1`, every datum has `Θ ≤ 1` (so Case 1 gives exactly `1/(2π)`) |
| `selection` | from the mean bound `∫ T(n_Π) dμ ≤ (N − 1)T` (hypothesis), a null exceptional set, `μ(G_ε) > 0`, `η ∈ (0, 1)`: some `Π ∈ G_ε` outside the null set has `T(n_Π) ≤ K T` and `I(Π) ≤ (1 + η)Ī`, with the paper's `K = 2(N − 1)(1 + η)/(η μ(G_ε))` |
| `beta_integrable`, `beta_integrable_N` | `x^{−3/2}·x(1 − x)^{N−3}` is integrable on `(0, 1)` |
| `conclusion` | if a real `ℓ` satisfies `ℓ ≥ Θ/(2π)` for every datum (the Claim, hypothesis), then `ℓ ≥ 1/(2π)`, `x_a = 0` and `v_⊥ = 0` |
| `final_line`, `final_line_sharp` | `liminf T/λ² ≥ 1/(2π)` and `liminf λ²Λ² ≥ 2` give `liminf TΛ² ≥ 1/π` (in `[0, ∞]`), with equality for constant sequences |
| `step1_instance`, `case2_instance`, `case3_instance`, `selection_instance`, `conclusion_instance` | the hypotheses hold together at explicit data |

Meaning: the finite dimensional algebra and the measure theoretic selection of the proof of
Theorem S are checked. Allowed wording: "the conclusion `ℓ ≥ 1/(2π)` and the last line are
checked conditional on the Claim (Steps 2 and 3), Lemma `appR:P` (the mean bound, the null
exceptional set, measurability of `Π ↦ T(n_Π)`) and Proposition `appR:bubble`(iv)". Those
three and the compactness arguments stay on paper. Theorem S itself is not checked in Lean.

Remarks for the paper: the Möbius identity of Step 1 needs `κ̄ ≠ κ̄₀` (the pole is implicit
in the text); the paper's `K` suffices as written; `η < 1` is not used in the selection.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(269 s), sha256 `4a7634b28b6d1057667ecba5b62ba120d5224c45d4b106b95fa15561c7126234` MATCH.
Control (one file, two edits): `1/(2π) ≤ ℓ → 1/π ≤ ℓ` in `conclusion` (rejected) and
`1/π → 2/π` in `final_line` (rejected).

## Qgeo/MinPrinciple.lean

`import Mathlib` only. Paper: `main.tex`, proof of Lemma `lem:G`, the minimum principle
paragraph (line 817) and its use in Step 1 (line 815). `ℝ²` is `ℂ` with its Euclidean
norm; `Δ` is Mathlib's Laplacian (`laplacian_eq_sum_second_partials` shows it is
`∂²/∂x² + ∂²/∂y²`).

| Lean | Statement |
|---|---|
| `deriv_deriv_nonneg_of_isLocalMin`, `laplacian_nonneg_of_isLocalMin` | second order necessary condition (not in Mathlib): a `C²` function has `ΔV(x) ≥ 0` at a local minimum, in any finite dimensional real inner product space |
| `laplacian_norm_sq_sub`, `laplacian_re_sq_im_sq` | `Δ|k − c₀|² = 4`, `Δ(ax² + by²) = 2a + 2b` |
| `min_principle_paper` | `u` continuous on the closed disc, and at every interior point touched from above by a `C²` function `v_x ≥ u`, `v_x(x) = u(x)`, `Δv_x ≤ 0` near `x`: the minimum over the closed disc is attained on the circle, and the two infima agree |
| `min_principle` | the same with `v_x` only `C²` at `x`, `v_x ≥ u` near `x`, `Δv_x(x) ≤ 0` at `x` alone |
| `step1_bound` | if `φ − (K/2)|k − c₀|²` is touched from above in that sense, then `φ(c) − (K/2)|c − c₀|² ≥ min_∂ φ − (K/2)ρ²` for every `c` in the open disc |
| `min_principle_paper_nonvacuous`, `step1_bound_nonvacuous` | instances with `u = −|x² − y²|` (not smooth, not constant) |
| `counterexample_without_superharmonic` | `Δv_x ≤ 0` cannot be dropped (`u = |k|²`) |

Meaning: the minimum principle of line 817 is fully checked; no gap was found in the
paper's argument. Not covered: the construction of `v_x` in Step 1 (Ky Fan is in
`Qgeo/KyFan.lean`; the bound `‖ΔH‖ ≤ d²W` and the assembly of Step 1 stay on paper).

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(197 s), sha256 `fb2f226fc75a1c77cc657c7b5083a060db7860382b2274eaf85d6c2163aa09e9` MATCH.
Control (one file, two edits): `Δ|k − c₀|² = 4 → 2` (rejected) and `Δv ≤ 0 → Δv ≤ 1` in
the touching hypothesis (rejected at its first use).

## Qgeo/SymKernel.lean

Imports `Qgeo.SymEquality`, `Qgeo.NormalForm`. Paper: `app_kappa1.tex`, Lemma `appK:B1`
(lines 31 to 36) in its general form, and the positivity clause of Lemma `appK:LB`
(line 43, proof line 46). `SymEquality.kernel` had only the instance `f = p_{1/2}`.
`IsTrigPoly q` means `q` is a finite sum `Σ_{R ∈ S} c_R e^{iR·k}`, `S ⊂ ℤ²` finite.

| Lean | Statement |
|---|---|
| `lemmaB1` | `f, q` trigonometric polynomials of any range, `f` may be complex: if `∂_z(q/f) = 0` on a nonempty open set where `f ≠ 0`, then `q = c f` |
| `lemmaB1_real`, `lemmaB1_pN` | the paper's form (`f` real), and `f = pN A s₁ s₂` for all parameters |
| `lemmaLB_pos`, `lemmaLB_pos_L2` | `f` real, `f ≥ 0`, `f ≢ 0`, `q ≢ 0` (or `∫|q|² = 1`), `∫ f q = 0`: `J(q, f) > 0` |
| `lemmaLB_pos_pN`, `lemmaLB_pos_pA` | the same for every nonnegative normal form and every `p_A`, `A ≥ 0` (including `A = 0`) |
| `lemmaB1_instance`, `lemmaLB_instance` | the hypotheses hold together (for LB: `f = p_A`, `q = q_{11/32}/‖q_{11/32}‖`, every `A ≥ 0`) |
| `gauge_needed`, `J_mul_self` | without `∫ f q = 0` the conclusion fails: `q = p_{1/2}/‖p_{1/2}‖` has `J = 0` |

Meaning: Lemma `appK:B1` is fully checked, with no exceptional `f` (realness of `f` is
not used). The positivity half of Lemma `appK:LB` is checked. The route differs from the
paper's (identity theorem on `ℝ²`, independence of characters, a leading term argument,
no complexification). Not covered: the liminf half of Lemma `appK:LB` and the gauge
construction (here `∫ f q = 0` and `q ≢ 0` are hypotheses).

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `68245c44ce61558b5bb8fdf974845bc6beb55b6b1c22997d94c403d0d1d7d281` MATCH.
Control (one lake module, two edits, a real compilation): `q = c f → q = c f + 1` in
`lemmaB1` (rejected) and `J = 0 → J = 1` in `gauge_needed` (rejected).

## Qgeo/ThreeBandWidth.lean

Imports `Qgeo.ThreeBand`. Paper: `main.tex`, Theorem `thm:three`, the eigenvalue clauses of
part (a) (line 363: `|W(ρ) − W₀| ≤ 2ρ`, `W₀ ≥ 4(κ + 1)μ`) and of part (d) (line 370:
direct gaps of `H' = H + m·1`, the limit of `w(ρ)/ρ²`, the two indirect gaps), with
`app_three_band.tex` lines 53 to 80. The three bands are the sorted roots of the
characteristic polynomial (`spec3`, existence from `ThreeBand.exists_sorted_spectrum`,
uniqueness `isSortedSpec_unique`); extrema over the torus are `sSup`/`sInf` of ranges over
`ℝ²` with attainment proved (`IsGreatest`/`IsLeast`).

| Lean | Statement |
|---|---|
| `width_shift` | for `μ > 0`, `κ > 1` and every `ρ ≥ 0`: `0 ≤ W(ρ) − W₀ ≤ 2ρ` |
| `thm_three_a_width` | for `0 < ρ ≤ ρ₁`: `max E₃`, `min E₁` attained at `ρ` and at `0`, `|W(ρ) − W₀| ≤ 2ρ`, `W₀ ≥ 4(κ + 1)μ` |
| `flat_same_direct_gaps` | `H'` and `H` have the same direct gaps at every `k` |
| `lower_indirect` | for every `ρ > 0`: `min s₂ = 0`, `max s₁ = −ρ` (both at `k = 0`), lower indirect gap `= ρ` |
| `upper_indirect` | for `0 < ρ ≤ ρ₁`: `min s₃ = ρ`, `max s₂` attained, `w = max s₂`, upper indirect gap `= ρ − w`, and `0 ≤ w < ρ` |
| `bstar_bounds` | `μ ≤ b* ≤ C_w ≤ max(3μ/2, 4.2/((κ − 1)μ))`, `b* = sup_{k≠0} 2m/D₀` |
| `width_two_sided`, `width_limit` | two sided bound on `w`, and `w(ρ)/ρ² → b*` as `ρ → 0⁺` |
| `nonvacuous`, `instance_check` | all hypotheses hold at `μ = 1`, `κ = 2`, `ρ = 1/4` |

Meaning: the eigenvalue clauses of parts (a) and (d) of Theorem `thm:three` are checked.
Three statements come out sharper than the text: `W(ρ) − W₀ ≥ 0` and the bound `≤ 2ρ` hold
for every `ρ ≥ 0`; the lower indirect gap is `ρ` for every `ρ > 0`; and `w(ρ) < ρ`
strictly on `0 < ρ ≤ ρ₁`, so the upper indirect gap is positive there. Not covered: the
Chern number, parts (b) and (c), "same eigenprojectors, `T`, `C`" in (d), attainment of
the extrema of `W` for `ρ > ρ₁`. The limit is one sided (`ρ → 0⁺`).

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `086c90c63e44d10ebaa956906693619f14e99b655d08275e8529d37827f6df02` MATCH.
Control (one lake module, two edits, a real compilation): `≤ 2ρ → ≤ ρ` in `width_shift`
(rejected) and `upper gap = ρ − w → ρ` in `upper_indirect` (rejected).

## Qgeo/ProjectorIneq.lean

Imports `Qgeo.FprimeConst`. Paper: `main.tex`, proof of Proposition F′, Step 2 (line 867)
and inequality (Q11) (lines 878 to 880). Any complex inner product space. `[v]` is the
rank one projector onto `v`; `‖[u] − [v]‖²_HS` is the closed form
`hsSq u v = 2 − 2|⟨u, v⟩|²/(‖u‖²‖v‖²)`, and `hsSq_eq_sum` shows it equals
`Σᵢ ‖([u] − [v])bᵢ‖²` over an orthonormal basis. `t_L = ⟨b̂, L b̂⟩` (`tL_eq_trace`).

| Lean | Statement |
|---|---|
| `Q11`, `Q11_sharp` | (Q11): `‖[u] − [v]‖ ≤ √2 |u − v|/|v|` for nonzero `u, v`; `√2` is attained |
| `step2_delta`, `step2_delta_sharp` | `2δ² ≤ ‖P − L‖²` for `P = [ψ]`, `L = [ℓ]`, `ℓ ∈ span(â, b̂)`, `δ` the out of plane part of `ψ`; attained |
| `step2_t`, `step2_t_strong`, `step2_t_sharp` | `|t − t_L| ≤ ‖P − L‖` as in the paper, and the sharp form `|t − t_L| ≤ ‖P − L‖/√2` (attained) |
| `step2_good_point` | for `‖P − L‖ < 1/16`: `δ² < 1/512`, `t_L ≤ 4/53 ⟹ t' < 1/4`, `t_L ≥ 1225/1481 ⟹ t' > 3/4`. This discharges the hypotheses of `FprimeConst.good_point` |
| `pointwise_Q1` | Lemma Q1 at a good point with no projector hypothesis left: `δ² ≤ ‖P − L‖²/2`, and bounds (i), (ii), (iii) of the lemma |
| `tL_line`, `line_ne_zero` | `t_L = |k|²/(s²λ² + |k|²)` for `L(k) = [sλâ + k b̂]` |
| `*_instance`, `pointwise_Q1_instance_C2` | the hypotheses hold together in `ℂ²` and `ℂ³` |

Meaning: the two projector inequalities of Step 2 and (Q11) are fully checked, so the
pointwise part of the proof of F′ (`FprimeConst.lean`) no longer has projector hypotheses.
Remark for the paper: the constant in `|t − t_L| ≤ ‖P − L‖` is not sharp, `1/√2` is. The
paper does not claim sharpness. Not covered: the analytic parts of Steps 1 and 3 (mean
value inequality, averaging, Chebyshev, (Q), Theorem R), as listed under `FprimeConst`.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM),
sha256 `c0a2a4cf3705fd415bbbd11053444ca023c9248096be3572fbee8d61180b505f` MATCH.
Control (one lake module, two edits, a real compilation): `√2` dropped in `Q11` (rejected)
and `1/√2 → 1/2` in `step2_t_strong` (rejected).

## Qgeo/ChartFormulas.lean

`import Mathlib` only. Paper: `main.tex`, Lemma `lem:Q0` (line 884, with the setting of
line 881) and the pointwise algebra of Lemma `lem:QA` (lines 895 and 899). The data at a
point are `ψ`, `e`, `∂ₓψ`, `∂ᵧψ` in a complex inner product space; `Y = ψ/s`, `y = Y − e`,
`t = |s|²`, `ψ_e = Pe/√t`, `a_e(∂_v) = i⟨ψ_e, ∂_vψ_e⟩`, and their derivatives are the
quotient and product rule expressions (`dY`, `dt`, `dpsiE`).

| Lean | Statement |
|---|---|
| `inner_e_y`, `one_add_norm_y_sq` | `y ⊥ e`, `1 + |y|² = 1/t` |
| `item1` | (1): `|∂_z y|² ≤ e_z/t²` |
| `item2_formula`, `item2_bound`, `item2_bound'` | (2): `q = −⟨e, Q∂_zψ⟩/(s̄s²)`, `t³|q|² ≤ (1 − t)e_z ≤ e_z` |
| `item3` | (3): `∂_z t = −t²(p̄ + q)` |
| `item4` | (4): `a_e(∂_v) = −t Im⟨y, ∂_v y⟩` |
| `item5` | (5): `dt ∧ a_e = −2t³(|p|² − |q|²) dx∧dy` |
| `d_theta_mul`, `QA_density` | the Leibniz rule `d(θ(t)a) = θ′ dt∧a + θ da`, and `F − (θ′ dt∧a_e + θF) = χF + 2θ′t³|p|² − 2θ′t³|q|²` |
| `hasDerivAt_Y`, `hasDerivAt_y`, `hasDerivAt_t`, `hasDerivAt_psiE`, `re_inner_deriv_of_unit`, `wirtinger_honest` | along differentiable curves the true derivatives are exactly `dY`, `dt`, `dpsiE`; `|ψ| = 1` forces `Re⟨ψ, ψ′⟩ = 0` |
| `family_check`, `instance_values_C2`, `nonvacuous_C2` | an explicit smooth family and explicit data in `ℂ²` (`t = 9/25`, `e_z = 2`, the bound of (2) attained, the wedge equal to `32/25`) |

Meaning: all five items of Lemma `lem:Q0` hold as printed, with the paper's constants,
signs and conjugates. Items (3), (4), (5) use `Re⟨ψ, ∂ψ⟩ = 0`, the differentiated
`|ψ| = 1`, which the paper uses without saying so. Not covered: `da_e = F dx∧dy` (line
881; in `QA_density` `F` is a free real number), Stokes, and the integrals of `lem:QA`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(251 s), sha256 `b7d1455e2d8f781de438fdd78eeb2bdef5a5a19e4eb4bddf8ce226c7935efc9f` MATCH.
Control (one file, two edits): `(1 − t)e_z → (1 − t)e_z/2` in `item2_bound` (rejected) and
the sign of (5) flipped in `item5` (rejected).

## Qgeo/AffinePencil.lean (the `C¹` unit section of the eigenline is a hypothesis)

`import Mathlib` only. Paper: `app_rigidity.tex`, Proposition `appR:D1` (extremal
eigenlines of affine pencils, lines 511 to 530). `V` is a finite dimensional complex inner
product space, `L(κ) = A + xB₁ + yB₂`. "Lowest eigenvalue" is the Rayleigh form
(`IsLowestEig`, shown equivalent to "an eigenvalue below every eigenvalue" by
`rayleigh_min`); "simple" means the eigenspace is at most one dimensional.

| Lean | Statement |
|---|---|
| `steps12_ez`, `steps12_ezb` | Steps 1 and 2: on a preconnected open `U` with a `C¹` unit eigenvector field `ψ` and `e_z ≡ 0`: `B†ψ = (∂_zE)ψ`, `∂_zE` is constant, `E` is affine on `U` (and the `e_z̄` version) |
| `psd_pencil_const` | Step 4: `M₀ + xM₁ + yM₂` positive semidefinite on all of `ℝ²` forces `M₁ = M₂ = 0` |
| `extremal_lowest_ez`, `extremal_lowest_ezb`, `extremal_highest_ez`, `extremal_highest_ezb` | the proposition: `A, B₁, B₂` self adjoint, `E(κ)` the lowest (highest) eigenvalue and simple for every `κ`, a `C¹` unit section `ψ` of the eigenline on a nonempty open `U` with `e_z ≡ 0` (or `e_z̄ ≡ 0`). Then `B₁ = b₁·1`, `B₂ = b₂·1` with real `b₁, b₂`, the eigenspace of `E(κ)` is the same for every `κ`, and the line of `ψ` is constant on `U` |
| `middle_counterexample`, `middle_steps12` | the three by three pencil of line 530: `0` is a simple middle eigenvalue with a `C¹` unit eigenline, `e_z̄ ≡ 0`, `B(ρ, q, 0) = 0`, yet `B₁, B₂` are not scalar and the eigenline moves |
| `zero_pencil_counterexample` | without simplicity the constancy of the line fails (`L ≡ 0` on `ℂ³`) |
| `trivial_instance`, `trivial_instance_applies` | the hypotheses of the proposition hold together (`V = ℂ`, zero pencil) |

Meaning: Proposition `appR:D1` is checked, in all four cases, with one hypothesis that the
paper gets from perturbation theory: the existence of a `C¹` unit section of the eigenline
on `U` (the quantity `e_z` is defined through it). Analyticity (Kato) is not used: Step 3
is proved by a polynomial identity along lines and an open and closed argument. Allowed
wording: "Proposition `appR:D1` is checked given a `C¹` local section of the eigenline".
The only instance of the proposition itself is one dimensional; since the conclusion
forces `B₁, B₂` to be scalar, every instance is of that kind up to a constant pencil.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(289 s), sha256 `59ba36a8f23974f345f11ae98cc02a08e4cac9bc721494b99291fef624c82546` MATCH.
Controls: `M₂ = 0 → M₂ = 1` in `psd_pencil_const` (rejected, type mismatch at its proof);
`¬ IsLowestEig → IsLowestEig` in `middle_counterexample`, compiled alone (`exit=1`, one
error against zero for the original; the error line itself was cut off by the output
limit).

## Qgeo/LargeRangeLower.lean

`import Mathlib` only. Paper: `main.tex`, Theorem `thm:larged`(b), the lower bound
`J_m ≥ 1` (statement lines 203 to 206, notation line 653, proof line 657). `∂_z` is the
Wirtinger derivative built from `deriv`; `J(q) = ∫_{[−π,π]²} |∂_z(q/p₀)|²` with values in
`[0, ∞]`; `Q_m` is the paper's class (range `m`, odd, `∂_z q(0) = 1`, `∂_z̄ q(0) = 0`);
`J_m` is the infimum of `J` over `Q_m`.

| Lean | Statement |
|---|---|
| `integral_dz_eq` | for every `m` and `q ∈ Q_m`: `∂_z(q/p₀)` is integrable on the square and `∫ ∂_z(q/p₀) = −2π` |
| `one_le_J`, `one_le_Jm` | `J(q) ≥ 1` for every `q ∈ Q_m`, hence `J_m ≥ 1` |
| `integral_dz_eq_of_zero`, `one_le_J_of_zero`, `one_le_Jm0` | the same on the larger class with oddness replaced by `q(0) = 0` |
| `cs_step` | an integrable `F` on the square with `∫F = −2π` has `∫|F|² ≥ 1` |
| `q1_mem`, `q1_integral`, `q1_J`, `q2_mem`, `q2_not_odd` | `sin x + i sin y ∈ Q₁`; a member of the larger class that is not odd |

Meaning: the lower bound half of Theorem `thm:larged`(b) is fully checked. The value
`−2π`, which the paper takes from Lemma 1 of the companion file `disp_theory.md`, is
proved here (divergence theorem on the square with the point `0` removed, arctangent
boundary integrals), so that citation is no longer needed for the lower bound. Remark for
the paper: oddness is not needed for the lower bound, `q(0) = 0` suffices; the range bound
`m` is not used either. Not covered: attainment of `J_m` (line 655), `J_m → 1`, parts (a)
and (c) of the theorem.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(277 s), sha256 `aaea39ebf1652b29f47171d7a106e70e086a73d46dc6bf7c8bb5e28ee06b9264` MATCH.
Control (one file, two edits): `−2π → −4π` in `integral_dz_eq` (rejected) and
`1 ≤ J → 2 ≤ J` in `one_le_J` (rejected).

## Qgeo/LemmaGFull.lean (the bound on `ΔH` is the only hypothesis)

Imports `Qgeo.KyFan`, `Qgeo.MinPrinciple`, `Qgeo.LemmaGAlgebra`. Paper: `main.tex`, Lemma
`lem:G` (lines 801 to 806), with Step 1 of its proof (lines 812 to 817) now proved instead
of assumed. `H : ℂ → Mat (n+2)` has `C²` entries on all of `ℂ ≅ ℝ²` (a trigonometric
polynomial qualifies); `S k` is any sorted eigen data of `H(k)`; `ΔH` is the entrywise
Laplacian (`lapMat`, `lapMat_apply`). Lean index `m` is the paper's `m − 1`.

| Lean | Statement |
|---|---|
| `kyFan_sorted`, `kyFan_sorted_eq`, `ofHermitian` | Ky Fan for sorted eigen data, equality at the frozen point; every Hermitian matrix has sorted eigen data |
| `Spart_lip`, `continuous_Spart`, `bddAbove_sphere` | `S_m` is continuous (from Ky Fan applied both ways), and the maximum over the circle is finite |
| `step1_touch` | Step 1: at every interior point `x` the function built from the eigenvectors frozen at `x` is `C²`, lies above `φ − (K/2)|k − c₀|²`, touches it at `x`, and has nonpositive Laplacian on the disc |
| `step1` | the inequality that `LemmaGAlgebra.lemG` took as a hypothesis |
| `lemG_opNorm` | Lemma `lem:G`: `e` a unit vector, `θ ∈ (0, (m−1)/m]`, `c` in the open disc, `‖ΔH(k)‖ ≤ d²W` (operator norm) on the open disc, `t(c) ≤ 1 − θ ≤ inf_∂ t`. Then `(inf_∂ t − t(c))·D' ≤ θw_m(c) + sup_∂[(1 − t)w_m + a_m] + d²Wρ²/2`, with `D'` the smallest `E₂ − E₁` on `{c} ∪ ∂D_ρ(c₀)` |
| `lemG_full`, `lemG_spread` | the same from the quadratic form bound `|⟨u, ΔH u⟩| ≤ d²W|u|²`, and from the spread bound `⟨u, ΔH u⟩ − ⟨v, ΔH v⟩ ≤ 2d²W` for unit `u, v` (what the proof uses) |
| `lemG_m2_opNorm`, `lemG_m2_full` | the `m = 2` corollary of line 806 |
| `instance_hyps`, `step1_instance`, `lemG_full_instance`, `lemG_m2_full_instance`, `lemG_opNorm_instance` | all hypotheses hold together for `H(k) = [[1 − |k|², k̄], [k, −(1 − |k|²)]]`, `c₀ = c = 0`, `ρ = 2` (band inversion, `ΔH = diag(−4, 4)`) |

Meaning: Lemma `lem:G` is checked in Lean with one hypothesis left, the bound
`‖ΔH‖ ≤ d²W` on the disc, which the paper takes from Lemma `lem:bernsteinmatrix`. This
supersedes the wording "conditional on Step 1" in the `LemmaGAlgebra` section above.
Allowed wording: "Lemma `lem:G` is checked given the bound on `ΔH` (Lemma
`lem:bernsteinmatrix`)". The constants `d²Wρ²/2`, `(d²W/2)|k − c₀|²`, `c₁`, `c_m` come out
as printed. Points the paper leaves implicit, none of which is a gap: Step 1 needs neither
a simple lowest eigenvalue nor an isolated band; continuity of `φ` up to the circle follows
from continuity of `H`; when `E₁` is degenerate `t` depends on the eigenvector choice, so
`τ₂` is read as an infimum; the bound on `ΔH` is needed only on the open disc.

Check: `LAKE_END exit=0 errors=0` (cache replay of the writer's build on the same VM; a
fresh compilation is part of the aggregate build below), sha256
`16b1f8f27a7cc7a4f5da39f2f59bbc5fa7f001aefa425a603ba7249f67608049` MATCH. Control (one lake
module, two edits, a real compilation): spread hypothesis `≤ 2K → ≤ 4K` in `step1`
(rejected at its proof, and at its uses) and `d²Wρ²/2 → d²Wρ²/4` in `lemG_opNorm`
(rejected).

## Qgeo/ThreeBandLemmas.lean

Imports `Qgeo.ThreeBand`, `Qgeo.ThreeBandWidth`. Paper: `main.tex`, the lemmas behind
Theorem `thm:three`: `lem:3interl` (lines 716 to 721), `lem:3rho0` (739 to 744),
`lem:3lattice` (748 to 753), `lem:3sign` (755 to 774), `lem:3vec` (776 to 779) and the zero
count used in the Chern number argument (line 788). Same objects as the two imported
files (`H`, `mfun`, `qfun`, `Qfun`, the cubic, `E1..E3`, `S1..S3`).

| Lean | Statement |
|---|---|
| `lem_3interl` | for every real `ρ`: `E₁ ≤ −m ≤ E₂ ≤ m ≤ E₃`, `E₁ ≤ −κm`, and for `κ > 1`, `m > 0`: `E₂ ≤ −m + ρ²/((κ − 1)m)` |
| `lem_3rho0` | at `ρ = 0` the spectrum is `(ε₋, −m, ε₊)`; `g₊g₋ = D₀`, `g₊ + g₋ = 2S`, `g₋ − g₊ = (κ − 3)m`; at `k ≠ 0` both are positive and `min(g₊, g₋) ≥ D₀/(2S)` |
| `lem_3lattice` | `|q|² ≥ m(2μ − m)/μ²` |
| `lem_3sign_1`, `lem_3sign_2`, `lem_3sign_3` | the identities for `F(−ρ)`, `F(ρ)`, `F(ρ + 2m)` and the three root locations, for every `ρ > 0` |
| `vec_eigen`, `vec_normSq` | `V = (ρq̄, N_E, ρ(m − E))` satisfies `HV = EV` at every real root `E`, and `Σ|Vᵢ|² = ρ²|q|² + N_E² + ρ²(m − E)²` |
| `N_ge`, `vec_eq_zero_iff`, `lem_3vec` | for `E = E₂`: `N ≥ |q|² ≥ 0`, and `V = 0` iff `q = 0` and `E₂ = m` |
| `vec_eq_zero_iff_origin` | for `0 < ρ ≤ ρ₁`: `V(k) = 0` iff `cos k_x = cos k_y = 1` (the single zero at `k = 0`) |
| `s2_formula` | `s₂(N + ρ²) = 2mρ²` (`app_three_band.tex` line 26) |
| `vec_extra_zero` | for `ρ² ≥ 8(κ + 1)μ²`, `V` also vanishes at `(π, 0)` |
| `instances` | all hypotheses hold at `μ = 1`, `κ = 2`, `ρ = 1/8`, `k = (π/2, 0)` |

Meaning: the five lemmas are checked as stated, some on a wider range than the paper needs
(parts (1), (2) of `lem:3interl` for every real `κ`; `lem:3sign` without `ρ ≤ ρ₁`). No
statement of the paper is false. Two remarks: in `lem:3rho0` the bound
`min(g₊, g₋) ≥ D₀/(2S)` is meaningful only at `k ≠ 0` (at `k = 0` it reads `0 ≥ 0/0`); the
single zero of `V` needs a bound on `ρ`, and the paper's `ρ ≤ ρ₁` is safe. Not covered:
simplicity and analyticity of `E₂` and `V`, the local frame, the winding of `q̄`, and so
the Chern number itself.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(122 s), sha256 `2625a2f7fc935e82bdb74dd3763ea980a90d2d31fdcc8365216e9118c60c6786` MATCH.
Control (one lake module, two edits): `E₁ ≤ −κm → E₁ ≤ −2κm` in `lem_3interl` (rejected)
and the zero set `cos k_x = cos k_y = 1 → cos k_x = 1` in `vec_eq_zero_iff_origin`
(rejected).

## Qgeo/BernsteinMatrix.lean (second order case proved; first order bound is a hypothesis of the gradient lemma)

Imports `Qgeo.Bernstein`. Paper: `main.tex`, Lemma `lem:bernsteinmatrix` (lines 685 to
690) in the second order case that Lemma `lem:G` uses (line 815), and Lemma `lem:gradient`
(lines 692 to 697). `H(x, y) = Σ_{|m|,|n| ≤ d} e^{i(mx+ny)} C_{mn}` with complex `N × N`
coefficients (`boxE`); the width hypothesis is that the numerical range of every `H(k)`
lies in one fixed interval `[a, a + W]`, which for Hermitian `H` is the paper's total
spectral width `W` (line 106, and the midpoint `E_c` of the proof). Second partials are
`deriv` applied twice.

| Lean | Statement |
|---|---|
| `gform_d2x_abs_le`, `gform_d2y_abs_le` | `|⟨u, ∂ᵢ²H(k)u⟩| ≤ (d²/2) W |u|²` at every `k` |
| `gform_lap_abs_le`, `gform_laplacian_abs_le` | `|⟨u, ΔH(k)u⟩| ≤ d²W|u|²`, also with Mathlib's Laplacian on `ℂ`, in the shape of the hypothesis of `LemmaGFull.lemG_full`; `contDiff_boxC`: this `H` is `C²` |
| `sharp_second_partial` | `H = cos x` satisfies the width hypothesis with `W = 2` and attains `d²W/2` |
| `moving_interval_counterexample` | if the interval may move with `k` the bound fails (`H = cos x` as a one by one matrix): `W` has to be the total width, as in the paper |
| `gradient_core` | from the differentiated eigen equation: `∂E = ⟨ψ, (∂H)ψ⟩`, `(H − E)Q∂ψ = −Q(∂H)ψ`, `D‖Q∂ψ‖ ≤ ‖(∂H)ψ‖` |
| `trace_g_le`, `trace_g_le_bernstein` | `tr g ≤ (Bₓ² + Bᵧ²)/D²` when `‖(∂ᵢH)ψ‖ ≤ Bᵢ`; with `‖∂ᵢH‖ ≤ dW/2`: `tr g ≤ d²W²/(2D²)` |
| `trace_g_nonvacuous` | a one dimensional instance of the hypotheses (trivial, `tr g = 0`) |

Meaning: the bound on `ΔH` that Lemma `lem:G` takes from Lemma `lem:bernsteinmatrix` is
checked, in quadratic form (which is what `LemmaGFull` needs). The paper's constants come
out as written. Lemma `lem:gradient` is checked pointwise conditional on three hypotheses:
the first order bound `‖∂ᵢH‖ ≤ dW/2` (the first derivative Bernstein inequality is not in
Lean), the gap inequality on `ψ^⊥`, and the differentiated eigen equation. Allowed wording
for it: "the algebra of Lemma `lem:gradient` is checked given the first order bound". Not
covered: the operator norm form of the second order bound (equivalent for Hermitian
matrices, equivalence not formalised), mixed partials, `|α| > 2`.

Superseded in part by later files of this batch: the first order Bernstein bound is proved
in `BernsteinFirst`; the gap inequality and the differentiated eigen equation are derived
in `GradientFull`; Lemma `lem:gradient` for trigonometric `H` is in `GradientTrig`; the
operator norm form, mixed partials and all orders are in `BernsteinAll`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(39 s), sha256 `96bbd99c905d713629447d2eeb5568cb7bdf63a4b765d959b8aceb8e7b3da55c` MATCH.
Control (one lake module, two edits): `d²/2 → d²/4` in `gform_d2x_abs_le` (rejected) and
`2D² → 4D²` in `trace_g_le_bernstein` (rejected).

## Qgeo/LemmaGTrig.lean

Imports `Qgeo.LemmaGFull`, `Qgeo.BernsteinMatrix`. Paper: `main.tex`, Lemma `lem:G`
(lines 801 to 806). This file joins the two imports: the only hypothesis that
`LemmaGFull.lemG_full` left open, `|⟨u, ΔH u⟩| ≤ d²W|u|²`, is supplied by
`BernsteinMatrix.gform_laplacian_abs_le`, and the `C²` hypothesis by `contDiff_boxC`.

| Lean | Statement |
|---|---|
| `lemG_trig` | Lemma `lem:G` for `H(k) = Σ_{|m|,|n| ≤ d} e^{i(m k_x + n k_y)} C_{mn}` whose numerical range lies in one interval `[a, a + W]` for every `k`. Hypotheses: that width condition, sorted eigen data, `e` a unit vector, `θ` in the paper's range, `c` in the open disc, `t(c) ≤ 1 − θ ≤ inf_∂ t`. Conclusion as in `lemG_full`, with the term `d²Wρ²/2` |
| `lemG_m2_trig` | the `m = 2` corollary (line 806) under the width condition, `1/2 ≤ inf_∂ t` and `t(c) < inf_∂ t` |
| `instance_hyps`, `lemG_trig_instance`, `lemG_m2_trig_instance` | a full instance: `H = sin k_x σ_x + sin k_y σ_y + (cos k_x + cos k_y − 3/2) σ_z` (`d = 1`, `a = −6`, `W = 12`), `e = e₁`, disc of radius 3 around 0, `θ = 1/2`; all hypotheses hold together and both theorems are applied |

Meaning (the reading caveat below is closed by `SpectralWidth`): Lemma `lem:G` is checked for trigonometric `H` of range `d` with no analytic
hypothesis left. What remains outside Lean is only the reading of the objects: that the
paper's total spectral width `W` is this numerical range width (the same statement for
Hermitian `H(k)`), and that the sorted eigen data are the paper's bands. The instance does
not show that its gap is open or that `ΔH ≠ 0`; neither is a hypothesis.

Check: `lake build` on the Colab VM that holds both imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the aggregate build below):
`LAKE_END exit=0 errors=0`, sha256
`20edc2335b2b1086d1944b531000d1890847c015bbb4c22fb017a6d39d43410b` MATCH. Control (lake
module): `d²Wρ²/2 → d²Wρ²/4` in `lemG_trig` (rejected at the edited line).

## Qgeo/Corollaries.lean (deduction steps only; every parent theorem is a hypothesis)

Imports `Mathlib` only. Paper: `main.tex`, the "Hence", "Consequently", "In particular"
steps that turn the main theorems into the corollaries. Each theorem here takes the
parent statements as hypotheses on real numbers or sequences and proves the deduction.
Nothing here proves a parent. Allowed wording: "the deduction of X from its parents is
checked". (One parent was later checked elsewhere in this batch: the pointwise gradient
bound, for trigonometric `H` and given a differentiable eigenvector field, is
`GradientTrig.lem_gradient_trig`. The theorems of this file still take it as a hypothesis.)

| Lean | Deduction (paper line) |
|---|---|
| `gradient_sum_sq`, `gradient_ratio_form`, `gradient_hence` | Lemma `lem:gradient` (692 to 697): two componentwise bounds give `tr g ≤ d²W²/(2D²) = d²/(2r²)`, and the pointwise bound passes to the supremum |
| `corR2_first`, `corR2_second`, `corR2` | Cor. `cor:R2` (279 to 286): `T ≥ cλ_π²` and `λ_π ≥ 1/Λ` give `T ≥ c/Λ²`, then `T ≥ (2c/d²)r²` |
| `logbound_hence`, `logbound_hence_of_lambdapi`, `corThree_log` | Prop. `prop:logbound`, second display (288); the step uses `2πeΛ² > 1`, which follows from `1/Λ ≤ λ_π < π` |
| `logbound_needs_range` | without `2πeΛ² > 1` the abstract step is false (explicit numbers) |
| `corR3`, `corR3_seq` | Cor. `cor:R3` (315): uniform form and `T_j/r_j² → ∞` along `r_j → 0` |
| `corS1`, `corS1_liminf` | Cor. `cor:S1` (309), from the second display of Theorem `thm:S` and the gradient bound |
| `corThree_a`, `corThree_b`, `corThree` | Cor. `cor:three` (380 to 389), `T₃` as an infimum |
| `lower_of_seq`, `thmU_consequence` | Theorem `thm:U`: "Consequently `κ⁻ ≥ 2/(πd²)`" |
| `family_hits`, `upper_of_family` | Theorem `thm:family`: "Hence `κ⁺₁ ≤ 31/48`", by the intermediate value theorem |
| `thmK_consequence`, `thmK_consequence_asymp`, `sandwich_of_asymp` | Theorem `thm:K`: the limit `T*₁(r)/r` exists and equals `31/48` |
| `moreover_const`, `rangeD_ratio`, `larged_m1`, `larged_m2_threshold` | printed constants: `1/(πa) ≥ 2/(πd²)` for `a ≤ d²/2`; `1.0144 < 31π/96 < 1.0145`; with `J₂ = 1.003393` the `m = 2` bound falls below `31/(48d²)` exactly for `d ≥ 183` |
| `larged_c` | Theorem `thm:larged`(c): `d²κ^±_d → 2/π` from (a), `J_m → 1` and the lower bound |

Every theorem with hypotheses has a non-vacuity instance in the file.

Meaning: all printed constants and deduction steps listed above hold. One remark for the
text: the "Hence" step of Prop. `prop:logbound` uses `2πeΛ² > 1`, which the paper does not
mention; Lemma `lem:lambdapi` supplies it, so the proposition is correct as printed and a
citation would close the step. In Lean, `cor:three`(a) carries a nonemptiness hypothesis
(the infimum of an empty set of reals is 0 in Lean). "liminf ≥ c" is written as
"eventually ≥ c − δ for every δ > 0". `J₂ = 1.003393` enters as a number. Not covered:
`cor:E2`, the `D/W` passage at lines 256 to 260, the `r_h ≥ r` variant of `T*` (line 135),
the values in Theorem `thm:Uprime`.

Check: fresh `lake build` on a Colab VM other than the writer's: `LAKE_END exit=0 errors=0`
(325 s), sha256 `3debb68697fc30e192869a370080883bcc888e48ad7c3270dfa47ffd3ae880a0` MATCH.
Control (one file, two edits): `2c/d² → 4c/d²` in `corR2` (rejected, error at line 73) and
`183 → 182` in `larged_m2_threshold` (rejected, errors at lines 708 and 712).

## Aggregate build (all batch 3 modules together, compiled from scratch)

One `lake build` of all 34 modules of this file plus `Qgeo.Batch3All` (a file that only
imports the 34), on one Colab VM, 2026-12-14. Before the build the `.olean` and `.ilean`
and `ir` artifacts of all 35 modules were deleted on the VM, so every one of them was
compiled again in this run (status FRESH: the `.olean` did not exist before the build and
exists after it). Sources were uploaded with LF line endings (what git stores). Result:

```
AGG_END mode=fresh exit=0 time=1103s errors=0
```

The table gives the sha256 of the LF source that was compiled (compare with
`git cat-file -p HEAD:Qgeo/<Name>.lean | sha256sum`). Where the working file on this
Windows checkout has CRLF line endings, the sha256 recorded in the module's own section
above is that of the CRLF bytes and differs from the one here; the text is the same.
Since `Batch3All` imports all 34, the build also shows that no two of them declare the
same name. `Qgeo.lean` (the library root) did not import these modules at that time.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `FreeBubble` | `23d61eddb7d6c38f74e29f54e84c0375594b7e92c9c1eee3c0b12e8c5ec4ab64` | LF | FRESH |
| `AStarNN` | `08356bf4ede991f756c0db7041b3eb09ef9d9a7ea7885b16cd063fcb183ef89a` | LF | FRESH |
| `AStarBounds` | `c4fd2da0f329dfc5f6bb7fd5f4bbdf480559f07d5119ab663199206ccb944c68` | LF | FRESH |
| `SymA0Value` | `706c7e560d56542ebccc80b42241e4f181c9365167154cecf13f971a049c5bc1` | LF | FRESH |
| `NormalForm` | `59291ccc137347d88010328ad11feca4452e0a0d2e2de33e33c4d1f7599ddad8` | LF | FRESH |
| `ChebFactor` | `3a1039fe11d157e0981bf44bc7ee179bab35003d1f3b4fa075d7973ba4306860` | LF | FRESH |
| `SymEquality` | `2dfe057761f99a113846f785a62f0a2bd69db1c012e2002aa120bb3bd0b0ba59` | CRLF | FRESH |
| `PolyRigidity` | `2c1d0f320f745cba7fc3d59f8d8f4692f6b8ee2789fde0aa841594dc90d6fc52` | LF | FRESH |
| `ThreeBand` | `a3d562c183e20424bb7a2fcb66a3d395c3c7a34f6b2d0bc24cb92d2b9143e743` | CRLF | FRESH |
| `CurvatureBound` | `a04d5e16f2657cfbf8bbb1986828bccb3079af178933ebd3b561ce6dcf59fd54` | CRLF | FRESH |
| `BoxSharp` | `26c039bf33327cd2834a0e842866e4304a4392a8e00993c8bcaf65b2c116610c` | CRLF | FRESH |
| `FprimeConst` | `fbf0d49c5b932033f80244fc9e31ebc2152c4355259591b09ebe63b367f54667` | CRLF | FRESH |
| `Densities` | `2107557862f4f1a220edc70991e8aae107b6a5d3b9954d3f44b28b6a68dcc042` | LF | FRESH |
| `SymA0Div` | `3bbdd8bef2e7c2ecb4c9e0903fb8fdd01d3d198c6ea261539aac40e7854c220d` | CRLF | FRESH |
| `TheoremKChain` | `d9d98673387a376db54b14288028ab2694673b7b2e2c770192ed42cfbb3fd9e4` | CRLF | FRESH |
| `FamilyGap` | `9c15e27acd836462c53ed4db296e50e2e74a0a38040dcebe8280d6ea4454b1a7` | CRLF | FRESH |
| `RangeDFamily` | `cd65b0e3523ab38928384404adf8e05642bea53cf1bba534fedfa7f307949b1f` | CRLF | FRESH |
| `FamilyValues` | `89b30049d2dc64f42b616a896b08cae76445fdb52b900e1720ca209ab9fb71a9` | CRLF | FRESH |
| `TwoBand` | `60ff74ce3ee96d19cef1cc3d1af1c48ead01a6ae1dbc82f674a88497173efb1c` | CRLF | FRESH |
| `KyFan` | `7c6a27c7be103652c37dbf155ac186afc636f9539ef1a6eaff8cfa63ea306d19` | CRLF | FRESH |
| `LemmaGAlgebra` | `9b71fbbe5297c6ffe475e982dc111112055199956ba84ec6993f7a41b63365ec` | CRLF | FRESH |
| `SelectionS` | `bf360af7f6fc5bbfe01ee8876335ca4299a6eb3d5d61364a3cea31fcc71295fc` | CRLF | FRESH |
| `MinPrinciple` | `fb2f226fc75a1c77cc657c7b5083a060db7860382b2274eaf85d6c2163aa09e9` | LF | FRESH |
| `SymKernel` | `68245c44ce61558b5bb8fdf974845bc6beb55b6b1c22997d94c403d0d1d7d281` | LF | FRESH |
| `ThreeBandWidth` | `086c90c63e44d10ebaa956906693619f14e99b655d08275e8529d37827f6df02` | LF | FRESH |
| `ProjectorIneq` | `9cd7750256ac6a712ef7108de1db38d06dbc295d892f1b12441078e7dd484301` | CRLF | FRESH |
| `ChartFormulas` | `8859d83d61e69bdebbbb8d7b91913d01c370aa5b53deae31173f657308e291e7` | CRLF | FRESH |
| `AffinePencil` | `b5b16050343871f620ebe7497629540a985fae120bebeee60f7d539fbf863652` | CRLF | FRESH |
| `LargeRangeLower` | `29b7b05b22b29f459b16767a96c4091ded912037b9b053dae570b5d2c43335a7` | CRLF | FRESH |
| `LemmaGFull` | `200abae96825c76ad23ec84afe043b2446cca8515484e8bedcf83e71454ee473` | CRLF | FRESH |
| `ThreeBandLemmas` | `2625a2f7fc935e82bdb74dd3763ea980a90d2d31fdcc8365216e9118c60c6786` | LF | FRESH |
| `BernsteinMatrix` | `96bbd99c905d713629447d2eeb5568cb7bdf63a4b765d959b8aceb8e7b3da55c` | LF | FRESH |
| `LemmaGTrig` | `20edc2335b2b1086d1944b531000d1890847c015bbb4c22fb017a6d39d43410b` | LF | FRESH |
| `Corollaries` | `3debb68697fc30e192869a370080883bcc888e48ad7c3270dfa47ffd3ae880a0` | LF | FRESH |
| `Batch3All` | `560f0c51fb81e0b28a445d947cff32e37ec6a43fff147b81f52895866a80bf1f` | LF | FRESH |

## Qgeo/BernsteinFirst.lean (added after the aggregate build above; see the addendum at the end)

Imports `Qgeo.Bernstein`, `Qgeo.BernsteinMatrix`. Paper: `main.tex`, Lemma
`lem:bernsteinmatrix` (lines 685 to 690), the first order case `|α| = 1`, which Lemma
`lem:gradient` uses (line 696). Partial derivatives are Mathlib's `deriv`.

| Lean | Statement |
|---|---|
| `deriv_abs_le_of_trig_range`, `bernstein_first_deriv_le_range` | Bernstein's inequality, first order: a real trigonometric sum with integer frequencies `|ω| ≤ d` and `m ≤ ψ ≤ M` on the line has `|ψ'| ≤ d(M − m)/2` everywhere |
| `first_sharp`, `first_sharp_general` | `ψ = sin(dt)` attains it at `t = 0`, for every `d` |
| `gform_dx_abs_le`, `gform_dy_abs_le` | for the box polynomial `H` with numerical range in one interval `[a, a + W]`: `|⟨u, ∂ᵢH(k)u⟩| ≤ (d/2) W |u|²` |
| `opNorm_dx_le`, `opNorm_dy_le` | if moreover every `H(k)` is Hermitian and `0 ≤ W`: `‖∂ᵢH(k)‖ ≤ dW/2` (operator norm on `EuclideanSpace ℂ (Fin N)`) |
| `Ccos_dx_sharp`, `Ccos_opNorm_sharp` | `H = cos x` (`N = 1`, `d = 1`, `W = 2`) satisfies all hypotheses and attains both bounds at `x = π/2` |

Meaning: the first order case of Lemma `lem:bernsteinmatrix` is checked as printed, with
the sharp constant, in operator norm. The conclusion of `opNorm_dx_le` has the shape of
the hypotheses `hBx`, `hBy` of `BernsteinMatrix.trace_g_le_bernstein`, but no theorem in
this file chains the two. The hypothesis `0 ≤ W` is needed only for `N = 0`. Not covered:
mixed partials and `|α| > 2`; that Hermitian coefficient data give Hermitian `H(k)`.

Superseded in part by later files of this batch: `GradientTrig` chains this bound with the
gradient lemma; `BernsteinAll` covers mixed partials and all orders.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the addendum build):
`LAKE_END exit=0 errors=0`, sha256
`423099d56abee1700e8670fbeb8e7423857f9a4b4b3ac784a6fb7cfd35161001` MATCH. Control (one
lake module, two edits): `d(M − m)/2 → d(M − m)/4` in `deriv_abs_le_of_trig_range`
(rejected, error at line 212) and `dW/2 → dW/4` in `opNorm_dx_le` (rejected, error at line
418).

## Qgeo/GradientFull.lean (added after the aggregate build above; see the addendum at the end)

Imports `Qgeo.BernsteinMatrix`. Paper: `main.tex`, Lemma `lem:gradient` (lines 692 to
697). Two of the three hypotheses of `BernsteinMatrix.trace_g_le_bernstein` are derived
here; the first order bound on `∂ᵢH` stays a hypothesis of this file (it is proved for
trigonometric `H` in `BernsteinFirst`).

| Lean | Statement |
|---|---|
| `IsolatedSimple A E ψ D` | definition on the spectrum: the eigenspace of `A` at `E` is `span{ψ}`, and every eigenvalue `μ ≠ E` has `D ≤ |μ − E|` |
| `gap_of_dist` | Hermitian `A`, finite dimension, distance clause only: `D‖w‖ ≤ ‖(A − E)w‖` for `w` orthogonal to the whole eigenspace of `E` |
| `gap_of_isolated` | under `IsolatedSimple`: the same for every `w ⟂ ψ` (line 696, "inverse of norm at most `1/D` on the range of `Q`") |
| `diff_eigen` | if `H`, `E`, `ψ` are differentiable at `k` and `Hψ = Eψ` near `k`, then `(∂ᵥH)ψ + H∂ᵥψ = (∂ᵥE)ψ + E∂ᵥψ` at `k` |
| `gradient_family` | Hellmann Feynman and `D‖Q∂ᵥψ‖ ≤ ‖(∂ᵥH)ψ‖` at `k`, every direction |
| `lem_gradient_family` | `tr g ≤ d²W²/(2D²)` at `k`. Hypotheses: `D > 0`, `H(k)` Hermitian, `‖ψ(k)‖ = 1`, `IsolatedSimple` at `k`, differentiability of `H`, `E`, `ψ` at `k`, the eigen equation near `k`, and `‖∂ₓH(k)‖, ‖∂ᵧH(k)‖ ≤ dW/2` |
| `rot_nonvacuous`, `rot_trace_g` | all hypotheses hold together at `k = 0` for `H = cos k_x σ_z + sin k_x σ_x`, `ψ = (cos(k_x/2), sin(k_x/2))`, `E = 1`, `D = 2`, `d = 1`, `W = 2`; the lemma is applied |
| `rot_sharp` | in that instance `2‖Q∂ₓψ‖ = ‖(∂ₓH)ψ‖ = 1`: the bound `‖Q∂ψ‖ ≤ ‖(∂H)ψ‖/D` is attained |
| `simple_needed` | `A = 0` on `ℂ²`: the distance clause holds for every `D` but the inequality on `ψ^⊥` fails, so simplicity cannot be dropped |

Meaning: Lemma `lem:gradient` is checked at a point for a differentiable family with a
differentiable unit eigenvector field, given the first order bound. Remarks: the proof
uses only `‖(∂ᵢH)ψ‖`, not the operator norm; "isolated band" has to include simplicity of
the eigenvalue (`simple_needed`); the eigen equation is needed on a neighbourhood of `k`.
Not covered: existence of a differentiable eigenvector field for an isolated band; the
final constant is not shown to be attained.

Check: `lake build` on the Colab VM that holds the import (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the addendum build):
`LAKE_END exit=0 errors=0`, sha256
`94851eb3879a1cc2fa4ba65011c0d38d72869688e9384f22dc06225b17dbc739` MATCH. Controls (lake
modules): `D‖w‖ → 2D‖w‖` in `gap_of_isolated` (rejected, error at line 111) and, in a
separate run, `2D² → 4D²` in `lem_gradient_family` (rejected, error at line 183).

## Qgeo/GradientTrig.lean (added after the aggregate build above; see the addendum at the end)

Imports `Qgeo.BernsteinFirst`, `Qgeo.GradientFull`, `Qgeo.BernsteinMatrix`. Paper:
`main.tex`, Lemma `lem:gradient` (lines 692 to 697). This file joins the first order
Bernstein bound with `GradientFull.lem_gradient_family`.

| Lean | Statement |
|---|---|
| `Hop d C k` | the operator on `EuclideanSpace ℂ (Fin N)` given by the box polynomial `boxE d C` |
| `Hop_hasFDerivAt`, `Hop_differentiable` | `H` is differentiable at every `k` |
| `fderiv_Hop_x`, `fderiv_Hop_y` | the Fréchet partials of `Hop` are the entrywise `deriv` partials of `BernsteinFirst` |
| `lem_gradient_trig` | `tr g(k) ≤ d²W²/(2D²)`. Hypotheses: `H(k')` Hermitian with numerical range in one interval `[a, a + W]` for every `k'`; `ψ` a unit eigenvector at `k`; `ψ`, `E` differentiable at `k`; `Hψ = Eψ` near `k`; `IsolatedSimple` at `k` with `D > 0` |
| `lem_gradient_trig_ratio` | the form `d²/(2r²)` with `r = D/W`, for `W > 0` |
| `trig_nonvacuous`, `trig_trace_g`, `trig_trace_g_ratio` | all hypotheses hold together for `H = cos k_x σ_z + sin k_x σ_x` written as a box polynomial (`d = 1`, `a = −1`, `W = 2`, `D = 2`, `k = 0`); both theorems applied |

Meaning: Lemma `lem:gradient` is checked for trigonometric `H` of range `d` with no
hypothesis on `H` beyond Hermiticity and the total width. What is still assumed is the
band data at the point: a differentiable eigenvalue and unit eigenvector field satisfying
the eigen equation near `k` (their existence for an isolated simple band is not in Lean).
Allowed wording: "Lemma `lem:gradient` is checked for trigonometric `H`, given a
differentiable eigenvector field". The constant is not shown to be attained (the instance
has `tr g = 1/4` against `1/2`, by the writer's hand computation).

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the addendum build):
`LAKE_END exit=0 errors=0`, sha256
`aab98c109337f3d851d4d48d8c44d26eb028efbb13fd69f2fc0b247d1616f005` MATCH. Control (lake
module): `2D² → 4D²` in `lem_gradient_trig` (rejected, error at line 159, inside the
edited proof).

## Qgeo/BernsteinAll.lean (added after the aggregate build above; see the addendum at the end)

Imports `Qgeo.Bernstein`, `Qgeo.BernsteinMatrix`, `Qgeo.BernsteinFirst`. Paper: `main.tex`,
Lemma `lem:bernsteinmatrix` (lines 685 to 690) as printed, for every multi-index.
Partials are Mathlib's `iteratedDeriv` (`j` times in `y`, then `i` times in `x`).

| Lean | Statement |
|---|---|
| `bernstein_box_all` | a real box trigonometric polynomial `q` of degree at most `d` in each variable with `lo ≤ q ≤ hi` on the plane has `|∂ₓ^i ∂ᵧ^j q| ≤ d^{i+j}(hi − lo)/2` everywhere, for all `(i, j) ≠ (0, 0)` |
| `gform_pd_abs_le` | for `boxE d C` with numerical range in one interval `[a, a + W]`: `|⟨u, ∂ₓ^i ∂ᵧ^j H(k)u⟩| ≤ d^{i+j} W/2 · |u|²` |
| `opNorm_pd_le` | if moreover every `H(k)` is Hermitian and `0 ≤ W`: `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2` (operator norm) |
| `gform_dxdy_abs_le`, `opNorm_dxdy_le`, `opNorm_d2x_le`, `opNorm_d2y_le` | the mixed and pure second partials in the shapes of the earlier files, constant `d²W/2` |
| `mixed_sharp` | `q = cos(dx + dy)` satisfies the hypotheses and `|∂ₓ∂ᵧ q(0,0)| = d²`, the bound, for every `d` |
| `Ccos_d2x_opNorm_sharp`, `matrix_nonvacuous` | `H = cos x` attains `‖∂ₓ²H(0)‖ = d²W/2`, and satisfies all hypotheses of the matrix theorems |

Meaning: Lemma `lem:bernsteinmatrix` is checked as printed, for all `α ≠ 0`, in operator
norm, for Hermitian trigonometric `H` whose numerical range lies in one interval of length
`W`. Outside Lean: that for Hermitian `H(k)` this numerical range condition is the paper's
"spectrum in one interval of length `W`"; that the order of the partials does not matter.
Remark on the paper's proof: for a mixed partial the bound of the previous step is needed
on a whole line through `k`, so the width hypothesis is used on the whole torus, not near
`k`; the paper's hypothesis supplies this.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the addendum build):
`LAKE_END exit=0 errors=0`, sha256
`7b1331742a09f7428d1d12594e791c8f62e698f6f52c9f13ecec53302be7baa5` MATCH. Control (one
lake module, two edits): `(hi − lo)/2 → (hi − lo)/4` in `bernstein_box_all` (rejected,
error at line 252) and `W/2 → W/4` in `opNorm_pd_le` (rejected, error at line 488).

## Addendum to the aggregate build (four later modules)

`BernsteinFirst`, `GradientFull`, `GradientTrig` and `BernsteinAll` were written after the
aggregate build. Their artifacts and those of `Batch3All` (now importing all 38 modules)
were deleted on the same Colab VM and the five were compiled again in one `lake build`,
2026-12-14, from LF sources; the other 34 modules were taken from the aggregate build
above and were not uploaded again. Result:

```
AGG_END mode=fresh exit=0 time=159s errors=0
```

So all 38 modules of this file compile together and no two declare the same name. The
sha256 of `Batch3All` in the table above is that of the 34 import version; the current
file is the row below.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `BernsteinFirst` | `423099d56abee1700e8670fbeb8e7423857f9a4b4b3ac784a6fb7cfd35161001` | LF | FRESH |
| `GradientFull` | `c6728a43df4c232e9e6eb92b57dc6965faebd73eba3222cd3dd44761863df2b7` | CRLF | FRESH |
| `GradientTrig` | `aab98c109337f3d851d4d48d8c44d26eb028efbb13fd69f2fc0b247d1616f005` | LF | FRESH |
| `BernsteinAll` | `b81b2e9c22f2fc7a6c125d61b67b4781a34fb755b981ec4ad1a956eb7e1de6a5` | CRLF | FRESH |
| `Batch3All` | `7cb57538d65ef2d2cc264d335ecdd4ac75cb09833d57156b08b1d83068c5c38b` | LF | FRESH |

Dependency note: `BoxSharp`, `BernsteinMatrix`, `BernsteinFirst`, `BernsteinAll` and the
modules built on them import `Qgeo/Bernstein.lean`, which this batch did not change. Its
LF source has sha256 `d2d85744280d8631…`, the value recorded in `BERNSTEIN_STATUS.md`; the
working file on this checkout has CRLF line endings and sha256 `ec8a34252123b58b…`.

## Qgeo/SpectralWidth.lean (added after the aggregate build; see the second addendum at the end)

Imports `Qgeo.BernsteinMatrix`, `BernsteinFirst`, `BernsteinAll`, `GradientFull`,
`GradientTrig`, `LemmaGFull`, `LemmaGTrig`. Paper: `main.tex` line 106 (the total spectral
width `W`) and lines 688 to 690. The three trigonometric results of this batch were stated
under a width hypothesis on the quadratic form; this file proves that hypothesis is the
paper's condition on the spectrum and restates them with it.

| Lean | Statement |
|---|---|
| `form_iff_diag`, `form_iff_eigenvalues` | for Hermitian `A`: `a|u|² ≤ ⟨u, Au⟩ ≤ b|u|²` for all `u` if and only if every eigenvalue lies in `[a, b]` |
| `form_iff_sorted`, `form_iff_sorted_ends` | the same for the sorted eigen data of `LemmaGFull`; for `N ≥ 2` it is `a ≤ E₁` and `E_N ≤ b` |
| `opNorm_pd_le_spec`, `opNorm_pd_le_spec_pos`, `W_nonneg_of_spec` | Lemma `lem:bernsteinmatrix` with the hypothesis "every `H(k)` Hermitian with all eigenvalues in `[a, a + W]`"; for `N ≥ 1` the hypothesis `0 ≤ W` is derived |
| `lem_gradient_trig_spec` | Lemma `lem:gradient` under the same spectral hypothesis |
| `lemG_trig_spec`, `lemG_m2_trig_spec` | Lemma `lem:G` with `a ≤ E₁(k)` and `E_N(k) ≤ a + W` for every `k`, on the lemma's own eigen data |
| `bernstein_spec_instance`, `gradient_spec_instance`, `lemG_spec_instance` and the `_applied` theorems | the instances of the imported files satisfy the spectral hypotheses; each restated theorem is applied |
| `opNorm_N0_counterexample` | for `N = 0` and `W = −2` the spectral hypothesis holds vacuously and the norm bound fails, so `0 ≤ W` (or `N ≥ 1`) is needed |

Meaning: the caveat in the sections `BernsteinMatrix`, `LemmaGTrig`, `GradientTrig` and
`BernsteinAll` that "numerical range in one interval" is the paper's "spectrum in one
interval" only outside Lean is removed by `form_iff_eigenvalues` and
`form_iff_sorted_ends`. Lean needs only `W ≥ max_k E_N − min_k E_1`; the paper's equality
is one admissible choice. The interval has to be the same for every `k`. The ratio form of
the gradient lemma was not restated.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the second addendum build):
`LAKE_END exit=0 errors=0`, sha256
`bb966c0ac937be113be8291a1f832a1496abfe30365781ac678f31045dc7e5f2` MATCH. Control (one
lake module, two edits): `a ≤ λᵢ → a + 1 ≤ λᵢ` in `form_iff_eigenvalues` (rejected, error
at line 112) and `d²Wρ²/2 → d²Wρ²/4` in `lemG_trig_spec` (rejected, error at line 291).

## Qgeo/BoxHermitian.lean (added after the aggregate build; see the second addendum at the end)

Imports `Qgeo.BernsteinMatrix`, `Qgeo.BernsteinFirst`, `Qgeo.BernsteinAll`. Paper:
`main.tex` line 100 (the hopping condition `c_{−R} = c_R^†`) and Lemma
`lem:bernsteinmatrix` (lines 685 to 690).

| Lean | Statement |
|---|---|
| `isHermitian_of_hermCoeff`, `isHermitian_of_hermCoeffAll` | if `C(−m, −n) = C(m, n)ᴴ` on the box (or for all `(m, n)`, the paper's display), then `H(x, y)` is Hermitian for all `(x, y)` |
| `hermCoeff_of_isHermitian`, `isHermitian_iff_hermCoeff` | the converse on the box, by Fourier uniqueness, and the two as an equivalence |
| `opNorm_pd_le_coeff`, `opNorm_pd_le_hop`, `opNorm_dx_le_coeff`, `opNorm_dy_le_coeff` | the Bernstein bounds with the Hermiticity hypothesis replaced by the coefficient condition |
| `pd_swap_boxE`, `gform_pd_swap_abs_le`, `opNorm_pd_swap_le` | for the box polynomial the two orders of mixed partials agree, and the bounds hold for the other order |
| `dword_boxE`, `gform_dword_abs_le`, `opNorm_dword_le`, `opNorm_dword_le_coeff` | for any sequence `w` of `∂ₓ` and `∂ᵧ`: the result depends only on the counts, and `‖∂^w H(k)‖ ≤ d^{|w|} W/2` |
| `model_nonvacuous`, `model_mixed_le` | `H = cos x σ_y + cos y σ_z` (complex off diagonal coefficients, `d = 1`, `a = −2`, `W = 4`) satisfies all hypotheses together; the bound is applied |

Meaning: in Lemma `lem:bernsteinmatrix` the hypothesis "every `H(k)` is Hermitian" can be
replaced by the paper's condition on the hopping matrices, and `∂^α` needs no convention on
the order of the partials. No sharpness is claimed for the instance (its true width is
below `W = 4`).

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the second addendum build):
`LAKE_END exit=0 errors=0`, sha256
`34b5f66d2a3770cdb28628d57d61d5d99e45c6e61f75f7935e370abeb6cc5af5` MATCH. Control (one
lake module, two edits): `HermCoeff d C → HermCoeff (d + 1) C` in
`isHermitian_iff_hermCoeff` (rejected, error at line 268) and `W/2 → W/4` in
`opNorm_dword_le_coeff` (rejected, error at line 453).

## Second addendum (two last modules, and a probe of all 40)

`SpectralWidth` and `BoxHermitian` were written last. Their artifacts and those of
`Batch3All` (now importing all 40 modules) were deleted on the same Colab VM and the three
were compiled again in one `lake build`, 2026-12-14, from LF sources:

```
AGG_END mode=fresh exit=0 time=55s errors=0
```

After that a probe on the VM (no build) compared, for all 40 modules and `Batch3All`, the
sha256 of the source on the VM with the LF source of this checkout and checked that the
`.olean` exists: 41 of 41 match. So the 40 modules of this file compile together, from
exactly the sources committed here, and no two declare the same name. The `Batch3All` rows
of the two tables above are those of the 34 and 38 import versions; the current file is
the row below.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `SpectralWidth` | `fe58e246f3550159ea21fd78ba244f19e663db0daa9adb136aa04384302f57e1` | CRLF | FRESH |
| `BoxHermitian` | `120c6f3fd03b83911380d42914f5ab5b41e82d90dd4f9c576b20db94464f50ed` | CRLF | FRESH |
| `Batch3All` | `e269781dbb1ffa51d8e01676189482b69a8e3f6545f34a391515067f18a49f92` | LF | FRESH |

## Qgeo/PaperForm.lean (added after the aggregate build; see the third addendum at the end)

Imports `Qgeo.SpectralWidth`, `Qgeo.BoxHermitian` and the files they rest on. Paper:
`main.tex`, Lemma `lem:bernsteinmatrix` (lines 685 to 690), Lemma `lem:gradient` (692 to
697), Lemma `lem:G` (801 to 806). This is the file to read first: the three lemmas with
the paper's own hypotheses, each docstring listing the paper line of every hypothesis.

`RangeDHam N d` bundles a range `d` Hamiltonian: hopping matrices `C`, the condition
`c_{−R} = c_R^†` on the box (line 100), numbers `a`, `W`, and "every eigenvalue of every
`H(k)` lies in `[a, a + W]`" (line 106). Hermiticity, the quadratic form bound and
`0 ≤ W` are derived from these fields.

| Lean | Statement |
|---|---|
| `lem_bernsteinmatrix`, `lem_bernsteinmatrix_word` | `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2` for `(i, j) ≠ (0, 0)`, `N ≥ 1`; the same for partials in any order |
| `lem_gradient`, `lem_gradient_ratio` | `tr g ≤ d²W²/(2D²)` at `k`, and `≤ d²/(2r²)` with `r = D/W` when `W > 0`. Band hypotheses: `IsolatedSimple` at `k` with `D > 0`, a unit eigenvector field `ψ` and eigenvalue `E` differentiable at `k` with the eigen equation near `k` |
| `lem_G_D` | the printed inequality of Lemma `lem:G` with `D`, given `D ≤ E₂(k) − E₁(k)` for all `k` |
| `lem_G`, `lem_G_m2` | the line 806 forms: `D` replaced by the smallest `E₂ − E₁` on `{c} ∪ ∂D`, and the `m = 2` corollary |
| `Mmod`, `Mrot`, `Mq` and the applied theorems | instances: `cos x σ_y + cos y σ_z` (complex off diagonal hopping) for the Bernstein lemma, the rotating family for the gradient lemma, the Qi Wu Zhang type model for Lemma G |

Meaning: for Lemma `lem:bernsteinmatrix` and Lemma `lem:G` the Lean statement assumes
nothing that the paper derives. For Lemma `lem:gradient` one such hypothesis remains in this
file: the differentiable eigenvector field (superseded: `GradientClosed` constructs the
field and states the lemma without it). Differences in reading, none of them a false statement
in the paper: Lean needs only `W ≥ max E_N − min E_1`; the gradient lemma uses the gap at
the point `k` only, and the clause `Λ² ≤ d²/(2r²)` (the supremum over `k`) is not restated;
the Lean index `m` of Lemma G is the paper's `m − 1`; `lem_G_D` is applied to the instance
with `D = 0` only.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the third addendum build):
`LAKE_END exit=0 errors=0`, sha256
`8204284c645359e7d9381de4063c6b4f0f927ccf702f44b02670c2905d099858` MATCH. Control (one
lake module, three edits): `W/2 → W/4` in `lem_bernsteinmatrix` (rejected, line 138),
`2D² → 4D²` in `lem_gradient` (rejected, line 170), `d²Wρ²/2 → d²Wρ²/4` in `lem_G_D`
(rejected, line 238).

## Qgeo/EigenField.lean (added after the aggregate build; see the third addendum at the end)

Imports `Qgeo.GradientTrig`. Paper: `main.tex`, Lemma `lem:gradient` (lines 692 to 697),
the step "Differentiate `(H − E_n)ψ = 0`", which presupposes a differentiable eigenvector.
This file constructs it, so the last hypothesis of the gradient lemma that Lean took on
faith is removed.

| Lean | Statement |
|---|---|
| `exists_eigen_field_gauge` | `H : ℝ² → End(V)` is `C¹` at `k₀`, Hermitian near `k₀`, the eigenspace of `H(k₀)` at `E₀` is `span{ψ₀}`, `‖ψ₀‖ = 1`. Then there are a real `E` and a field `ψ`, differentiable at `k₀`, with `E(k₀) = E₀`, `ψ(k₀) = ψ₀`, and near `k₀`: `Hψ = Eψ` and `⟨ψ₀, ψ⟩ = 1`. Proof by Mathlib's implicit function theorem |
| `exists_eigen_field` | the same under `IsolatedSimple`, with the field normalised: `‖ψ‖ = 1` near `k₀` |
| `lem_gradient_trig_closed` | for the trigonometric `H` (Hermitian values, width condition), `‖ψ₀‖ = 1`, `IsolatedSimple` at `k` with `D > 0`: there exist `E`, `ψ` with `E(k) = E₀`, `ψ(k) = ψ₀`, differentiable at `k`, eigen equation and unit norm near `k`, and `tr g ≤ d²W²/(2D²)` |
| `eigen_field_nonvacuous`, `trig_closed_nonvacuous`, `eigen_field_rot`, `eigen_field_gauge_rot`, `trig_closed_rot` | the hypotheses hold together for the rotating family at `k = 0`; the three theorems are applied |

Meaning: Lemma `lem:gradient` is checked at every point for trigonometric `H` with
hypotheses only on `H` and on the spectrum at the point. Since `E(k)` and `ψ(k)` are
pinned inside the existential, the statement is not met by a dummy field; and
`GradientTrig.lem_gradient_trig` gives the same bound for any other admissible field.
Remarks: existence uses only simplicity at the point (in finite dimension simple implies
isolated); analytic perturbation theory is not needed, `C¹` suffices; realness of `E` uses
Hermiticity at nearby points. Not covered: that the eigenvalue stays simple away from
`k₀`, a size for the neighbourhood, the supremum clause `Λ² ≤ d²/(2r²)`, and the paper
form (`PaperForm.lem_gradient` still takes the field as a hypothesis; the two files were
written in parallel).

Check: `lake build` on the Colab VM that holds the import (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the third addendum build):
`LAKE_END exit=0 errors=0`, sha256
`1e106e96984cdaf6d9a6f2b7bd22ee834749a78f6260e927be656d12e8944227` MATCH. Control (one
lake module, two edits): `E(k₀) = E₀ → E(k₀) = E₀ + 1` in `exists_eigen_field_gauge`
(rejected, error at line 195) and `2D² → 4D²` in `lem_gradient_trig_closed` (rejected,
error at line 284).

## Qgeo/GaugeFree.lean (added after the aggregate build; see the third addendum at the end)

Imports `Qgeo.BernsteinMatrix`, `Qgeo.GradientFull`, `Qgeo.GradientTrig`. Paper: `main.tex`
line 115 (`tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²` for a local unit eigenvector) and the projector forms
`app_three_band.tex` line 22, `app_rigidity.tex` line 29. The Lean quantity `trg` is
written with a chosen eigenvector field; this file shows it does not depend on the choice
and equals the projector expression.

| Lean | Statement |
|---|---|
| `trg_smul_field`, `trg_phase` | multiplying `ψ` by a differentiable complex factor of modulus 1 at `k` (in particular `e^{iφ}`) does not change `trg` at `k`; needs `‖ψ(k)‖ = 1` at the point only |
| `trg_same_line` | two fields, unit near `k` and differentiable at `k`, spanning the same line near `k`, give the same `trg` |
| `trgP`, `trg_eq_trgP`, `trg_eq_trgP_rankOne` | `trgP P k = ½(tr((∂ₓP)²) + tr((∂ᵧP)²))` with `fderiv`; if `P = |ψ⟩⟨ψ|` near `k` for a field unit near `k`, then `trg = trgP P k`, with factor 1 |
| `fderiv_proj_apply_self` | `(∂ᵥP)ψ = Q∂ᵥψ` |
| `lem_gradient_proj`, `lem_gradient_trig_proj` | Lemma `lem:gradient` with the conclusion in `P` only: `trgP P k` is real and at most `d²W²/(2D²)` |
| `rot_trgP`, `rot_proj_bound`, `trig_proj_bound`, `rot_phase_hyps`, `rot_line_hyps` | instances on the rotating family; `trgP = 1/4` there, so the identity is not `0 = 0` |

Meaning: the normalisation of `trg` is the paper's (factor 1 against the `½ tr((∂P)²)`
form), and the gradient bound is a statement about the band projector. The projector
theorems still take a local unit eigenvector field in their hypotheses (its existence is
`EigenField.exists_eigen_field`; the two files were written in parallel). Not covered: the
Hilbert Schmidt norm form of `app_rigidity.tex` line 29 (equal to the trace form because
`∂P` is Hermitian, not proved here).

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the third addendum build):
`LAKE_END exit=0 errors=0`, sha256
`4980122b339cc1b59f58b89668892394bb8de9b52b7a74632374f6612828077c` MATCH. Controls (lake
modules): `trg = trgP → trg = 2·trgP` in `trg_eq_trgP` (rejected, error at line 266) and,
in a separate run, `2D² → 4D²` in `lem_gradient_trig_proj` (rejected, error at line 321).

## Qgeo/GradientClosed.lean (added after the aggregate build; see the third addendum at the end)

Imports `Qgeo.PaperForm`, `Qgeo.EigenField`, `Qgeo.GaugeFree`. Paper: `main.tex`, Lemma
`lem:gradient` (lines 692 to 697) with the definitions at lines 100 to 124. This is the
final Lean form of the lemma: it joins the paper hypotheses (`PaperForm`), the existence of
the eigenvector field (`EigenField`) and the projector form (`GaugeFree`). It supersedes
the remark in the `PaperForm` section that the field is still a hypothesis.

| Lean | Statement |
|---|---|
| `lem_gradient_closed`, `lem_gradient_closed_through` | for `M : RangeDHam N d`, a point `k`, `E₀` simple with unit eigenvector `ψ₀` and gap `D > 0` (`IsolatedSimple`): (a) a local differentiable unit eigenvector field through `(E₀, ψ₀)` exists; (b) every local differentiable eigenvector field of `E₀`, unit at `k`, has `tr g(k) ≤ d²W²/(2D²)` |
| `gap_le_width`, `W_pos`, `r_mem` | for `N ≥ 2`: `D ≤ W`, `W > 0`, `0 < D/W ≤ 1` (line 108) |
| `lem_gradient_closed_ratio` | the form `d²/(2r²)`, `r = D/W`, for `N ≥ 2` |
| `IsBandProj`, `lem_gradient_proj_closed` | a local eigenprojector `P` of `E₀` exists with `P(k) = |ψ₀⟩⟨ψ₀|`, and for every such `P`: `½ Σᵢ tr((∂ᵢP)²)` is real and at most `d²W²/(2D²)` |
| `IsTrG`, `lem_gradient_sup` | "Hence `Λ² ≤ d²/(2r²)`" (line 121): if every `k` carries a simple eigenvalue with gap at least `D` (pointwise choices, no continuity), a pointwise `tr g` function exists and every such function has supremum at most `d²W²/(2D²)` |
| `lem_gradient_sup_proj` | the same for a globally given `P` that is a local eigenprojector at every `k` (this `P` is a hypothesis: a conditional extra) |
| `Hrot_isolated`, `closed_applied`, `proj_applied`, `gap_sharp`, `sup_applied` and others | the rotating model satisfies all hypotheses at every `k`; each theorem is applied; `D = W = 2` there, so `D ≤ W` is attained |

Meaning: Lemma `lem:gradient`, including its "Hence" clause, is checked for a range `d`
Hamiltonian with only the paper's hypotheses. Differences in reading, none a false
statement in the paper: the pointwise bound needs the gap only at the point; `E₀` is any
simple eigenvalue with the gap, not tied to a band index; `r ≤ 1` needs `N ≥ 2` (for
`N = 1` there is no other eigenvalue and `D ≤ W` fails); `Λ²` is bounded as a supremum,
attainment is not claimed; the constant is not shown to be sharp. That all local fields
give the same `tr g` is in `SimpleNearby`.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the third addendum build):
`LAKE_END exit=0 errors=0`, sha256
`e25bb4bf1f5ffb0280e5c051c6e88e9fc13662856d2cf55f22fdc2464a260165` MATCH. Control (one
lake module, three edits): `2D² → 4D²` in `lem_gradient_closed` (rejected, line 149),
`D ≤ W → 2D ≤ W` in `gap_le_width` (rejected, line 202), `2D² → 4D²` in `lem_gradient_sup`
(rejected, line 333).

## Qgeo/SimpleNearby.lean (added after the aggregate build; see the third addendum at the end)

Imports `Qgeo.EigenField`, `Qgeo.GaugeFree`, `Qgeo.GradientFull`. Paper: `main.tex` lines
102 to 105 (isolated band) and 113 to 115 ("`P(k)` the eigenprojector of the band, `ψ` a
local unit eigenvector"). The paper treats the quantum metric as a property of the band;
this file proves what that needs: the eigenvalue stays simple near the point, the branch is
unique, and every admissible local field gives the same `tr g`.

| Lean | Statement |
|---|---|
| `gap_perturb`, `stable_isolated`, `stable_simple`, `stable_dist` | `H` continuous at `k₀`, Hermitian near `k₀`, `IsolatedSimple` at `k₀` with `D > 0`, `(E, ψ)` a continuous unit eigenpair near `k₀` through `(E₀, ψ₀)`. Then for every `D' < D`, near `k₀`: the eigenspace of `H(k)` at `E(k)` is `span{ψ(k)}` and the rest of the spectrum stays at distance at least `D'` |
| `branch_unique` | a second eigenpair `(E', χ)` near `k₀` with `E'(k₀) = E₀`, `E'` continuous at `k₀`, `χ ≠ 0`: near `k₀`, `E' = E` and `χ(k) = u·ψ(k)` |
| `trg_unique` | two differentiable unit eigenvector fields whose eigenvalues pass through `E₀` have the same `trg` at `k₀` |
| `band_trg_well_defined`, `band_trg_well_defined_simple` | for `H` of class `C¹` at `k₀`: there is a number `t` such that a differentiable unit eigenvector field through `(E₀, ψ₀)` exists with `trg = t`, and every differentiable unit eigenvector field whose eigenvalue passes through `E₀` has `trg = t`; the second version assumes only simplicity at `k₀` |
| `exists_pos_gap`, `stable_simple_of_simple` | a simple eigenvalue of a Hermitian matrix has some positive gap; the simplicity clause needs Hermiticity at `k₀` only |
| `rot_hyps`, `rot_second_hyps`, `rot_stable`, `rot_branch`, `rot_band_defined`, `rot_band_value` | the rotating family at `0`, with a second field `e^{ik_x}ψ`; every admissible field there gives `tr g(0) = 1/4` |

Meaning: `tr g(k₀)` of an isolated simple band is a well defined number in Lean, so the
bounds of `GradientClosed` are statements about the band and not about a chosen field.
Remarks: nearby one gets every `D' < D`, not `D` itself; no size of the neighbourhood is
given; that the branch is the paper's `n`-th ordered eigenvalue is not stated. The writer's
example that Hermiticity at `k₀` cannot be dropped is a hand computation, not in Lean.

Check: `lake build` on the Colab VM that holds the imports (the writer's VM, so the build
line is a cache replay; the file is compiled fresh in the third addendum build):
`LAKE_END exit=0 errors=0`, sha256
`e149eaac203bbecb17608ab19d622232ff3f4c61c907bb6b3b1bcf3f2631d77a` MATCH. Control (one
lake module, two edits): `D' → D + 1` in `stable_isolated` (rejected, error at line 225)
and `trg = t → trg = t + 1` in `band_trg_well_defined` (rejected, error at line 414).

## Third addendum (five last modules, and a probe of all 45)

`PaperForm`, `EigenField`, `GaugeFree`, `GradientClosed` and `SimpleNearby` were written
last. Their artifacts and those of `Batch3All` (now importing all 45 modules) were deleted
on the same Colab VM and the six were compiled again in one `lake build`, 2026-12-14, from
LF sources:

```
AGG_END mode=fresh exit=0 time=131s errors=0
```

After that a probe on the VM (no build) compared, for all 45 modules and `Batch3All`, the
sha256 of the source on the VM with the LF source of this checkout and checked that the
`.olean` exists: 46 of 46 match. So the 45 modules of this file compile together, from
exactly the sources committed here, and no two declare the same name. The `Batch3All` rows
of the earlier tables are those of the 34, 38 and 40 import versions; the current file is
the row below.

Where to start reading: `Qgeo/PaperForm.lean` and `Qgeo/GradientClosed.lean` state Lemma
`lem:bernsteinmatrix`, Lemma `lem:gradient` and Lemma `lem:G` of the paper with the paper's
own hypotheses.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `PaperForm` | `8204284c645359e7d9381de4063c6b4f0f927ccf702f44b02670c2905d099858` | LF | FRESH |
| `EigenField` | `5f32e9ff7968331be6203feee1692323063cc55259771b4f4c73c50684050b4d` | CRLF | FRESH |
| `GaugeFree` | `ecd2647f342ab721530e236536cf45c1a5ef5656e599d1271d4a423656374528` | CRLF | FRESH |
| `GradientClosed` | `22451303f3cbba973be58a3dddab0a99ceb5b1de74913efffe37df0e979498e0` | CRLF | FRESH |
| `SimpleNearby` | `e149eaac203bbecb17608ab19d622232ff3f4c61c907bb6b3b1bcf3f2631d77a` | LF | FRESH |
| `Batch3All` | `4cd2b8b54f7f3ac027d8f1a2ad729740b2f6dc0c783a61b9982dc998dbd22dd1` | LF | FRESH |

## Qgeo/CorollariesClosed.lean (added after the third addendum; see the fourth addendum at the end)

Superseded note: the abstract `lam` of the theorems below can be taken to be `λ_π` by
`LambdaPi.corR2_lambdaPi` and `LambdaPi.logbound_range_lambdaPi`, and "one chosen `TG`" is
no choice: `BandMetric.Band_Lsq_eq` shows `Lsq` depends only on the model and `E₀`.

Imports `Qgeo.Corollaries`, `Qgeo.GradientClosed`, `Qgeo.PaperForm`. Paper: `main.tex`,
`cor:R2` (lines 279 to 286), second display of `prop:logbound` (lines 288 to 292), `cor:S1`
(lines 309 to 311), `cor:R3` (lines 315 to 317). `Qgeo.Corollaries` proves the deduction
steps with every parent a hypothesis on real numbers. Here the range `d` halves are stated
for a band of a range `d` Hamiltonian, and the gradient bound `Λ² ≤ d²/(2r²)` and `r > 0`
are proved (from `GradientClosed`), not assumed. CONDITIONAL: the main theorems of the paper
used by each corollary are still hypotheses, and `T` is an abstract real number (or a real
function on bands) tied to the band only through those hypotheses.

`Band N d` bundles `M : RangeDHam N d`, `D > 0`, at every `k` a simple eigenvalue with unit
eigenvector and gap at least `D`, and a pointwise `tr g` function `TG` (`IsTrG`).
`Lsq = ⨆ k, TG k`, `r = D / M.W`.

| Lean | Statement | Parent still assumed |
|---|---|---|
| `corR2_range`, `corR2_range_unbundled` | `T ≥ (2c/d²) r²` | first statement of `cor:R2`, as `c ≤ T·Λ²` (or `c/Λ² ≤ T` with `Λ² > 0`) |
| `corR2_range_of_thmR` | the same | `thm:R` (`c λ² ≤ T`) and `lem:lambdapi` (`1 ≤ λ√Λ²`), `λ` an abstract real |
| `logbound_range`, `logbound_range_unbundled` | `T ≥ 2c₀ r² / (d² log(πe d²/r²))` | first display of `prop:logbound` (line 289) and `lem:lambdapi` (`1 ≤ λ√Λ²`, `λ < π`) |
| `corS1_range`, `corS1_range_liminf` | for every `ε > 0` there is `r_ε > 0` with `T ≥ (2/(πd²) − ε) r²` for `r ≤ r_ε` | `thm:S` second display along sequences with `T_j → 0`, and `T ≥ 0` on the class |
| `corR3_range` | for every `K` there is `r_K > 0` with `T ≥ K r²` for extremal bands with `r ≤ r_K` | `c ≤ TΛ²` on the class and `thm:D` |
| instances on `Mrot` | every theorem applied with all hypotheses holding together | consistency of the Lean hypotheses only (`Mrot` has `C = 0`) |

Allowed wording: "the deduction of the range `d` forms of `cor:R2`, the logarithmic bound,
`cor:S1` and `cor:R3` from the paper's main theorems is checked in Lean, with Lemma
`lem:gradient` proved and the main theorems assumed". Not allowed: that these corollaries
are proved in Lean.

Remarks. `Λ² > 0` is not derivable here (no Chern number in Lean), so the parents are
stated in the cleared form `c ≤ TΛ²`, which implies it. The class `|C| = 1` is an abstract
predicate. Lean's `r = D/W` uses any gap lower bound `D` and any spectral interval length
`W`, so it is at most the paper's `r`; for `cor:R2` and the logarithmic bound this gives the
paper's bound at a smaller `r`, and in `cor:S1`, `cor:R3` the condition `r ≤ r_ε` is then
also about this smaller `r`. `Λ²` is the supremum of one chosen pointwise `tr g`; by
`SimpleNearby.band_trg_well_defined` the value at each point does not depend on the field,
but this file does not use that and assumes the parents for every choice. `cor:R3` does not
use the gradient lemma.

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the fourth addendum build): `LAKE_END exit=0 errors=0`, sha256
`2461dcd14d100db45c04c9f8d62f5558630c710d6a560ce1cf2369d8a58c9a21` MATCH. Control (one lake
module, two edits): constant `2c → 4c` in `corR2_range` (rejected, line 156) and `2c₀ → 4c₀`
in `logbound_range` (rejected, line 190).

## Qgeo/ThreeBandGradient.lean (added after the third addendum; see the fourth addendum at the end)

Imports `Qgeo.ThreeBand`, `Qgeo.ThreeBandWidth`, `Qgeo.ThreeBandLemmas`,
`Qgeo.GradientClosed`, `Qgeo.PaperForm`, `Qgeo.SimpleNearby`. Paper: `main.tex`, the three
band model (lines 351 to 353, Theorem `thm:three`(a) line 363) as an instance of the general
range `d` theory (lines 100 to 124, Lemma `lem:gradient` line 693). Until this file the
general theory was applied only to toy instances.

| Lean | Statement |
|---|---|
| `C3`, `boxE_C3`, `C3_values`, `C3_hop` | hopping matrices `c_R`, `|R|∞ ≤ 1`, with `Σ c_R e^{ik·R} = ThreeBand.H μ κ ρ` (the same model, not a second one), written out, and `c_{−R} = c_R†` |
| `Mexact`, `W_bounds` | the model as `RangeDHam 3 1` with `a = min_k E₁`, `W = Wtot = max_k E₃ − min_k E₁` (the paper's `W`); `4(κ+1)μ ≤ W₀ ≤ W ≤ W₀ + 2ρ` and `W ≤ 4(κ+1)μ + 2√2 + 2ρ` |
| `isolated_middle_H`, `isolated_middle`, `isolated_middle_V` | for `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁`: at every `k` the middle eigenvalue `E₂` is simple and every other eigenvalue is at distance at least `ρ` (`IsolatedSimple`); eigenvector the normalised `Vvec` where it does not vanish and `e₀` at `k = 0` |
| `middle_gradient`, `middle_gradient_explicit` | at every `k`: a local differentiable unit eigenvector field of `E₂` exists, and every such field has `tr g(k) ≤ W²/(2ρ²)`; also with `W` replaced by `4(κ+1)μ + 2√2 + 2ρ` |
| `IsTrGH`, `middle_gradient_sup`, `middle_gradient_sup_explicit` | a pointwise `tr g` function of the middle band exists and every one has `⨆ₖ tr g ≤ W²/(2ρ²)` |
| `rho_le_W`, `instance_applied` | `ρ ≤ W`; all hypotheses hold at `μ = 1`, `κ = 2`, `ρ = 1/4` |

Meaning: Lemma `lem:gradient` with `d = 1`, `D = ρ` holds for the middle band of the paper's
three band model with no hypothesis beyond those of `ThreeBand.middle_gap`. The zero of
`Vvec` at `k = 0` is no obstacle, since the general theory needs isolation only pointwise
with any pointwise eigenvector. Not in Lean: the Chern number and parts (b), (c), (d) of
`thm:three`; attainment of the maximum; sharpness. The bound is weak for this model
(`W ≥ 4(κ+1)μ` while `ρ ≤ ρ₁` is small); that is a remark, not a defect.

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the fourth addendum build): `LAKE_END exit=0 errors=0`, sha256
`ff313c04ed8efa58d9e42040bdfb7e857ba07db931138e6db0f1b582c647dda3` MATCH. Control (one lake
module, three edits): `H(x,y) → H(y,x)` in `boxE_C3` (rejected, line 254), gap `ρ → 2ρ` in
`isolated_middle` (rejected, line 488), `2ρ² → 4ρ²` in `middle_gradient` (rejected; this
edit was also run alone, see the fourth addendum).

## Qgeo/TwoBandMetric.lean (added after the third addendum; see the fourth addendum at the end)

Imports `Qgeo.TwoBand`, `Qgeo.GaugeFree`, `Qgeo.GradientFull`, `Qgeo.BernsteinMatrix`,
`Qgeo.Densities`. Paper: `main.tex` lines 113 to 124, the identity `tr g = |∇n|²/4` for a two
band model `H = h₀ + h·σ`, `n = h/|h|`. This links the `tr g` of the gradient lemma
(`trg`, `trgP`) to the quantity the two band theorems integrate.

| Lean | Statement |
|---|---|
| `dn`, `gradSq`, `Pn`, `dn_eq` | `|∇n|² = |∂ₓn|² + |∂ᵧn|²` with Mathlib's `fderiv`; `Pn = (1 + n·σ)/2` as an operator on `ℂ²` |
| `trgP_Pn`, `trgP_Pn_sphere`, `trgP_Pn_neg` | for `n` differentiable at `k`: `½ Σᵢ tr((∂ᵢP)²) = |∇n|²/4` for `P = (1 ± n·σ)/2`; `|n| = 1` is not needed for the identity |
| `Pn_eq_Pplus` | for `|n| = 1`, `Pn` is `TwoBand.Pplus`, a projector |
| `trg_eq_gradSq` | a differentiable unit field `ψ` with `|ψ⟩⟨ψ| = (1 + n·σ)/2` near `k` has `trg = |∇n|²/4` |
| `nOf`, `nOf_diff`, `Pn_nOf`, `Pn_nOf_spec`, `Pn_nOfm`, `Pn_nOfm_spec` | for `h` differentiable with `h(k) ≠ 0`: `n = h/|h|` is differentiable, `Pn n = Pplus h`, idempotent, `H·P = (h₀ + |h|)·P`, and `h₀ + |h|` is in the spectrum; the same for the lower band |
| `trg_upper`, `trg_lower` | `ψ` unit with `|ψ⟩⟨ψ| = Pplus h` (or `Pminus h`): `tr g = |∇(h/|h|)|²/4` |
| `gradSq_eq_densities` | for `n = (n1,n2,n3)∘w`: `gradSq n = Densities.gradSq w` |
| `rot_trg`, `rot_upper`, `rot_lower`, `rankOne_ψrot`, `densities_hyps` | `n = (sin kₓ, 0, cos kₓ)`: `|∇n|² = 1` and `tr g = 1/4`, the value computed directly from the eigenvector in `GaugeFree.rot_trgP` |

Meaning: the normalisation of line 124 is confirmed, factor `1/4`, no mismatch. Not in Lean:
that an arbitrary unit eigenvector of the band spans the range of `(1 ± n·σ)/2` (taken as the
hypothesis `|ψ⟩⟨ψ| = P`, the definition at line 113), and the integral step
`T = (1/8π)∫|∇n|² − 1`.

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the fourth addendum build): `LAKE_END exit=0 errors=0`, sha256
`47aaddcf54f529de58597a0c7ae0878509d47d617107878671c57064aeeedcc2` MATCH. Controls: factor
`1/4 → 1/2` in `trgP_Pn` (rejected, line 158); factor `1/4 → 1/2` in `trg_eq_gradSq`, run
alone because together with the first edit the pair is consistent (rejected, line 204).

## Fourth addendum (three last modules, and a probe of all 48)

`CorollariesClosed`, `ThreeBandGradient` and `TwoBandMetric` were written last. Their
artifacts and those of `Batch3All` (now importing all 48 modules) were deleted on the same
Colab VM and the four were compiled again in one `lake build`, 2026-12-14, from LF sources:

```
AGG_END mode=fresh exit=0 time=98s errors=0
```

After that a probe on the VM (no build) compared, for all 48 modules and `Batch3All`, the
sha256 of the source on the VM with the LF source of this checkout and checked that the
`.olean` exists: 49 of 49 match. So the 48 modules of this file compile together, from
exactly the sources committed here, and no two declare the same name. The `Batch3All` row of
the third addendum is the 45 import version; the current file is the row below.

Single edit controls run alone (a combined control can hide one edit behind another):
`ThreeBandGradient`, `2ρ² → 4ρ²` in `middle_gradient`: rejected, error at line 539.
`TwoBandMetric`, `1/4 → 1/2` in `trg_eq_gradSq`: rejected, error at line 204.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `CorollariesClosed` | `7b7a4564ddc4c4b28164e547c0b09460f02d5cffe7c4a25458001fa028a0c41d` | CRLF | FRESH |
| `ThreeBandGradient` | `2cc82c1d30f1dcb3bdd69536f8e75557db20e19299fac2a381509f7d04c59e80` | CRLF | FRESH |
| `TwoBandMetric` | `013eca47c5d9493a876d627a2b847082fe99e245f998fe8337fd30e5afc21809` | CRLF | FRESH |
| `Batch3All` | `a6b71f355c216dc16758abb9cc87a0a01d7fbd05999b7a820fe2cd898719f3e4` | LF | FRESH |

## Qgeo/BandMetric.lean (added after the fourth addendum; see the fifth addendum at the end)

Superseded note: for extremal bands the continuity and periodicity of `E₀` assumed below
are proved in `Qgeo/ExtremalBand.lean`, and the argument called "on paper" below (a
continuous `E₀` is periodic) is `ExtremalBand.periodic_of_continuous`. For interior bands
the assumptions remain.

Imports `Qgeo.GradientClosed`, `Qgeo.SimpleNearby`, `Qgeo.CorollariesClosed`. Paper:
`main.tex` lines 100 to 124, "`tr g(k)` of the band" and "`Λ² = max_k tr g`". Before this
file Lean had a predicate (`IsTrG`) and a bound for every function satisfying it; it did not
know that the band has one `tr g` function, nor that the maximum exists.

| Lean | Statement |
|---|---|
| `isTrG_unique`, `trgBand`, `trgBand_spec`, `band_trg_existsUnique`, `trgBand_eq_field` | under the hypotheses of `lem_gradient_sup` there is exactly one function with `IsTrG M E₀`; `trgBand M E₀` is that function, and every admissible local field at `k`, in any gauge, computes `trgBand k` |
| `LsqBand`, `LsqBand_le`, `LsqBand_le_ratio` | `Λ² = ⨆ₖ trgBand k ≤ d²W²/(2D²)`, and `≤ d²/(2r²)` for `N ≥ 2` |
| `Band_TG_eq`, `Band_Lsq_eq`, `Band_Lsq_congr` | for every `CorollariesClosed.Band`: its `TG` is `trgBand` and its `Lsq` is `LsqBand`; two `Band`s with the same model and the same `E₀` have the same `Λ²` |
| `Hop_periodic_x`, `Hop_periodic_y`, `trgBand_translate`, `trgBand_periodic` | `H` is `2π` periodic in both variables; if `E₀` is, so is `trgBand` |
| `exists_C1_field` | near a simple eigenvalue of a `C¹` Hermitian family there is a unit eigenvector field that is `C¹` on a neighbourhood |
| `trgBand_continuousAt`, `trgBand_continuous` | if `E₀` is continuous, `trgBand` is continuous |
| `LsqBand_isMax` | if `E₀` is continuous and `2π` periodic in both variables, the supremum is attained at a point of `[0, 2π]²`: the paper's `max_k` |
| `trg_ψrot`, `rot_trgBand`, `rot_LsqBand`, `rot_Lsq_congr`, `rot_isMax`, `C1_field_rot` | rotating model: `trgBand` is the constant `1/4`, `Λ² = 1/4`, in two different gauges |

Meaning: `tr g` and `Λ²` of a band are well defined objects in Lean, and `Λ²` is a maximum.
What is assumed and not derived: continuity and periodicity of the band energy `E₀`. They
hold for the paper's sorted `E_n`, but Lean does not identify `E₀` with `E_n`. The writer's
example (hand computation, not in Lean) that they cannot be dropped: for `N ≥ 3`, a pointwise
choice `E₀` that switches between two isolated simple bands satisfies every hypothesis of
`lem_gradient_sup` and its `tr g` jumps. So "isolated simple at every `k`" is not yet
"band `n`". Also not in Lean: that a continuous `E₀` is automatically periodic (argument on
paper by the writer).

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the fifth addendum build): `LAKE_END exit=0 errors=0`, sha256
`7e3551e79fb633d7683967ff20030025759370875eb0ac6c4ef1860de7fe4a8d` MATCH. Control (one lake
module, three edits in independent declarations): `TG = TG' → TG = TG' + 1` in
`isTrG_unique` (rejected, line 105), `2D² → 4D²` in `LsqBand_le` (rejected, line 159),
`Λ² = tr g(k₀) → tr g(k₀) + 1` in `LsqBand_isMax` (rejected, line 568, inside its proof).

## Qgeo/LambdaPi.lean (added after the fourth addendum; see the fifth addendum at the end)

Superseded note: the items listed below as not in Lean (construction of the disc energy
from a density, its joint continuity, the Fubini computation of the mean) are proved in
`Qgeo/DiscEnergy.lean`. Still open: that `tr g` of a band is such a density, and `T ≥ 0`.

Imports Mathlib and `Qgeo.CorollariesClosed`. Paper: `main.tex`, Lemma `lem:lambdapi` (lines
699 to 704), with the definition of `λ_π` at line 121 ("the smallest radius of a disc that
carries `∫ tr g = π`"). CONDITIONAL: the disc energy is an abstract function
`E : ℝ × X → ℝ` (radius, centre in a compact space `X`), and three of its properties are
hypotheses, each a sentence of the proof at line 703.

| Lean | Statement |
|---|---|
| `piRadii`, `lambdaPi`, `Estar` | `λ_π = inf {ρ ≥ 0 : ∃ c, E(ρ,c) = π}` (the definition of line 121), `E*(ρ) = sup_c E(ρ,c)` |
| `lem_lambdapi` | hypotheses: (1) `E` continuous in `(ρ,c)`; (2) `E(ρ,c) ≤ πρ²Λ²` for `ρ ≥ 0`; (3) the mean of `E(π,·)` over a probability measure equals `(π³/4π²)·2π(1+T)`, and `T ≥ 0`. Conclusion: the infimum is a minimum, `0 < λ_π < π`, and `1 ≤ λ_π·√Λ²` |
| `lambdaPi_centre`, `Lsq_pos`, `one_le_lambdaPi_sq_mul` | a disc of radius `λ_π` carrying exactly `π` exists; `Λ² > 0` follows; `1 ≤ λ_π²Λ²` |
| `lambdaPi_isLeast_Estar`, `lt_pi_of_lt_lambdaPi` | `λ_π` is also the least `ρ ≥ 0` with `E*(ρ) = π` (the set the paper's proof uses); smaller discs carry less than `π` |
| `mean_value_arith`, `mean_gt_pi`, `two_div_pi_lt_one_add`, `big_of_mean` | `(π³/4π²)·2π(1+T) = (π²/2)(1+T) > π` as soon as `1 + T > 2/π`; maximum at least the mean |
| `corollaries_form`, `logbound_range_lambdaPi`, `corR2_lambdaPi` | the forms used by `Corollaries`; `lam := λ_π` fed into `CorollariesClosed.logbound_range` and `corR2_range_of_thmR` |
| `Econst`, `lambdaPi_Econst`, `Econst_instance` | `E(ρ,c) = ρ²/2` on the torus: all hypotheses hold, `λ_π = √(2π)`, and `λ_π·√Λ² = 1` (equality in `λ_π ≥ 1/Λ`); a consistency instance, not a band |
| `discEnergy_le` | for `0 ≤ f ≤ Λ²` on `ℂ` and Euclidean discs: `∫_{D_ρ(c)} f ≤ πρ²Λ²` (hypothesis (2) for a density on the plane; not yet connected to the torus) |

Allowed wording: "Lemma `lem:lambdapi` is checked in Lean from three stated properties of
the disc energy". Not in Lean: the construction of the disc energy from `tr g` on the torus,
its joint continuity, the Fubini and translation invariance computation of the mean, `T ≥ 0`.

Remarks on the proof at line 703, none a false statement: monotonicity of `E*` is stated
but not needed; `Λ > 0` is not an input, it follows (with `λ_π < π` even `Λ² > 1/π²`); the
definition takes the minimum over radii of discs carrying exactly `π` while the proof takes
it over `{ρ : E*(ρ) = π}`, and that these have the same least element needs attainment of
the maximum over centres and the intermediate value theorem at a fixed centre; the strict
`> π` needs only `1 + T > 2/π`. The writer's sharper bound `λ_π ≤ √(2π/(1+T))` is an
observation, not proved.

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the fifth addendum build): `LAKE_END exit=0 errors=0`, sha256
`9336050ba22dff36ab44fac103c24621f5f8af05c6c2029763ec3aaae848a452` MATCH. Control (one lake
module, two edits): `λ_π < π → λ_π < π/2` in `lem_lambdapi` (rejected, line 270) and
`λ_π = √(2π) → √(3π)` in `lambdaPi_Econst` (rejected, line 375).

## Qgeo/QConstants.lean (added after the fourth addendum; see the fifth addendum at the end)

Imports Mathlib only. Paper: `main.tex`, Theorem `thm:Q` (line 452, `C_Q = 2.4×10¹⁸`) and
the numeric steps of its proof and of `lem:QB`, `lem:QC`, `prop:QD`, `lem:QZ`, `prop:QE`
(lines 890 to 965). ARITHMETIC ONLY: every analytic input (flux identity, Stokes, Young,
Cauchy Schwarz, polar coordinates, the limits "for large `j`", the identity (Q11)) is a
hypothesis of the step that uses it. 59 statements in the order of the paper.

| Lean | Paper step |
|---|---|
| `vartheta_a`, `vartheta_b`, `K_a_le`, `K_b_le`, `K_values`, `Kfun_mono` | fixed data, line 924: `ϑ ≤ 400`, `K_a ≤ 1361600`; `ϑ ≤ 8`, `K_b ≤ 576` |
| `QB_first`, `QB_identity`, `QB_pointwise_second`, `QB_K`, `QB_chi` | `lem:QB`, the constants `ϑ + 1`, `K = 2/τ₁² + 8ϑ² + 4ϑ`, `4 + 2ϑ` |
| `QC_kernel`, `QD_tA`, `QD_S`, `QD_onB`, `QD_offB`, `QD_CB`, `CB_bounds`, `CB_exact_lower` | `lem:QC`, `prop:QD`: kernel norm `4R`, `392πK_aT`, `C_B = 3136πK_a ≤ 1.3415×10¹⁰ ≤ 1.35×10¹⁰` |
| `QZ_far`, `QZ_supA`, `QZ_radial`, `QZ_L2_rational`, `QZ_sqrt16pi`, `QZ_E_L2`, `QZ_L2` and others | `lem:QZ`: `|κ−α| ≥ |κ|/5`, `3.2²·25π/16 = 16π`, `7.1 + 21K_ζλ` |
| `QE_tB`, `QE_numbers` | `prop:QE` |
| `thmQ_energy`, `step3_numbers`, `step3`, `step5_Eterm`, `step5`, `CH_exact_le`, `step6_eps`, `step6_proj`, `step6_assembly` | proof of `thm:Q`, steps 3 to 6: the formula for `C_H` and `C_H ≤ 2.0388×10⁷` from the exact `C_B` |
| `final_paper`, `final_referee`, `final_exact`, `rescale` | final coefficient `2C_B + 2π·3.2²·8·3.3²C_H²`: at most `2.4×10¹⁸` from the printed pair, at most `2.330×10¹⁸` from the referee pair and from the exact chain |
| `CH_from_rounded_CB_gt`, `CH_from_referee_CB_gt`, `final_from_paper_rounded_gt` | what does not follow, see below |
| `lip52_reconstruction`, `lip52_value` | a reconstruction by the writer of the Lipschitz constant `52` of step 3 (`ϑ/σ₁ + 1/σ₁ + 1/σ₁² = 32 + 4 + 16`); the paper gives no derivation |

Result: no numeric step of the proof fails, and `C_Q = 2.4×10¹⁸` follows from the stated
steps. The referee's `2.330×10¹⁸` is reproduced from the exact chain (exact value about
`2.32989×10¹⁸`). Three rounding remarks, none changes the theorem: (1) `C_H ≤ 2.04×10⁷`
holds for the exact `C_B = 3136πK_a` but does not follow from the printed rounded bound
`C_B ≤ 1.35×10¹⁰` (that gives about `2.0453×10⁷`); (2) the referee's `C_H ≤ 2.0388×10⁷`
likewise follows from the exact `C_B`, not from the referee's rounded `1.3415×10¹⁰`; (3) the
printed pair `(1.35×10¹⁰, 2.04×10⁷)` gives about `2.3327×10¹⁸`, above `2.330×10¹⁸` and below
`2.4×10¹⁸`. Not turned into statements: (Q11) itself, `|h_j| ≥ 1/2`, `|∂_κ η| ≤ 1`, the
factor `π` of step 4 (residues), step 7 (limits); `K_ζ` is never computed in the paper and
stays a parameter. Most non-vacuity instances are degenerate (all zero); those for `K`,
`C_B`, `C_H` and the final coefficient use the real maxima.

Check: `lake build` on the Colab VM: `LAKE_END exit=0 errors=0`, sha256
`64496ec1ab0cb7cd95652886196e12c0fea41e72cfae72483346f417da79c7d1` MATCH. Controls:
`C_H ≤ 2.0388×10⁷ → 2.0387×10⁷` in `CH_exact_le` (rejected, line 601), `2.4×10¹⁸ →
2.3×10¹⁸` in `final_paper` (rejected, line 690), `2.330×10¹⁸ → 2.329×10¹⁸` in `final_exact`,
run alone (rejected, line 731).

## Qgeo/QBLemma.lean (added after the fourth addendum; see the fifth addendum at the end)

Imports Mathlib and `Qgeo.ChartFormulas`. Paper: `main.tex`, Lemma `lem:QB` (lines 911 to
916), in the setting of `lem:Q0` (line 883), the cut off pair (line 890) and the weighted
flux identity `lem:QA` (lines 892 to 900). CONDITIONAL on one analytic hypothesis: the flux
identity `lem:QA` with zero defect, as an equation between integrals.

| Lean | Statement |
|---|---|
| `F_eq_two_mul`, `F_ge_neg_two_ez` | `F = 2(e_z̄ − e_z)` and `F ≥ −2e_z`, with `F = −2 Im⟨∂ₓψ|Q|∂ᵧψ⟩` as in `Qgeo.Densities` |
| `tq_le_ez` | `t³|q|² ≤ e_z` everywhere (`lem:Q0`(2), also where `⟨e,ψ⟩ = 0`) |
| `first_pointwise` | `2θ' t³|q|² − χF ≤ 2(ϑ+1) e_z` |
| `dzV`, `norm_second_term_sq`, `dzV_sq_le`, `hasDerivAt_Ve`, `wirtinger_Ve`, `Pe_div_t` | `∂_z V_e = θ'(∂_z t)Y + θ ∂_z Y` is the Wirtinger derivative of `V_e = θ(t)Pe/t`; `|θ'(∂_z t)Y|² = θ'² t³|p̄+q|²`; `|∂_z V_e|² ≤ 2e_z/τ₁² + 4ϑθ' t³|p|² + 4ϑ² e_z` |
| `QB_integrated` | over any measure space, with integrability of `e_z`, `χF`, `θ't³|p|²`, `θ't³|q|²` and the flux identity as hypotheses: `∫θ'(t)t³|p|² ≤ (ϑ+1)∫e_z` and `∫|∂_z V_e|² ≤ (2/τ₁² + 8ϑ² + 4ϑ)∫e_z` |
| `CutoffPair`, `bddAbove_deriv`, `QB` | the same for a cut off pair as defined at line 890, `θ' = deriv θ`, `ϑ = sup θ'` |
| `K_values` | `K(1/200, 400) = 1361600`, `K(1/4, 8) = 576` (line 924) |
| `pointwise_instance`, `integrated_instance`, `stdPair`, `QB_instance`, `honest_instance` | all hypotheses hold jointly with nonzero quantities (`e_z = 1/4`, `t³|p|² = 4/25`) |

Meaning: the constants `ϑ + 1` and `K = 2/τ₁² + 8ϑ² + 4ϑ` of `lem:QB` follow from the three
lines of its proof, and `F ≥ −2e_z` is correct with the sign conventions of the other files.
Allowed wording: "`lem:QB` is checked in Lean from the flux identity `lem:QA`". Not in Lean:
`lem:QA` itself (Stokes and `d a_e = F dx∧dy`; its pointwise part is
`ChartFormulas.QA_density`). The paper's condition `ϑ ≤ 2/(τ₂−τ₁)` is not used by the lemma
and is not assumed; only `C¹` of `θ` is used.

Check: `lake build` on the Colab VM that holds the import (cache replay; compiled fresh in
the fifth addendum build): `LAKE_END exit=0 errors=0`, sha256
`94cb9586e421ff75631362da3597efef67524525ac6d895dba49d701a9728151` MATCH. Controls:
`−2e_z → −e_z` in `F_ge_neg_two_ez` (rejected, line 111), `2e_z/τ₁² → e_z/τ₁²` in
`dzV_sq_le` (rejected, line 189), and alone `8ϑ² → 7ϑ²` in `QB_integrated` (rejected,
line 373).

## Fifth addendum (four last modules, and a probe of all 52)

`BandMetric`, `LambdaPi`, `QConstants` and `QBLemma` were written last. Their artifacts and
those of `Batch3All` (now importing all 52 modules) were deleted on the same Colab VM and
the five were compiled again in one `lake build`, 2026-12-14, from LF sources:

```
AGG_END mode=fresh exit=0 time=136s errors=0
```

After that a probe on the VM (no build) compared, for all 52 modules and `Batch3All`, the
sha256 of the source on the VM with the LF source of this checkout and checked that the
`.olean` exists: 53 of 53 match. So the 52 modules of this file compile together, from
exactly the sources committed here, and no two declare the same name. The `Batch3All` row of
the fourth addendum is the 48 import version; the current file is the row below.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `BandMetric` | `d46f5e03de0098c873310a4071558d86aa37d908115fb5f28c83166d67be20a5` | CRLF | FRESH |
| `LambdaPi` | `186d6c24bb976000369ddd4de132c75707e71b6078d4e0fe008d09fd529dde89` | CRLF | FRESH |
| `QConstants` | `dad7114b5ac126acdd9159c9f071f004deae80e077bedae1eb4b666124e32762` | CRLF | FRESH |
| `QBLemma` | `0a69b81eb03c6042caa134d6afff4ee8ca86a6e4dba61e2baf7cc2b9d531a2c1` | CRLF | FRESH |
| `Batch3All` | `ffa8b464aa97cb236645ba592cf47b95905191c0d56e88a937362ae1db9f7539` | LF | FRESH |

## Qgeo/DiscEnergy.lean (added after the fifth addendum; see the sixth addendum at the end)

Imports Mathlib and `Qgeo.LambdaPi`. Paper: `main.tex`, Lemma `lem:lambdapi` (lines 699 to
704). `LambdaPi` proves the lemma from three properties of an abstract disc energy; this
file builds the disc energy from a density and proves the three properties, so that no
property of the disc energy is left as a hypothesis.

Setting: a density `f : ℂ → ℝ` (`k = k_x + i k_y`) with `Density f Λ²`: measurable,
`0 ≤ f ≤ Λ²`, `2π` periodic in both variables. `E(ρ,c)` is the integral of `f` over the
Euclidean disc `|z − c| < ρ`. Period cell `(0, 2π]²`.

| Lean | Statement |
|---|---|
| `area_bound` | `E(ρ,c) ≤ πρ²Λ²` |
| `continuous_discEnergy` | `E` is jointly continuous in `(ρ,c)` (dominated convergence; the circle is a null set); uses only measurability and `0 ≤ f ≤ Λ²` |
| `integral_cell_discEnergy`, `mean_discEnergy` | `∫_cell E(ρ,c) dc = πρ² ∫_cell f` for every `ρ ≥ 0`; the cell average of `E(π,·)` is `(π·π²/4π²)∫_cell f` (Fubini and periodicity) |
| `piRadii_Ecell`, `lambdaPi_Ecell` | the admissible radii with centres in the closed cell are those with centres anywhere in the plane |
| `lem_lambdapi_density`, `lambdaPi_centre_density` | for every `Density f Λ²` with `∫_cell f = 2π(1+T)` and `T ≥ 0`: `λ_π` is a minimum, `0 < λ_π < π`, `1 ≤ λ_π·√Λ²`, and a disc of radius `λ_π` carrying `π` exists |
| `Tof`, `lem_lambdapi_continuous` | the same for continuous `f`, with `T` defined from `f` as at line 121 |
| `fcos`, `fcos_instance`, `fcos_instance_continuous`, `fcos_nonconst` | `f = (1 + cos k_x)/(2π)`, nonconstant, `Λ² = 1/π`, `T = 0`: all hypotheses hold |

Meaning: Lemma `lem:lambdapi` holds in Lean for every bounded measurable periodic
nonnegative density with `T ≥ 0`. Still on paper: that `tr g` of a smooth band is such a
density with `Λ² = max tr g` (measurability, periodicity: `BandMetric` gives continuity and
periodicity of `trgBand` under its hypotheses, but the two files are not joined), and
`T ≥ 0`, which comes from `|C| = 1`.

Remarks on the proof at line 703: continuity of `tr g` is not needed; with the disc taken
in the plane over the periodic lift, no disc has to embed in the torus (so the sentence in
the header of `Qgeo/LambdaPi.lean` that the mean "needs that the open disc of radius `π`
embeds in the torus" is superseded; it is a comment and no theorem depends on it). `Λ²` here
is any upper bound of `f`.

Check: `lake build` on the Colab VM that holds the import (cache replay; compiled fresh in
the sixth addendum build): `LAKE_END exit=0 errors=0`, sha256
`e823ef25a9535fba8a22babb63ca73e82b827e5a77c4461a34c14fc87d5cca82` MATCH. Control (one lake
module, two edits): `4π² → 2π²` in `mean_discEnergy` (rejected, line 311) and
`λ_π < π → λ_π < π/2` in `lem_lambdapi_density` (rejected, line 431).

## Qgeo/QApDefect.lean (added after the fifth addendum; see the sixth addendum at the end)

Imports Mathlib and `Qgeo.ChartFormulas`. Paper: `main.tex`, Lemma `lem:QAp` ("the defect",
lines 902 to 909, parts (a) to (d)). POINTWISE AND ALGEBRAIC CONTENT ONLY: Stokes, the
existence of a continuous phase with its winding number, the global frame on a disc and all
convergence statements are hypotheses of the steps that use them.

| Lean | Statement |
|---|---|
| `ae_eq_ImPdP`, `ae_formula_honest` | (a): `a_e = −Im⟨e, P(dP)e⟩/t_e`, at a point and with real derivatives along a unit curve |
| `psiE_gauge`, `gauge`, `boundary_gauge`, `defect_winding` | (a): `ψ_e = e^{−iϑ}ψ` for `e^{iϑ} = s/|s|`; `a_e = a(ψ) + dϑ`; if `∫_D F = ∮a(ψ)` and `ϑ` changes by `2πn` then `δ_D = −2πn` |
| `split_pointwise`, `split_bound`, `ibp_closed`, `boundary_split`, `integral_le_sqrt`, `first_term_bound` | (b): the splitting of the difference of boundary integrands, integration by parts on a closed curve with the paper's minus sign, the Cauchy Schwarz bound `sup‖A_j − A‖·(|∂D|∮‖∂P_j‖²)^{1/2}` (operator norm) |
| `eventually_eq_of_two_pi_int`, `defect_eventually_eq` | (b): two sequences in `2πℤ` whose difference tends to `0` are eventually equal |
| `tA_model`, `tB_model`, `psiE_model_a`, `psiE_model_b` | (c): for `Φ = [â + κ̄ b̂]`: `t_â = 1/(1+|κ|²)`, `t_b̂ = |κ|²/(1+|κ|²)`, `ψ_â = ψ_Φ`, `ψ_b̂ = (κ/|κ|)ψ_Φ` |
| `tA_ge`, `tA_sharp`, `tB_gt` | the numbers of `prop:QD`, `prop:QE`: `|κ| ≤ 7 ⇒ t_â ≥ 1/50 > 1/100` (equality at `|κ| = 7`); `|κ| ≥ 3.5 ⇒ t_b̂ > 0.92 > 1/2` |
| `circle_values`, `circle_loops` | on `κ = Re^{iτ}`: `∮a(ψ_Φ) = 2πR²/(1+R²)`, `∮a(ψ) − ∮a_â = 0`, `∮a(ψ) − ∮a_b̂ = 2π` |
| `integral_compl_eq`, `ae_neg`, `defect_complement`, `defect_complement_zero` | (d): `δ_Ω = 2π − δ_D` for the complement, so `δ_D = 2π` gives `δ_Ω = 0` |
| `instance_a`, `instance_circle`, `instance_b`, `instance_rest` | (a) with nonzero values (both sides `4/3`); the model circle with winding `−1` |

Result: no sign or factor of `lem:QAp` disagrees with the paper. Not in Lean:
`d a(ψ) = F dx∧dy` and Stokes; that the phase exists and winds; integrality for disc
complements; the convergence in (b); `∫_{D_R} F(Φ)` as an area integral (only its boundary
form). `integral_le_sqrt` and `first_term_bound` have no instance with nonzero data.

Check: `lake build` on the Colab VM that holds the import (cache replay; compiled fresh in
the sixth addendum build): `LAKE_END exit=0 errors=0`, sha256
`311f644ee31bbfe122a50ad49a718456cbbf9e4c872722c2803e447fa2314c26` MATCH. Control (one lake
module, three edits in independent declarations): sign of `a_e` flipped in `ae_eq_ImPdP`
(rejected, line 77), `−2πn → 2πn` in `defect_winding` (rejected, line 179), `0.92 → 0.96`
in `tB_gt` (rejected, line 444).

## Qgeo/E2Deduction.lean (added after the fifth addendum; see the sixth addendum at the end)

Imports Mathlib and `Qgeo.FprimeConst`. Paper: `main.tex`, Theorem `thm:E` (lines 401 to
410) with its proof in `app_extremal.tex`, Corollary `cor:E2` (lines 466 to 473, proof
`app_extremal.tex` lines 108 to 114), and the case split of Theorem `thm:Fprime` (lines 443,
854, 871). DEDUCTION STEPS ONLY, in the style of `Qgeo/Corollaries.lean`: the parents are
hypotheses on real numbers, sequences and abstract classes of bands.

| Lean | Statement | Parents still assumed |
|---|---|---|
| `K_eq`, `K_values`, `four_times`, `K_approx` | the constant `K = (1/2 − ω)/(πd²(1+ιη⁻²))`, its four printed values, `2/(πd²) = 4·1/(2πd²)`, and that the right side of display (40) tends to `K` | none |
| `step1_const`, `step2`, `step3_kappa0`, `theta_half`, `denom_pos`, `step4_display`, `step4_eventually` | the arithmetic of Steps 1 to 4 of the proof of `thm:E`, including that the two `D/16` terms add to `ωD` | Lemma `lem:G`, the spectral bound, the limits of `τ₁`, `τ₂`, each as a hypothesis of its step |
| `eq40_gen`, `eq40`, `exists_c_of_liminf`, `liminf_of_family` | display (40) and Step 0 (subsequence principle) | Theorem `thm:S` and the Step 4 bound per subsequence |
| `thmE` | there is `c > 0` with `T ≥ c·r` on the class, and `liminf T/r ≥ K` along every sequence with `r → 0` | Theorem `thm:S` (second display) and Steps 1 to 4 in the form of the display per subsequence |
| `LocalThmE`, `no_local_subseq`, `corE2` | items (1), (2), (3) of `cor:E2` for a sequence with `T_j/r_j → 0`, minima and maxima over `B_j` written pointwise | the local form of `thm:E` (Remark (3)) |
| `Fprime_full`, `linear_const_pos` | `T ≥ c·r` with `c = min(δ_Q, 1/(2·10⁴C_Q), 1/(43648C_Q + 36d²/c_N))`, joining the two cases `3.2λ < π` and `3.2λ ≥ π`; `c > 0` at `C_Q = 2.4×10¹⁸` | the final inequality of the proof and Theorem `thm:R` |
| `thmE_nonvacuous`, `corE2_nonvacuous`, `Fprime_full_nonvacuous` | all hypotheses of each main statement hold together | consistency only |

Allowed wording: "the deduction of `thm:E` and `cor:E2` from their parents is checked in
Lean". Not allowed: that `thm:E` or `cor:E2` is proved in Lean. On paper: Lemma `lem:G` in
the form used (it is in Lean separately, `PaperForm.lem_G`, but not joined here), the
projection lemma, Proposition 5 and Lemma 3 of the rigidity file, Theorems `thm:R` and
`thm:S`, Steps 1 and 3 of `thm:E`, Remark (3) on locality, (Q).

Result: no step fails as written. Small points: "tends to `K`" needs an explicit bound on
`max β`, now proved; item (1) of `cor:E2` in its `min/W` form uses `E₃ − E₂ ≥ 0` on `B_j`;
`thm:Fprime` in the case `3.2λ ≥ π` needs `d ≥ 1`. The variant with `T ≥ c·r^{1/q}` (line
450) is not formalised.

Check: `lake build` on the Colab VM that holds the import (cache replay; compiled fresh in
the sixth addendum build): `LAKE_END exit=0 errors=0`, sha256
`7d1997c4e4e360c944e9a06164e80dbb467dae1113881390737cbf313e3d0bb2` MATCH. Control (one lake
module, three edits in independent declarations): `/2 → /4` in `step4_display` (rejected,
line 270), `K → 2K` in `thmE` (rejected, line 560), `r → 2r` in `Fprime_full` (rejected,
lines 840 and 842).

## Qgeo/ExtremalBand.lean (added after the fifth addendum; see the sixth addendum at the end)

Imports `Qgeo.BandMetric`, `Qgeo.CorollariesClosed`, `Qgeo.KyFan`. Paper: `main.tex` lines
100 to 124 and 693, for extremal bands (line 110). `BandMetric` proves continuity of `tr g`
and attainment of the maximum under the assumptions that the band energy `E₀` is continuous
and periodic. This file removes those assumptions for the lowest and the highest band, the
bands the paper's main theorems are about. It supersedes the remark in the `BandMetric`
section that continuity and periodicity of `E₀` are assumed, for extremal bands; and its
`periodic_of_continuous` is the Lean proof of the argument that section calls "on paper".

| Lean | Statement |
|---|---|
| `Esort`, `ψsort`, `E1`, `EN` | the paper's sorted eigenvalues `E_{i+1}(k)` of `H(k)` (Mathlib's sorted eigenvalues) with an orthonormal eigenbasis; lowest and highest band |
| `eigAsc_zero_lipschitz`, `eigAsc_top_lipschitz`, `eigAsc_neg`, `E1_continuous`, `EN_continuous`, `E1_periodic_x/_y`, `EN_periodic_x/_y` | the extremal eigenvalues are 1-Lipschitz in the operator norm, hence continuous in `k`; they are `2π` periodic in both variables |
| `isolated_of_sorted`, `E1_isolated`, `EN_isolated` | if `E₂(k) − E₁(k) ≥ D > 0` at every `k` (the paper's gap, on sorted eigenvalues), then `E₁(k)` is simple with a unit eigenvector and `IsolatedSimple` holds with gap `D`; the same for `E_N` |
| `lowest_band`, `highest_band` | hypotheses: `M : RangeDHam N d`, `N ≥ 2`, `D > 0` and the sorted gap at every `k`. Conclusions: exactly one `tr g` function; it is continuous and `2π` periodic in both variables; `Λ² = max_k tr g` is attained at a point of `[0, 2π]²`; `Λ² ≤ d²W²/(2D²)` |
| `periodic_of_continuous`, `LsqBand_isMax_of_continuous` | any continuous `E₀` with `IsolatedSimple` at every `k` (nonzero eigenvector) is invariant under every period of `H`; so `BandMetric.LsqBand_isMax` needs continuity only |
| `rot_E1`, `rot_E2`, `rot_lowest`, `rot_highest`, `rot_periodic` | rotating model: `E₁ = −1`, `E₂ = 1` at every `k`, gap `2`, all hypotheses hold |

Meaning: for an extremal isolated band of a range `d` Hamiltonian, Lemma `lem:gradient`
with its "Hence" clause, the well definedness of `tr g` and "`Λ² = max_k tr g`" hold in Lean
with the paper's hypotheses and nothing else. Not in Lean: continuity of interior sorted
eigenvalues `E_n`, `1 < n < N` (so for interior bands the `BandMetric` assumptions remain).

Check: `lake build` on the Colab VM that holds the imports (cache replay; compiled fresh in
the sixth addendum build): `LAKE_END exit=0 errors=0`, sha256
`558c4ea39d04fb349f824a00db2295d27f872f2beb7fa2f488870bbf140f3b84` MATCH. Controls: gap
`D → 2D` in `E1_isolated` (rejected, line 347), `E₁ = −1 → 1` in `rot_E1` (rejected, line
439), `E₀(k+v) = E₀(k) → E₀(k) + 1` in `periodic_of_continuous` (rejected, line 551), and
alone `2D² → 4D²` in `lowest_band` (rejected, line 382).

## Sixth addendum (four last modules, and a probe of all 56)

`DiscEnergy`, `QApDefect`, `E2Deduction` and `ExtremalBand` were written last. Their
artifacts and those of `Batch3All` (now importing all 56 modules) were deleted on the same
Colab VM and the five were compiled again in one `lake build`, 2026-12-14, from LF sources:

```
AGG_END mode=fresh exit=0 time=127s errors=0
```

After that a probe on the VM (no build) compared, for all 56 modules and `Batch3All`, the
sha256 of the source on the VM with the LF source of this checkout and checked that the
`.olean` exists: 57 of 57 match. So the 56 modules of this file compile together, from
exactly the sources committed here, and no two declare the same name. The `Batch3All` row of
the fifth addendum is the 52 import version; the current file is the row below. This is the
final state of batch 3. `Qgeo.lean` did not import these modules at that time.

Where to start reading: `Qgeo/ExtremalBand.lean` (`lowest_band`), `Qgeo/PaperForm.lean` and
`Qgeo/GradientClosed.lean` for the lemmas with the paper's own hypotheses;
`Qgeo/QConstants.lean` for the arithmetic of Theorem `thm:Q`.

| Module | sha256 of the LF source | Working file | Status |
|---|---|---|---|
| `DiscEnergy` | `faed1cc02ff97e3d24f55105233bce68903826d5603260c770e8a1e6697d7e59` | CRLF | FRESH |
| `QApDefect` | `782eaa58afcde3eb1e25bfc65ed8c3b5e36d45224bcb2f268c42963e3af7b1ee` | CRLF | FRESH |
| `E2Deduction` | `7d1997c4e4e360c944e9a06164e80dbb467dae1113881390737cbf313e3d0bb2` | LF | FRESH |
| `ExtremalBand` | `c6698beb6aaf115aa047d1ba0921f1bfd45430e1adf3341cffb07226d0dcfb8e` | CRLF | FRESH |
| `Batch3All` | `dec7487805d3bd517e55ba5d2fb5fe1d96c26fab228de8c99dab04f0b5856dd9` | LF | FRESH |

## Full root build (2026-12-16)

`lake build` of the default target (root `Qgeo.lean`, which now imports `Qgeo.Batch3All`) on a
new Colab VM with the Mathlib cache: every `Qgeo` source and artifact on the VM was
deleted, then the 97 files of the release folder (`Qgeo.lean` and 96 modules in `Qgeo/`) were
compiled together. Script: `colab/colab_cli_root.py` (kept out of the public repository, as the
rest of `colab/`).

```
Build completed successfully (18444 jobs).
AXIOM_LINES 962 OTHER_FORM 0
ROOT_END exit=0 time=2592s errors=0 oleans=96
```

The sha256 of the concatenated sources (`Qgeo.lean`, then `Qgeo/*.lean` in name order, LF line
endings) was the same on the VM and here:
`52c07d7fbc633c15d3cf13a3f6921d7cfd9b336cd5303c1da36a60821c0a9c52`.

All 962 `#print axioms` lines name exactly `propext`, `Classical.choice`, `Quot.sound`. After the
build a separate file ran `collectAxioms` on every declaration of every `Qgeo` module:

```
AUDIT modules 97 declarations 5691 axioms [Quot.sound, Classical.choice, propext]
```

So no declaration of the library uses `sorry`, `native_decide` or an added axiom. The build took
43 minutes on that VM. It says that the files compile together; it does not change what they state.
