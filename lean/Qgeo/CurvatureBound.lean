import Mathlib

/-!
# Ideality against uniform curvature (Theorem V), conditional form

This file is a theorem CONDITIONAL on statements of the paper. It is NOT a Lean proof of
Theorem V (`thm:V`, `qgeo/paper/main.tex` lines 335 to 341). The Bloch projector `P`, the
quantum metric, the Berry curvature, the disc `D_{λ_π}`, Theorem R and Theorem S are not
formalised. What is checked is every step of the proof of Theorem V that does not need
harmonic map analysis, with the paper's constants.

Line numbers: `MT` = `qgeo/paper/main.tex`, `PU` = `qgeo/proof_uncertainty.md`.

## Normalisations used (MT 329 to 333, MT 836, PU 9 to 11 and 25)

* Brillouin zone `[0, 2π)²`, area `4π²`: here a measure space `(α, μ)` with `μ.real univ = 4π²`.
* `C = 1` (after the reflection `k_y ↦ -k_y`, MT 836): `∫ F = 2π`.
* `F = tr g − 4 e_z`, `T = (2/π) ∫ e_z`, `e_z ≥ 0` (PU 25, MT 345 and 836).
* `⟨f⟩ = (4π²)⁻¹ ∫ f` and `σ_F² = ⟨F²⟩/⟨F⟩² − 1` (MT 331 to 333); then `1 + σ_F² = ∫ F²`
  (`one_add_sigmaSq`, MT 836).
* `λ_π`: a disc `D` of radius `λ` with `∫_D tr g = π` (MT 121, Lemma `lem:lambdapi`). Here `D` is
  any set with `μ.real D = π λ²`; only its area is used.
* Theorem R (MT 273 to 275): `T ≥ c_N λ_π²`, `c_N > 0`.
* `c'_N = min (1/4, π c_N / 4)` (MT 338): `cPrime`.

## Main statements

* `sq_setIntegral_le`: Cauchy–Schwarz `(∫_S F)² ≤ μ(S) ∫_S F²`, proved.
* `one_le_integral_sq`: `∫ F² ≥ 1` (MT 838, first case).
* `setIntegral_F_ge`: `∫_D F ≥ π − 2πT` (MT 840).
* `integral_sq_ge_of_disc`, `disc_bound`: `∫ F² ≥ π/(4λ²)` when `T ≤ 1/4` (MT 842).
* `thm_V_a`: `T (1 + σ_F²) ≥ c'_N` (MT 338, proof MT 838 to 842), with the disc and Theorem R as
  hypotheses.
* `thm_V_b_eventually`, `thm_V_b`: `liminf λ_j² A_j ≥ 4π/3` and `liminf T_j/λ_j² ≥ 1/(2π)` give
  `liminf T_j A_j ≥ 2/3` (last two sentences of MT 848), liminf in `EReal`.
* `witness_b`: both inputs hold with equality along explicit sequences with `T_j → 0`, and then
  `T_j A_j = 2/3` for all `j`: the constant `2/3` is exactly what the inputs give.
* `sanity_whole`, `sanity_disc`: the two Cauchy–Schwarz steps are attained (constant `F`).

## What stays on paper

* The identification of `(α, μ)` with the torus and `d²k`, of `tr g`, `e_z`, `F` with the
  geometric densities of a smooth `P`, and `∫ F = 2πC` with `C = 1` (Chern number, reflection).
* Integrability: `tr g`, `e_z`, `F²` are continuous on the compact torus (hypotheses `htr`,
  `hez`, `hF2`).
* Lemma `lem:lambdapi`: existence of the disc `D` of radius `λ_π` with `∫_D tr g = π`, embedded,
  so of area `π λ_π²`.
* Theorem R: `T ≥ c_N λ_π²`, `c_N > 0` (rests on Hélein's theorem).
* For part (b): the lower semicontinuity step `liminf λ_j² ∫ F_j² ≥ 4π/3` (MT 844 to 848:
  bubble limit of Proposition 5, weak `L²` compactness, the integral `4π/3`), Theorem S
  (`liminf T_j/λ_j² ≥ 1/(2π)`), and `λ_j = λ_π(P_j) > 0` (MT 700).
-/

open MeasureTheory Filter Real Set Topology

namespace Qgeo.CurvatureBound

variable {α : Type*} [MeasurableSpace α]

/-! ## Definitions: mean, relative variance, `c'_N` -/

/-- Mean over the Brillouin zone, `⟨f⟩ = (4π²)⁻¹ ∫ f` (MT 333). -/
noncomputable def mean (μ : Measure α) (f : α → ℝ) : ℝ :=
  (4 * π ^ 2)⁻¹ * ∫ x, f x ∂μ

/-- Relative variance `σ_F² = ⟨F²⟩/⟨F⟩² − 1` (MT 331). -/
noncomputable def sigmaSq (μ : Measure α) (F : α → ℝ) : ℝ :=
  mean μ (fun x => F x ^ 2) / (mean μ F) ^ 2 - 1

/-- `c'_N = min (1/4, π c_N / 4)` (MT 338). -/
noncomputable def cPrime (cN : ℝ) : ℝ := min (1 / 4) (π * cN / 4)

theorem cPrime_pos {cN : ℝ} (hcN : 0 < cN) : 0 < cPrime cN :=
  lt_min (by norm_num) (by have := pi_pos; positivity)

/-- `1 + σ_F² = ∫ F²` when `∫ F = 2π` (MT 836, PU 11). -/
theorem one_add_sigmaSq (μ : Measure α) (F : α → ℝ) (hC : ∫ x, F x ∂μ = 2 * π) :
    1 + sigmaSq μ F = ∫ x, F x ^ 2 ∂μ := by
  have hp : π ≠ 0 := pi_pos.ne'
  simp only [sigmaSq, mean, hC]
  field_simp
  ring

/-- A measure whose total mass is a positive real number is finite. -/
theorem isFiniteMeasure_of_real_univ (μ : Measure α) {c : ℝ} (hc : μ.real univ = c)
    (hpos : 0 < c) : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  by_contra h
  rw [not_lt, top_le_iff] at h
  simp [Measure.real, h] at hc
  linarith

/-! ## Cauchy–Schwarz on a set -/

/-- `(∫_S F)² ≤ μ(S) · ∫_S F²`. -/
theorem sq_setIntegral_le (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) (F : α → ℝ)
    (hF : IntegrableOn F S μ) (hF2 : IntegrableOn (fun x => F x ^ 2) S μ) :
    (∫ x in S, F x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, F x ^ 2 ∂μ := by
  have key : ∀ a : ℝ, 0 ≤ (∫ x in S, F x ^ 2 ∂μ) - 2 * a * (∫ x in S, F x ∂μ)
      + a ^ 2 * μ.real S := by
    intro a
    have h0 : 0 ≤ ∫ x in S, (F x - a) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hc : IntegrableOn (fun _ => a ^ 2) S μ := integrableOn_const
    have hi : IntegrableOn (fun x => F x ^ 2 - (2 * a) * F x) S μ :=
      hF2.sub (hF.const_mul (2 * a))
    have hi2 : IntegrableOn (fun x => (2 * a) * F x) S μ := hF.const_mul (2 * a)
    have e2 : ∫ x in S, (F x - a) ^ 2 ∂μ =
        (∫ x in S, F x ^ 2 ∂μ) - 2 * a * (∫ x in S, F x ∂μ) + a ^ 2 * μ.real S := by
      have e1 : (fun x => (F x - a) ^ 2) = fun x => (F x ^ 2 - (2 * a) * F x) + a ^ 2 := by
        funext x; ring
      rw [e1, integral_add hi hc, integral_sub hF2 hi2, integral_const_mul, setIntegral_const,
        smul_eq_mul]
      ring
    linarith
  rcases (measureReal_nonneg (μ := μ) (s := S)).lt_or_eq with hpos | hzero
  · have h := key ((∫ x in S, F x ∂μ) / μ.real S)
    have h' : (∫ x in S, F x ^ 2 ∂μ) - 2 * ((∫ x in S, F x ∂μ) / μ.real S) * (∫ x in S, F x ∂μ)
        + ((∫ x in S, F x ∂μ) / μ.real S) ^ 2 * μ.real S =
        (∫ x in S, F x ^ 2 ∂μ) - (∫ x in S, F x ∂μ) ^ 2 / μ.real S := by
      field_simp
      ring
    rw [h'] at h
    have h3 : (∫ x in S, F x ∂μ) ^ 2 / μ.real S ≤ ∫ x in S, F x ^ 2 ∂μ := by linarith
    rw [div_le_iff₀ hpos] at h3
    linarith
  · have hS0 : μ S = 0 := (measureReal_eq_zero_iff).mp hzero.symm
    rw [setIntegral_measure_zero F hS0, ← hzero]
    simp

/-! ## Part (a), first case: the whole torus -/

/-- MT 838, first case: on a space of total measure `4π²`, `∫ F = 2π` gives `∫ F² ≥ 1`. -/
theorem one_le_integral_sq (μ : Measure α) (F : α → ℝ) (hArea : μ.real univ = 4 * π ^ 2)
    (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hC : ∫ x, F x ∂μ = 2 * π) : 1 ≤ ∫ x, F x ^ 2 ∂μ := by
  have hp : 0 < π := pi_pos
  have := isFiniteMeasure_of_real_univ μ hArea (by positivity)
  have h := sq_setIntegral_le μ univ F hF.integrableOn hF2.integrableOn
  simp only [Measure.restrict_univ] at h
  rw [hC, hArea] at h
  have h4 : 4 * π ^ 2 * 1 ≤ 4 * π ^ 2 * ∫ x, F x ^ 2 ∂μ := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-! ## Part (a), second case: the disc -/

/-- MT 840: `∫_D F = ∫_D tr g − 4 ∫_D e_z ≥ π − 4 · πT/2 = π − 2πT`. -/
theorem setIntegral_F_ge (μ : Measure α) (D : Set α) (trg ez F : α → ℝ) (T : ℝ)
    (htr : Integrable trg μ) (hez : Integrable ez μ) (hez0 : ∀ x, 0 ≤ ez x)
    (hF : ∀ x, F x = trg x - 4 * ez x) (hT : T = 2 / π * ∫ x, ez x ∂μ)
    (hD : ∫ x in D, trg x ∂μ = π) :
    π - 2 * π * T ≤ ∫ x in D, F x ∂μ := by
  have hp : π ≠ 0 := pi_pos.ne'
  have h1 : ∫ x in D, F x ∂μ = ∫ x in D, (trg x - 4 * ez x) ∂μ := by
    congr 1; funext x; exact hF x
  have hi : IntegrableOn (fun x => 4 * ez x) D μ := hez.integrableOn.const_mul 4
  rw [h1, integral_sub htr.integrableOn hi, integral_const_mul, hD]
  have h2 : ∫ x in D, ez x ∂μ ≤ ∫ x, ez x ∂μ :=
    setIntegral_le_integral hez (Eventually.of_forall hez0)
  have h3 : 2 * π * T = 4 * ∫ x, ez x ∂μ := by
    rw [hT]
    field_simp
    ring
  linarith

/-- MT 842, Cauchy–Schwarz on the disc: `∫_D F ≥ π/2` on a set of measure `π λ²` gives
`λ² > 0` and `∫ F² ≥ ∫_D F² ≥ (π/2)²/(π λ²) = π/(4λ²)`. -/
theorem integral_sq_ge_of_disc (μ : Measure α) [IsFiniteMeasure μ] (D : Set α) (F : α → ℝ)
    (lam : ℝ) (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hArea : μ.real D = π * lam ^ 2) (hDF : π / 2 ≤ ∫ x in D, F x ∂μ) :
    0 < lam ^ 2 ∧ π / (4 * lam ^ 2) ≤ ∫ x, F x ^ 2 ∂μ := by
  have hp : 0 < π := pi_pos
  have hcs := sq_setIntegral_le μ D F hF.integrableOn hF2.integrableOn
  rw [hArea] at hcs
  have hsq : (π / 2) ^ 2 ≤ (∫ x in D, F x ∂μ) ^ 2 := pow_le_pow_left₀ (by positivity) hDF 2
  have hmono : ∫ x in D, F x ^ 2 ∂μ ≤ ∫ x, F x ^ 2 ∂μ :=
    setIntegral_le_integral hF2 (Eventually.of_forall fun x => sq_nonneg _)
  have hpp : 0 < (π / 2) ^ 2 := by positivity
  have hlam : 0 < lam ^ 2 := by
    rcases (sq_nonneg lam).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_mul] at hcs
      linarith
  refine ⟨hlam, ?_⟩
  have h2 : (π / 2) ^ 2 ≤ π * lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ := hsq.trans hcs
  have h3 : π * (π / 4) ≤ π * (lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ) := by
    rw [show π * (π / 4) = (π / 2) ^ 2 by ring,
      show π * (lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ) = π * lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ by ring]
    exact h2
  have h4 : π / 4 ≤ lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ := le_of_mul_le_mul_left h3 hp
  have h5 : lam ^ 2 * ∫ x in D, F x ^ 2 ∂μ ≤ lam ^ 2 * ∫ x, F x ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_left hmono hlam.le
  rw [div_le_iff₀ (by positivity)]
  linarith [show (∫ x, F x ^ 2 ∂μ) * (4 * lam ^ 2) = 4 * (lam ^ 2 * ∫ x, F x ^ 2 ∂μ) by ring]

/-- MT 838 to 842, second case: with `T ≤ 1/4`, a set `D` of measure `π λ²` with
`∫_D tr g = π` gives `∫_D F ≥ π(1 − 2T) ≥ π/2`, hence `∫ F² ≥ π/(4λ²)` (and `λ² > 0`). -/
theorem disc_bound (μ : Measure α) [IsFiniteMeasure μ] (D : Set α) (trg ez F : α → ℝ)
    (T lam : ℝ) (htr : Integrable trg μ) (hez : Integrable ez μ)
    (hF2 : Integrable (fun x => F x ^ 2) μ) (hez0 : ∀ x, 0 ≤ ez x)
    (hF : ∀ x, F x = trg x - 4 * ez x) (hT : T = 2 / π * ∫ x, ez x ∂μ)
    (hDarea : μ.real D = π * lam ^ 2) (hD : ∫ x in D, trg x ∂μ = π) (hT4 : T ≤ 1 / 4) :
    0 < lam ^ 2 ∧ π / (4 * lam ^ 2) ≤ ∫ x, F x ^ 2 ∂μ := by
  have hp : 0 < π := pi_pos
  have hFi : Integrable F μ := by
    have e : F = fun x => trg x - 4 * ez x := funext hF
    rw [e]
    exact htr.sub (hez.const_mul 4)
  have h1 := setIntegral_F_ge μ D trg ez F T htr hez hez0 hF hT hD
  have h2 : π / 2 ≤ ∫ x in D, F x ∂μ := by nlinarith
  exact integral_sq_ge_of_disc μ D F lam hFi hF2 hDarea h2

/-! ## Part (a): the combination -/

/-- **Theorem V (a)**, MT 338, proof MT 838 to 842 (PU 15 and 27 to 33).

Hypotheses: total area `4π²`; `F = tr g − 4 e_z`, `e_z ≥ 0`, `∫ F = 2π`, `T = (2/π) ∫ e_z`;
integrability of `tr g`, `e_z`, `F²`; and, from Lemma `lem:lambdapi` and Theorem R (on paper),
a set `D` of measure `π λ²` with `∫_D tr g = π` and `T ≥ c_N λ²`, `c_N > 0`.
Conclusion: `c'_N > 0` and `T (1 + σ_F²) ≥ c'_N = min (1/4, π c_N/4)`. -/
theorem thm_V_a (μ : Measure α) (trg ez F : α → ℝ) (T cN : ℝ)
    (hArea : μ.real univ = 4 * π ^ 2)
    (htr : Integrable trg μ) (hez : Integrable ez μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hez0 : ∀ x, 0 ≤ ez x) (hF : ∀ x, F x = trg x - 4 * ez x)
    (hC : ∫ x, F x ∂μ = 2 * π) (hT : T = 2 / π * ∫ x, ez x ∂μ)
    (hcN : 0 < cN)
    (hdisc : ∃ (D : Set α) (lam : ℝ), μ.real D = π * lam ^ 2 ∧ ∫ x in D, trg x ∂μ = π ∧
      cN * lam ^ 2 ≤ T) :
    0 < cPrime cN ∧ cPrime cN ≤ T * (1 + sigmaSq μ F) := by
  have hp : 0 < π := pi_pos
  have := isFiniteMeasure_of_real_univ μ hArea (by positivity)
  refine ⟨cPrime_pos hcN, ?_⟩
  rw [one_add_sigmaSq μ F hC]
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => hez0 x)
  have hFi : Integrable F μ := by
    have e : F = fun x => trg x - 4 * ez x := funext hF
    rw [e]
    exact htr.sub (hez.const_mul 4)
  by_cases hT4 : 1 / 4 ≤ T
  · have h1 := one_le_integral_sq μ F hArea hFi hF2 hC
    calc cPrime cN ≤ 1 / 4 := min_le_left _ _
      _ ≤ T * 1 := by linarith
      _ ≤ T * ∫ x, F x ^ 2 ∂μ := mul_le_mul_of_nonneg_left h1 hT0
  · push Not at hT4
    obtain ⟨D, lam, hDa, hDt, hR⟩ := hdisc
    obtain ⟨hl, hb⟩ := disc_bound μ D trg ez F T lam htr hez hF2 hez0 hF hT hDa hDt hT4.le
    have hl0 : lam ≠ 0 := by
      rintro rfl
      simp at hl
    have e : π * cN / 4 = cN * lam ^ 2 * (π / (4 * lam ^ 2)) := by
      field_simp
    have h2 : π * cN / 4 ≤ T * ∫ x, F x ^ 2 ∂μ := by
      rw [e]
      exact mul_le_mul hR hb (by positivity) hT0
    exact (min_le_right _ _).trans h2

/-! ## Part (b): the product of the two asymptotic lower bounds -/

/-- **Theorem V (b)**, last two sentences of MT 848 (PU 55 to 57), eventual form.

`A_j` stands for `∫ F_j² = 1 + σ_{F,j}²`, `lam j` for `λ_π(P_j)`. Inputs, both on paper:
`hA` is `liminf λ_j² ∫ F_j² ≥ 4π/3` (lower semicontinuity at the bubble, MT 844 to 848),
`hS` is `liminf T_j/λ_j² ≥ 1/(2π)` (Theorem S), each written as "for every `q` below the bound,
eventually above `q`". Conclusion: the same for `T_j A_j` and `2/3`.
Only `λ_j ≠ 0` is used as a sign condition: both lower bounds are positive, so the
nonnegativity of `T_j` and `A_j` that MT 848 mentions is not needed. -/
theorem thm_V_b_eventually (T A lam : ℕ → ℝ) (hlam : ∀ᶠ j in atTop, lam j ≠ 0)
    (hA : ∀ q : ℝ, q < 4 * π / 3 → ∀ᶠ j in atTop, q < lam j ^ 2 * A j)
    (hS : ∀ q : ℝ, q < 1 / (2 * π) → ∀ᶠ j in atTop, q < T j / lam j ^ 2) :
    ∀ q : ℝ, q < 2 / 3 → ∀ᶠ j in atTop, q < T j * A j := by
  intro q hq
  have hp : 0 < π := pi_pos
  obtain ⟨u, hu0, hu1, huq⟩ : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ q < u ^ 2 * (2 / 3) := by
    have hv1 := le_max_left (3 * q / 2) 0
    have hv2 := le_max_right (3 * q / 2) 0
    have hv3 : max (3 * q / 2) 0 < 1 := max_lt (by linarith) (by norm_num)
    generalize max (3 * q / 2) 0 = v at hv1 hv2 hv3
    refine ⟨(1 + v) / 2, by linarith, by linarith, ?_⟩
    have hk : v < ((1 + v) / 2) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hv3) (sub_pos.2 hv3)]
    nlinarith
  have ha := hA (u * (4 * π / 3)) (mul_lt_of_lt_one_left (by positivity) hu1)
  have hs := hS (u * (1 / (2 * π))) (mul_lt_of_lt_one_left (by positivity) hu1)
  filter_upwards [hlam, ha, hs] with j hl haj hsj
  have e : T j * A j = (T j / lam j ^ 2) * (lam j ^ 2 * A j) := by
    field_simp
  have e2 : u ^ 2 * (2 / 3) = (u * (1 / (2 * π))) * (u * (4 * π / 3)) := by
    field_simp
    ring
  rw [e]
  calc q < u ^ 2 * (2 / 3) := huq
    _ = (u * (1 / (2 * π))) * (u * (4 * π / 3)) := e2
    _ < (T j / lam j ^ 2) * (lam j ^ 2 * A j) :=
        mul_lt_mul'' hsj haj (by positivity) (by positivity)

/-- **Theorem V (b)**, MT 339 and 848, liminf in `EReal` (so the true liminf also when the
sequences are unbounded): `liminf λ_j² A_j ≥ 4π/3` and `liminf T_j/λ_j² ≥ 1/(2π)` give
`liminf T_j A_j ≥ 2/3`, with `A_j = ∫ F_j² = 1 + σ_{F,j}²`. Both inputs stay on paper
(lower semicontinuity at the bubble; Theorem S). `T_j → 0` is not needed for this step; it is
what makes the inputs available. -/
theorem thm_V_b (T A lam : ℕ → ℝ) (hlam : ∀ j, 0 < lam j)
    (hA : ((4 * π / 3 : ℝ) : EReal) ≤ liminf (fun j => ((lam j ^ 2 * A j : ℝ) : EReal)) atTop)
    (hS : ((1 / (2 * π) : ℝ) : EReal) ≤ liminf (fun j => ((T j / lam j ^ 2 : ℝ) : EReal)) atTop) :
    ((2 / 3 : ℝ) : EReal) ≤ liminf (fun j => ((T j * A j : ℝ) : EReal)) atTop := by
  have hA' : ∀ q : ℝ, q < 4 * π / 3 → ∀ᶠ j in atTop, q < lam j ^ 2 * A j := fun q hq =>
    (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hq).trans_le hA)).mono
      fun j hj => EReal.coe_lt_coe_iff.mp hj
  have hS' : ∀ q : ℝ, q < 1 / (2 * π) → ∀ᶠ j in atTop, q < T j / lam j ^ 2 := fun q hq =>
    (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hq).trans_le hS)).mono
      fun j hj => EReal.coe_lt_coe_iff.mp hj
  have hev := thm_V_b_eventually T A lam (Eventually.of_forall fun j => (hlam j).ne') hA' hS'
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
  have hq : q < 2 / 3 := EReal.coe_lt_coe_iff.mp hq2
  have hle : ((q : ℝ) : EReal) ≤ liminf (fun j => ((T j * A j : ℝ) : EReal)) atTop :=
    le_liminf_of_le (h := (hev q hq).mono fun j hj => EReal.coe_le_coe_iff.mpr hj.le)
  exact absurd hq1 (not_lt.mpr hle)

/-! ## Part (b): witness. The inputs hold with equality, `T_j → 0`, and `T_j A_j = 2/3`. -/

/-- `λ_j = 1/(j+1)`. -/
noncomputable def wLam (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
/-- `A_j = (4π/3)/λ_j²`. -/
noncomputable def wA (j : ℕ) : ℝ := 4 * π / 3 / wLam j ^ 2
/-- `T_j = λ_j²/(2π)`. -/
noncomputable def wT (j : ℕ) : ℝ := 1 / (2 * π) * wLam j ^ 2

theorem wLam_pos (j : ℕ) : 0 < wLam j := by
  unfold wLam; positivity

/-- Witness for part (b): `λ_j > 0`, `T_j, A_j ≥ 0`, `T_j → 0`, `liminf λ_j² A_j = 4π/3`,
`liminf T_j/λ_j² = 1/(2π)` and `liminf T_j A_j = 2/3` exactly. So the hypotheses of `thm_V_b`
are satisfiable, with equality, and `2/3` is exactly what they give. (This says nothing about
whether `2/3` is approached by Bloch bands; MT 347 and 850 leave that open.) -/
theorem witness_b :
    (∀ j, 0 < wLam j) ∧ (∀ j, 0 ≤ wT j) ∧ (∀ j, 0 ≤ wA j) ∧
      Tendsto wT atTop (𝓝 0) ∧
      liminf (fun j => ((wLam j ^ 2 * wA j : ℝ) : EReal)) atTop = ((4 * π / 3 : ℝ) : EReal) ∧
      liminf (fun j => ((wT j / wLam j ^ 2 : ℝ) : EReal)) atTop = ((1 / (2 * π) : ℝ) : EReal) ∧
      liminf (fun j => ((wT j * wA j : ℝ) : EReal)) atTop = ((2 / 3 : ℝ) : EReal) := by
  have hp : 0 < π := pi_pos
  have hl : ∀ j, wLam j ≠ 0 := fun j => (wLam_pos j).ne'
  have e1 : (fun j => ((wLam j ^ 2 * wA j : ℝ) : EReal)) = fun _ => ((4 * π / 3 : ℝ) : EReal) := by
    funext j
    have := hl j
    congr 1
    unfold wA
    field_simp
  have e2 : (fun j => ((wT j / wLam j ^ 2 : ℝ) : EReal)) = fun _ => ((1 / (2 * π) : ℝ) : EReal) := by
    funext j
    have := hl j
    congr 1
    unfold wT
    field_simp
  have e3 : (fun j => ((wT j * wA j : ℝ) : EReal)) = fun _ => ((2 / 3 : ℝ) : EReal) := by
    funext j
    have := hl j
    congr 1
    unfold wT wA
    field_simp
    ring
  refine ⟨wLam_pos, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
  · unfold wT; positivity
  · unfold wA; positivity
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1 / (2 * π))
    show Tendsto (fun j : ℕ => 1 / (2 * π) * (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0)
    simpa using h
  · rw [e1, liminf_const]
  · rw [e2, liminf_const]
  · rw [e3, liminf_const]

/-! ## Sanity: both Cauchy–Schwarz steps of part (a) are attained (constant `F`)

A one point space of mass `m`. -/

/-- One point of mass `m`. -/
noncomputable def ptMeasure (m : ℝ) : Measure Unit := (Real.toNNReal m) • Measure.dirac ()

instance (m : ℝ) : IsFiniteMeasure (ptMeasure m) := by
  unfold ptMeasure; infer_instance

theorem pt_real_univ {m : ℝ} (hm : 0 ≤ m) : (ptMeasure m).real univ = m := by
  simp [ptMeasure, Measure.real, hm]

theorem pt_integral {m : ℝ} (hm : 0 ≤ m) (f : Unit → ℝ) :
    ∫ x, f x ∂(ptMeasure m) = m * f () := by
  simp [ptMeasure, integral_smul_nnreal_measure, NNReal.smul_def, hm]

/-- Equality in `one_le_integral_sq`: total measure `4π²`, `F ≡ 1/(2π)`; then `∫ F = 2π` and
`∫ F² = 1`. So the constant `1` of MT 838 cannot be raised. -/
theorem sanity_whole :
    (ptMeasure (4 * π ^ 2)).real univ = 4 * π ^ 2 ∧
      Integrable (fun _ : Unit => 1 / (2 * π)) (ptMeasure (4 * π ^ 2)) ∧
      Integrable (fun _ : Unit => (1 / (2 * π)) ^ 2) (ptMeasure (4 * π ^ 2)) ∧
      ∫ _ : Unit, 1 / (2 * π) ∂(ptMeasure (4 * π ^ 2)) = 2 * π ∧
      ∫ _ : Unit, (1 / (2 * π)) ^ 2 ∂(ptMeasure (4 * π ^ 2)) = 1 := by
  have hp : 0 < π := pi_pos
  have hm : (0 : ℝ) ≤ 4 * π ^ 2 := by positivity
  refine ⟨pt_real_univ hm, Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
  · rw [pt_integral hm (fun _ => 1 / (2 * π))]
    field_simp
    ring
  · rw [pt_integral hm (fun _ => (1 / (2 * π)) ^ 2)]
    field_simp
    norm_num

/-- Equality in `integral_sq_ge_of_disc`: `D` the whole one point space of measure `π λ²`,
`F ≡ 1/(2λ²)`; then `∫_D F = π/2` and `∫ F² = π/(4λ²)`. So the step `∫ F² ≥ π/(4λ²)` of
MT 842 cannot be improved from its two inputs. -/
theorem sanity_disc (lam : ℝ) (hlam : 0 < lam) :
    (ptMeasure (π * lam ^ 2)).real univ = π * lam ^ 2 ∧
      ∫ _ in (univ : Set Unit), 1 / (2 * lam ^ 2) ∂(ptMeasure (π * lam ^ 2)) = π / 2 ∧
      ∫ _ : Unit, (1 / (2 * lam ^ 2)) ^ 2 ∂(ptMeasure (π * lam ^ 2)) = π / (4 * lam ^ 2) := by
  have hp : 0 < π := pi_pos
  have hm : (0 : ℝ) ≤ π * lam ^ 2 := by positivity
  have hl : lam ≠ 0 := hlam.ne'
  refine ⟨pt_real_univ hm, ?_, ?_⟩
  · rw [Measure.restrict_univ, pt_integral hm (fun _ => 1 / (2 * lam ^ 2))]
    field_simp
  · rw [pt_integral hm (fun _ => (1 / (2 * lam ^ 2)) ^ 2)]
    field_simp
    ring

/-! ## Consistency of the hypotheses of `thm_V_a`

Two points, `true` of mass `π` and `false` of mass `4π² − π = π(4π − 1)`, total `4π²`.
`D = {true}`, `λ = 1`, so `μ(D) = π λ²`. `tr g = 1` on `true` and `3/(4π − 1)` on `false`, so
`∫_D tr g = π` and `∫ tr g = 4π`. `e_z ≡ 1/(8π)`, so `∫ e_z = π/2` and `T = 1`.
`F = tr g − 4 e_z`, so `∫ F = 4π − 2π = 2π`. `c_N = 1`, and `c_N λ² = 1 ≤ T`. -/

/-- The two point measure. -/
noncomputable def wMu : Measure Bool :=
  (Real.toNNReal π) • Measure.dirac true + (Real.toNNReal (4 * π ^ 2 - π)) • Measure.dirac false

/-- `tr g` of the instance. -/
noncomputable def wTrg (b : Bool) : ℝ := if b then 1 else 3 / (4 * π - 1)
/-- `e_z` of the instance. -/
noncomputable def wEz (_ : Bool) : ℝ := 1 / (8 * π)
/-- `F = tr g − 4 e_z` of the instance. -/
noncomputable def wF (b : Bool) : ℝ := wTrg b - 4 * wEz b

instance : IsFiniteMeasure wMu := by
  unfold wMu; infer_instance

theorem wMass_nonneg : (0 : ℝ) ≤ 4 * π ^ 2 - π := by
  nlinarith [pi_gt_three]

theorem wMu_integral (f : Bool → ℝ) :
    ∫ x, f x ∂wMu = π * f true + (4 * π ^ 2 - π) * f false := by
  unfold wMu
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  have hm : π ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
  simp [NNReal.smul_def, pi_pos.le, hm]

theorem wMu_setIntegral_true (f : Bool → ℝ) :
    ∫ x in ({true} : Set Bool), f x ∂wMu = π * f true := by
  rw [← integral_indicator (measurableSet_singleton true), wMu_integral]
  simp

/-- **Witness for `thm_V_a`**: every hypothesis of `thm_V_a` (`hArea`, `htr`, `hez`, `hF2`,
`hez0`, `hF`, `hC`, `hT`, `hcN`, `hdisc`, in this order) holds for one explicit instance, and
`thm_V_a` then applies to it. So the hypotheses are jointly consistent. Not tight: here
`T (1 + σ_F²) > c'_N = 1/4`. -/
theorem witness_a :
    ∃ (trg ez F : Bool → ℝ) (T cN : ℝ),
      wMu.real univ = 4 * π ^ 2 ∧
      Integrable trg wMu ∧ Integrable ez wMu ∧ Integrable (fun x => F x ^ 2) wMu ∧
      (∀ x, 0 ≤ ez x) ∧ (∀ x, F x = trg x - 4 * ez x) ∧
      ∫ x, F x ∂wMu = 2 * π ∧ T = 2 / π * ∫ x, ez x ∂wMu ∧
      0 < cN ∧
      (∃ (D : Set Bool) (lam : ℝ), wMu.real D = π * lam ^ 2 ∧ ∫ x in D, trg x ∂wMu = π ∧
        cN * lam ^ 2 ≤ T) ∧
      (0 < cPrime cN ∧ cPrime cN ≤ T * (1 + sigmaSq wMu F)) := by
  have hp : 0 < π := pi_pos
  have h4 : (4 * π - 1) ≠ 0 := by nlinarith [pi_gt_three]
  have hArea : wMu.real univ = 4 * π ^ 2 := by
    have h := wMu_integral (fun _ => (1 : ℝ))
    rw [integral_const, smul_eq_mul, mul_one] at h
    rw [h]; ring
  have htr : Integrable wTrg wMu := Integrable.of_finite
  have hez : Integrable wEz wMu := Integrable.of_finite
  have hF2 : Integrable (fun x => wF x ^ 2) wMu := Integrable.of_finite
  have hez0 : ∀ x, 0 ≤ wEz x := fun x => by unfold wEz; positivity
  have hF : ∀ x, wF x = wTrg x - 4 * wEz x := fun x => rfl
  have hC : ∫ x, wF x ∂wMu = 2 * π := by
    rw [wMu_integral]
    simp only [wF, wTrg, wEz, ite_true, Bool.false_eq_true, ite_false]
    have e : (4 * π ^ 2 - π) * (3 / (4 * π - 1)) = 3 * π := by
      rw [show 4 * π ^ 2 - π = π * (4 * π - 1) by ring, mul_assoc, mul_div_cancel₀ (3 : ℝ) h4]
      ring
    have e8' : π ^ 2 * (1 / (8 * π)) = π / 8 := by
      field_simp
    linear_combination e - 16 * e8'
  have hT : (1 : ℝ) = 2 / π * ∫ x, wEz x ∂wMu := by
    rw [wMu_integral]
    simp only [wEz]
    field_simp
    ring
  have hcN : (0 : ℝ) < 1 := one_pos
  have hdisc : ∃ (D : Set Bool) (lam : ℝ), wMu.real D = π * lam ^ 2 ∧
      ∫ x in D, wTrg x ∂wMu = π ∧ (1 : ℝ) * lam ^ 2 ≤ 1 := by
    refine ⟨{true}, 1, ?_, ?_, by norm_num⟩
    · have h := wMu_setIntegral_true (fun _ => (1 : ℝ))
      rw [setIntegral_const, smul_eq_mul, mul_one] at h
      rw [h]; ring
    · rw [wMu_setIntegral_true]
      simp [wTrg]
  exact ⟨wTrg, wEz, wF, 1, 1, hArea, htr, hez, hF2, hez0, hF, hC, hT, hcN, hdisc,
    thm_V_a wMu wTrg wEz wF 1 1 hArea htr hez hF2 hez0 hF hC hT hcN hdisc⟩

end Qgeo.CurvatureBound

#print axioms Qgeo.CurvatureBound.one_add_sigmaSq
#print axioms Qgeo.CurvatureBound.sq_setIntegral_le
#print axioms Qgeo.CurvatureBound.one_le_integral_sq
#print axioms Qgeo.CurvatureBound.setIntegral_F_ge
#print axioms Qgeo.CurvatureBound.integral_sq_ge_of_disc
#print axioms Qgeo.CurvatureBound.disc_bound
#print axioms Qgeo.CurvatureBound.thm_V_a
#print axioms Qgeo.CurvatureBound.thm_V_b_eventually
#print axioms Qgeo.CurvatureBound.thm_V_b
#print axioms Qgeo.CurvatureBound.witness_b
#print axioms Qgeo.CurvatureBound.sanity_whole
#print axioms Qgeo.CurvatureBound.sanity_disc
#print axioms Qgeo.CurvatureBound.witness_a
