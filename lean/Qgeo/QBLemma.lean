import Mathlib
import Qgeo.ChartFormulas

/-!
# Lemma `lem:QB`: energy bounds from the weighted flux identity

Machine check of `qgeo/paper/main.tex`, appendix "Theorem Q":
* conventions, line 877: `Q = 1 - P`, `e_z = |Q∂_zψ|²`, `e_z̄ = |Q∂_z̄ψ|²`, `F = 2(e_z̄ - e_z)`;
* line 881 and Lemma `lem:Q0` (chart formulas, lines 883 to 888), taken from `Qgeo.ChartFormulas`;
* the cut off pair, line 890;
* the weighted flux identity `lem:QA`, lines 892 to 900, used as the ONE analytic hypothesis;
* `V_e = θ(t_e) Pe/t_e`, line 909;
* Lemma `lem:QB`, lines 911 to 916: with zero defect,
  `∫ θ'(t)t³|p|² ≤ (ϑ+1) ∫ e_z` and `∫ |∂_z V_e|² ≤ K ∫ e_z`, `K = 2/τ₁² + 8ϑ² + 4ϑ`.

## What is proved

* `F_ge_neg_two_ez`: `F ≥ -2 e_z` (line 915), with `F = -2 Im⟨∂ₓψ|Q|∂ᵧψ⟩` (the convention of
  `Qgeo.Densities.F`) and the identity `F = 2(e_z̄ - e_z)` of line 877 reproved here.
* `first_pointwise`: the integrand inequality of the first bound.
* `dzV_sq_le`: `|∂_z V_e|² ≤ 2e_z/τ₁² + 4ϑ θ't³|p|² + 4ϑ² e_z` at every point, from the chart
  formulas (items (1), (2), (3) of `lem:Q0`). No `s ≠ 0` hypothesis: where `t ≤ τ₁` the cut off
  kills `∂_z V_e`.
* `hasDerivAt_Ve`, `wirtinger_Ve`: `dzV` is the Wirtinger derivative of `V_e = θ(t)Pe/t` computed
  from honest partial derivatives.
* `QB_integrated`: the lemma over an arbitrary measure space, for abstract `θ, θ'` with the used
  properties of a cut off pair; `QB`: the same for a `CutoffPair` with `θ' = deriv θ` and
  `ϑ = sup θ'` exactly as on line 890.
* Instances: `pointwise_instance`, `integrated_instance` (Dirac mass on `Bool`, `e_z = 1/4`,
  `θ't³|p|² = 4/25`), `stdPair` and `QB_instance`.

The constants of the paper are confirmed: `ϑ + 1` and `K = 2/τ₁² + 8ϑ² + 4ϑ`.

## What stays on paper

The flux identity `lem:QA` itself (Stokes, `d a_e = F dx∧dy`; its pointwise part is
`ChartFormulas.QA_density`), the vanishing of the defect, smoothness of the fields on `Ω` (here
replaced by the integrability hypotheses), and `Re⟨ψ,∂ψ⟩ = 0` for a unit field
(`ChartFormulas.re_inner_deriv_of_unit`).
-/

open Complex MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace Qgeo.QBLemma

open Qgeo.ChartFormulas

/-! ## Pointwise part -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `∂_z̄ ψ = (∂ₓψ + i∂ᵧψ)/2`. -/
noncomputable def dzb (ψx ψy : E) : E := (1 / 2 : ℂ) • (ψx + I • ψy)

/-- `e_z̄ = |Q ∂_z̄ ψ|²` (main.tex 877). -/
noncomputable def ezb (ψ ψx ψy : E) : ℝ := ‖Q ψ (dzb ψx ψy)‖ ^ 2

/-- `F = -2 Im⟨∂ₓψ|Q|∂ᵧψ⟩`, the definition of `Qgeo.Densities.F` (main.tex 115). -/
noncomputable def F (ψ ψx ψy : E) : ℝ := -2 * (⟪ψx, Q ψ ψy⟫_ℂ).im

lemma ez_nonneg' (ψ ψx ψy : E) : 0 ≤ ez ψ ψx ψy := by unfold ez; positivity

lemma ezb_nonneg (ψ ψx ψy : E) : 0 ≤ ezb ψ ψx ψy := by unfold ezb; positivity

lemma Q_add' (ψ a b : E) : Q ψ (a + b) = Q ψ a + Q ψ b := by
  simp only [Q, inner_add_right, add_smul]; abel

lemma Q_sub' (ψ a b : E) : Q ψ (a - b) = Q ψ a - Q ψ b := by
  simp only [Q, inner_sub_right, sub_smul]; abel

lemma Q_smul' (ψ a : E) (c : ℂ) : Q ψ (c • a) = c • Q ψ a := by
  simp only [Q, inner_smul_right, smul_sub, mul_smul]

lemma norm_half_sq (v : E) : ‖(1 / 2 : ℂ) • v‖ ^ 2 = ‖v‖ ^ 2 / 4 := by
  rw [norm_smul, mul_pow]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]; ring

lemma inner_I_smul_re (a b : E) : (⟪a, I • b⟫_ℂ).re = -(⟪a, b⟫_ℂ).im := by
  rw [inner_smul_right, Complex.I_mul_re]

lemma norm_I_smul (b : E) : ‖I • b‖ = ‖b‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

lemma ez_eq' (ψ ψx ψy : E) :
    ez ψ ψx ψy = (‖Q ψ ψx‖ ^ 2 + ‖Q ψ ψy‖ ^ 2 + 2 * (⟪Q ψ ψx, Q ψ ψy⟫_ℂ).im) / 4 := by
  rw [ez, dz, Q_smul', Q_sub', Q_smul', norm_half_sq, norm_sub_sq (𝕜 := ℂ), norm_I_smul,
    RCLike.re_to_complex, inner_I_smul_re]
  ring

lemma ezb_eq' (ψ ψx ψy : E) :
    ezb ψ ψx ψy = (‖Q ψ ψx‖ ^ 2 + ‖Q ψ ψy‖ ^ 2 - 2 * (⟪Q ψ ψx, Q ψ ψy⟫_ℂ).im) / 4 := by
  rw [ezb, dzb, Q_smul', Q_add', Q_smul', norm_half_sq, norm_add_sq (𝕜 := ℂ), norm_I_smul,
    RCLike.re_to_complex, inner_I_smul_re]
  ring

/-- main.tex 877: `F = 2(e_z̄ - e_z)` for a unit vector `ψ` (the same identity as
`Qgeo.Densities.F_eq_two_mul`, reproved for the definitions of `ChartFormulas`). -/
theorem F_eq_two_mul {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) :
    F ψ ψx ψy = 2 * (ezb ψ ψx ψy - ez ψ ψx ψy) := by
  rw [ez_eq', ezb_eq', F, inner_Q_Q hψ]; ring

/-- main.tex 915: `F ≥ -2 e_z`. -/
theorem F_ge_neg_two_ez {ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E) :
    -2 * ez ψ ψx ψy ≤ F ψ ψx ψy := by
  rw [F_eq_two_mul hψ]
  have := ezb_nonneg ψ ψx ψy
  linarith

lemma t_nonneg (e ψ : E) : 0 ≤ t e ψ := Complex.normSq_nonneg _

lemma t_eq_zero_of_s {e ψ : E} (hs : s e ψ = 0) : t e ψ = 0 := by
  rw [t, hs, map_zero]

lemma s_ne_of_t_pos {e ψ : E} (ht : 0 < t e ψ) : s e ψ ≠ 0 := by
  intro hs
  rw [t_eq_zero_of_s hs] at ht
  exact lt_irrefl _ ht

/-- `lem:Q0` (2), main.tex 884, without the chart condition: `t³|q|² ≤ e_z` everywhere (where
`⟨e,ψ⟩ = 0` both `t` and the left side vanish). -/
theorem tq_le_ez {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (ψx ψy : E) :
    t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 ≤ ez ψ ψx ψy := by
  by_cases hs : s e ψ = 0
  · rw [t_eq_zero_of_s hs]
    calc (0 : ℝ) ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 = 0 := by ring
      _ ≤ ez ψ ψx ψy := ez_nonneg' ψ ψx ψy
  · exact (item2_bound hψ he hs ψx ψy).trans (item2_bound' hs ψx ψy)

/-- Integrand of the first bound (main.tex 915): with `F ≥ -2e_z`, `0 ≤ θ ≤ 1` (so
`0 ≤ χ = 1 - θ ≤ 1`), `0 ≤ θ' ≤ ϑ` and `0 ≤ t³|q|² ≤ e_z`,
`2θ't³|q|² - χF ≤ 2(ϑ + 1) e_z`. -/
theorem first_pointwise {Fv ezv B θv θd ϑ : ℝ} (hF : -2 * ezv ≤ Fv) (hez : 0 ≤ ezv)
    (hB0 : 0 ≤ B) (hB : B ≤ ezv) (hθ0 : 0 ≤ θv) (hθ1 : θv ≤ 1) (hd0 : 0 ≤ θd)
    (hdϑ : θd ≤ ϑ) :
    2 * (θd * B) - (1 - θv) * Fv ≤ 2 * (ϑ + 1) * ezv := by
  have h1 : θd * B ≤ ϑ * ezv := mul_le_mul hdϑ hB hB0 (hd0.trans hdϑ)
  have h2 : 0 ≤ (1 - θv) * (Fv + 2 * ezv) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ θv * ezv := mul_nonneg hθ0 hez
  nlinarith

lemma sq_norm_add_le {G : Type*} [SeminormedAddCommGroup G] (a b : G) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_le_mul h h h0 (add_nonneg ha hb)]

/-- `∂_z V_e = θ'(t)(∂_z t) Y + θ(t) ∂_z Y` (main.tex 915), with `θv = θ(t)`, `θd = θ'(t)`. -/
noncomputable def dzV (e ψ ψx ψy : E) (θv θd : ℝ) : E :=
  ((θd : ℂ) * dzt e ψ ψx ψy) • Y e ψ + (θv : ℂ) • dzY e ψ ψx ψy

/-- main.tex 915, the second term: `|θ'(∂_z t)Y|² = θ'² t³ |p̄ + q|²`. -/
theorem norm_second_term_sq {e ψ : E} (hψ : ‖ψ‖ = 1) (ψx ψy : E)
    (hx : (⟪ψ, ψx⟫_ℂ).re = 0) (hy : (⟪ψ, ψy⟫_ℂ).re = 0) (hs : s e ψ ≠ 0) (θd : ℝ) :
    ‖((θd : ℂ) * dzt e ψ ψx ψy) • Y e ψ‖ ^ 2
      = θd ^ 2 * (t e ψ ^ 3 * ‖conj (p e ψ ψx ψy) + q e ψ ψx ψy‖ ^ 2) := by
  have ht := t_pos hs
  have ht' := ht.ne'
  rw [norm_smul, mul_pow, norm_Y_sq hψ, item3 hψ hs ψx ψy hx hy]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    sq_abs, mul_pow]
  field_simp

/-- Pointwise form of the second bound of `lem:QB` (main.tex 915): for every point,
`|∂_z V_e|² ≤ 2e_z/τ₁² + 4ϑ θ't³|p|² + 4ϑ² e_z`. Hypotheses: unit `ψ`, `e`; `Re⟨ψ,∂ψ⟩ = 0`
(unit field); `0 < τ₁`, `0 ≤ θ ≤ 1`, `0 ≤ θ' ≤ ϑ` and `θ = θ' = 0` for `t ≤ τ₁` (cut off pair,
line 890). -/
theorem dzV_sq_le {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (ψx ψy : E)
    (hx : (⟪ψ, ψx⟫_ℂ).re = 0) (hy : (⟪ψ, ψy⟫_ℂ).re = 0) {τ₁ ϑ θv θd : ℝ} (hτ : 0 < τ₁)
    (hθ0 : 0 ≤ θv) (hθ1 : θv ≤ 1) (hd0 : 0 ≤ θd) (hdϑ : θd ≤ ϑ)
    (hcut : t e ψ ≤ τ₁ → θv = 0 ∧ θd = 0) :
    ‖dzV e ψ ψx ψy θv θd‖ ^ 2 ≤ 2 * ez ψ ψx ψy / τ₁ ^ 2
      + 4 * ϑ * (θd * (t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2)) + 4 * ϑ ^ 2 * ez ψ ψx ψy := by
  have hez := ez_nonneg' ψ ψx ψy
  have hϑ : 0 ≤ ϑ := hd0.trans hdϑ
  have hA : 0 ≤ 2 * ez ψ ψx ψy / τ₁ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hC : 0 ≤ 4 * ϑ ^ 2 * ez ψ ψx ψy := mul_nonneg (by positivity) hez
  by_cases hle : t e ψ ≤ τ₁
  · obtain ⟨h1, h2⟩ := hcut hle
    have hV : dzV e ψ ψx ψy θv θd = 0 := by simp [dzV, h1, h2]
    rw [hV, norm_zero, zero_pow two_ne_zero, h2]
    have h5 : 4 * ϑ * ((0 : ℝ) * (t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2)) = 0 := by ring
    rw [h5]
    linarith
  · push Not at hle
    have ht : 0 < t e ψ := hτ.trans hle
    have hs : s e ψ ≠ 0 := s_ne_of_t_pos ht
    -- the first term `θ ∂_z Y`
    have hb : ‖(θv : ℂ) • dzY e ψ ψx ψy‖ ^ 2 ≤ ez ψ ψx ψy / τ₁ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1 := item1 hψ he hs ψx ψy
      have hτt : τ₁ ^ 2 ≤ t e ψ ^ 2 := by nlinarith
      have h2 : ez ψ ψx ψy / t e ψ ^ 2 ≤ ez ψ ψx ψy / τ₁ ^ 2 :=
        div_le_div_of_nonneg_left hez (by positivity) hτt
      have h3 : θv ^ 2 ≤ 1 := by nlinarith
      have h4 : 0 ≤ ‖dzY e ψ ψx ψy‖ ^ 2 := sq_nonneg _
      calc θv ^ 2 * ‖dzY e ψ ψx ψy‖ ^ 2 ≤ 1 * ‖dzY e ψ ψx ψy‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 h4
        _ ≤ ez ψ ψx ψy / τ₁ ^ 2 := by rw [one_mul]; exact h1.trans h2
    -- the second term `θ'(∂_z t) Y`
    have hpq : ‖conj (p e ψ ψx ψy) + q e ψ ψx ψy‖ ^ 2
        ≤ 2 * ‖p e ψ ψx ψy‖ ^ 2 + 2 * ‖q e ψ ψx ψy‖ ^ 2 := by
      have h := sq_norm_add_le (conj (p e ψ ψx ψy)) (q e ψ ψx ψy)
      rwa [Complex.norm_conj] at h
    have hP0 : 0 ≤ t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2 := mul_nonneg (pow_nonneg ht.le 3) (sq_nonneg _)
    have hQ0 : 0 ≤ t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 := mul_nonneg (pow_nonneg ht.le 3) (sq_nonneg _)
    have hQ := tq_le_ez hψ he ψx ψy
    have ha : ‖((θd : ℂ) * dzt e ψ ψx ψy) • Y e ψ‖ ^ 2
        ≤ 2 * ϑ * (θd * (t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2)) + 2 * ϑ ^ 2 * ez ψ ψx ψy := by
      rw [norm_second_term_sq hψ ψx ψy hx hy hs θd]
      have h1 : t e ψ ^ 3 * ‖conj (p e ψ ψx ψy) + q e ψ ψx ψy‖ ^ 2
          ≤ 2 * (t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2) + 2 * (t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hpq (pow_nonneg ht.le 3)
        linarith
      have h2 : θd ^ 2 ≤ ϑ * θd := by nlinarith
      have h3 : θd ^ 2 ≤ ϑ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg θd),
        mul_le_mul_of_nonneg_right h2 hP0, mul_le_mul h3 hQ hQ0 (sq_nonneg ϑ)]
    have hsum := sq_norm_add_le (((θd : ℂ) * dzt e ψ ψx ψy) • Y e ψ) ((θv : ℂ) • dzY e ψ ψx ψy)
    unfold dzV
    have e1 : 2 * ez ψ ψx ψy / τ₁ ^ 2 = 2 * (ez ψ ψx ψy / τ₁ ^ 2) := by ring
    rw [e1]
    linarith

end Pointwise

/-! ## `V_e` and its honest Wirtinger derivative (main.tex 909, 915) -/

section Honest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `V_e = θ(t_e) P e / t_e` (main.tex 909). -/
noncomputable def Ve (θ : ℝ → ℝ) (e ψ : E) : E :=
  ((θ (t e ψ) : ℝ) : ℂ) • ((((t e ψ)⁻¹ : ℝ) : ℂ) • Pe ψ e)

/-- `P e / t = Y` (with the convention `0⁻¹ = 0` both sides vanish where `⟨e,ψ⟩ = 0`). -/
lemma Pe_div_t (e ψ : E) : (((t e ψ)⁻¹ : ℝ) : ℂ) • Pe ψ e = Y e ψ := by
  by_cases hs : s e ψ = 0
  · have h1 : ⟪ψ, e⟫_ℂ = 0 := by rw [inner_psi_e, hs, map_zero]
    rw [Pe, Y, h1, hs]
    simp
  · rw [Pe, Y, smul_smul, inner_psi_e]
    congr 1
    have hc := conj_s_ne hs
    push_cast
    rw [t_ofReal]
    field_simp

lemma Ve_eq (θ : ℝ → ℝ) (e ψ : E) : Ve θ e ψ = ((θ (t e ψ) : ℝ) : ℂ) • Y e ψ := by
  rw [Ve, Pe_div_t]

/-- The derivative of `V_e = θ(t) Y` along a curve: `θ'(t) dt • Y + θ(t) • dY`. -/
theorem hasDerivAt_Ve (θ : ℝ → ℝ) (θd : ℝ) (e : E) {c : ℝ → E} {v : E} {τ : ℝ}
    (hθ : HasDerivAt θ θd (t e (c τ))) (hc : HasDerivAt c v τ) (hs : s e (c τ) ≠ 0) :
    HasDerivAt (fun r => Ve θ e (c r))
      (((θd * dt e (c τ) v : ℝ) : ℂ) • Y e (c τ) + ((θ (t e (c τ)) : ℝ) : ℂ) • dY e (c τ) v) τ := by
  have hfun : (fun r => Ve θ e (c r)) = fun r => ((θ (t e (c r)) : ℝ) : ℂ) • Y e (c r) :=
    funext fun r => Ve_eq θ e (c r)
  rw [hfun]
  have h1 : HasDerivAt (fun r => ((θ (t e (c r)) : ℝ) : ℂ)) (((θd * dt e (c τ) v : ℝ) : ℂ)) τ :=
    (hθ.comp τ (hasDerivAt_t e hc)).ofReal_comp
  refine (h1.fun_smul (hasDerivAt_Y e hc hs)).congr_deriv ?_
  exact add_comm _ _

/-- `dzV` is the Wirtinger derivative `(∂ₓ - i∂ᵧ)/2` of `V_e` computed from honest partials. -/
theorem wirtinger_Ve (θ : ℝ → ℝ) (θd : ℝ) (e : E) (Ψ : ℝ → ℝ → E) (x0 y0 : ℝ) (ψx ψy : E)
    (hθ : HasDerivAt θ θd (t e (Ψ x0 y0)))
    (hx : HasDerivAt (fun x => Ψ x y0) ψx x0) (hy : HasDerivAt (fun w => Ψ x0 w) ψy y0)
    (hs : s e (Ψ x0 y0) ≠ 0) :
    (1 / 2 : ℂ) • (deriv (fun x => Ve θ e (Ψ x y0)) x0 - I • deriv (fun w => Ve θ e (Ψ x0 w)) y0)
      = dzV e (Ψ x0 y0) ψx ψy (θ (t e (Ψ x0 y0))) θd := by
  rw [(hasDerivAt_Ve θ θd e (c := fun x => Ψ x y0) (τ := x0) hθ hx hs).deriv,
    (hasDerivAt_Ve θ θd e (c := fun w => Ψ x0 w) (τ := y0) hθ hy hs).deriv, dzV, dzt, dzY]
  push_cast
  module

end Honest

/-! ## Integrated part -/

section Integrated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {X : Type*} [MeasurableSpace X]

/-- `e_z` along the fields. -/
noncomputable def ezF (ψ ψx ψy : X → E) (x : X) : ℝ := ez (ψ x) (ψx x) (ψy x)

/-- `χ(t) F`, `χ = 1 - θ`. -/
noncomputable def chiF (θ : ℝ → ℝ) (e : E) (ψ ψx ψy : X → E) (x : X) : ℝ :=
  (1 - θ (t e (ψ x))) * F (ψ x) (ψx x) (ψy x)

/-- `θ'(t) t³ |p|²`. -/
noncomputable def pF (θ' : ℝ → ℝ) (e : E) (ψ ψx ψy : X → E) (x : X) : ℝ :=
  θ' (t e (ψ x)) * (t e (ψ x) ^ 3 * ‖p e (ψ x) (ψx x) (ψy x)‖ ^ 2)

/-- `θ'(t) t³ |q|²`. -/
noncomputable def qF (θ' : ℝ → ℝ) (e : E) (ψ ψx ψy : X → E) (x : X) : ℝ :=
  θ' (t e (ψ x)) * (t e (ψ x) ^ 3 * ‖q e (ψ x) (ψx x) (ψy x)‖ ^ 2)

/-- `|∂_z V_e|²`. -/
noncomputable def VF (θ θ' : ℝ → ℝ) (e : E) (ψ ψx ψy : X → E) (x : X) : ℝ :=
  ‖dzV e (ψ x) (ψx x) (ψy x) (θ (t e (ψ x))) (θ' (t e (ψ x)))‖ ^ 2

/-- Lemma `lem:QB`, main.tex 911 to 916, over a measure space, for abstract `θ, θ'` with the
properties of a cut off pair (line 890) that the proof uses.

Hypotheses and their source:
* `hτ, hθ, hθ', hcut`: line 890 (`0 < τ₁`, `θ` into `[0,1]`, `θ` nondecreasing so `θ' ≥ 0`,
  `ϑ = sup θ'`, `θ = 0` on `(-∞, τ₁]`, hence also `θ' = 0` there); `θ'` need not be `deriv θ`.
* `he, hψ`: `e` a unit vector (line 893), `ψ` a unit frame (line 877).
* `hx, hy`: `Re⟨ψ,∂ψ⟩ = 0`, forced by `|ψ| = 1` (`ChartFormulas.re_inner_deriv_of_unit`).
* `iez, iχ, ip, iq`: integrability, automatic on the paper's compact `Ω` with smooth data.
* `flux`: the weighted flux identity of `lem:QA`, line 895, with `δ_Ω(P,e) = 0`.
Integrability of `|∂_z V_e|²` is not assumed (it is not needed). -/
theorem QB_integrated (μ : Measure X) (e : E) (ψ ψx ψy : X → E) (θ θ' : ℝ → ℝ) (τ₁ ϑ : ℝ)
    (hτ : 0 < τ₁) (hθ : ∀ r, 0 ≤ θ r ∧ θ r ≤ 1) (hθ' : ∀ r, 0 ≤ θ' r ∧ θ' r ≤ ϑ)
    (hcut : ∀ r, r ≤ τ₁ → θ r = 0 ∧ θ' r = 0)
    (he : ‖e‖ = 1) (hψ : ∀ x, ‖ψ x‖ = 1)
    (hx : ∀ x, (⟪ψ x, ψx x⟫_ℂ).re = 0) (hy : ∀ x, (⟪ψ x, ψy x⟫_ℂ).re = 0)
    (iez : Integrable (ezF ψ ψx ψy) μ) (iχ : Integrable (chiF θ e ψ ψx ψy) μ)
    (ip : Integrable (pF θ' e ψ ψx ψy) μ) (iq : Integrable (qF θ' e ψ ψx ψy) μ)
    (flux : ∫ x, chiF θ e ψ ψx ψy x ∂μ + 2 * ∫ x, pF θ' e ψ ψx ψy x ∂μ
      = 0 + 2 * ∫ x, qF θ' e ψ ψx ψy x ∂μ) :
    ∫ x, pF θ' e ψ ψx ψy x ∂μ ≤ (ϑ + 1) * ∫ x, ezF ψ ψx ψy x ∂μ
    ∧ ∫ x, VF θ θ' e ψ ψx ψy x ∂μ
      ≤ (2 / τ₁ ^ 2 + 8 * ϑ ^ 2 + 4 * ϑ) * ∫ x, ezF ψ ψx ψy x ∂μ := by
  have hϑ : 0 ≤ ϑ := (hθ' 0).1.trans (hθ' 0).2
  -- first bound
  have hpt : ∀ x, 2 * qF θ' e ψ ψx ψy x - chiF θ e ψ ψx ψy x
      ≤ 2 * (ϑ + 1) * ezF ψ ψx ψy x := by
    intro x
    have h := first_pointwise (F_ge_neg_two_ez (hψ x) (ψx x) (ψy x)) (ez_nonneg' _ _ _)
      (mul_nonneg (pow_nonneg (t_nonneg e (ψ x)) 3) (sq_nonneg ‖q e (ψ x) (ψx x) (ψy x)‖))
      (tq_le_ez (hψ x) he (ψx x) (ψy x)) (hθ (t e (ψ x))).1 (hθ (t e (ψ x))).2
      (hθ' (t e (ψ x))).1 (hθ' (t e (ψ x))).2
    simp only [qF, chiF, ezF]
    linarith
  have hmono : ∫ x, (2 * qF θ' e ψ ψx ψy x - chiF θ e ψ ψx ψy x) ∂μ
      ≤ ∫ x, 2 * (ϑ + 1) * ezF ψ ψx ψy x ∂μ :=
    integral_mono ((iq.const_mul 2).sub iχ) (iez.const_mul _) hpt
  rw [integral_sub (iq.const_mul 2) iχ, integral_const_mul, integral_const_mul] at hmono
  have first : ∫ x, pF θ' e ψ ψx ψy x ∂μ ≤ (ϑ + 1) * ∫ x, ezF ψ ψx ψy x ∂μ := by linarith
  refine ⟨first, ?_⟩
  -- second bound
  have hpt2 : ∀ x, VF θ θ' e ψ ψx ψy x
      ≤ (2 / τ₁ ^ 2 + 4 * ϑ ^ 2) * ezF ψ ψx ψy x + 4 * ϑ * pF θ' e ψ ψx ψy x := by
    intro x
    have h := dzV_sq_le (hψ x) he (ψx x) (ψy x) (hx x) (hy x) hτ (hθ (t e (ψ x))).1
      (hθ (t e (ψ x))).2 (hθ' (t e (ψ x))).1 (hθ' (t e (ψ x))).2 (fun h => hcut (t e (ψ x)) h)
    simp only [VF, ezF, pF]
    have e1 : 2 * ez (ψ x) (ψx x) (ψy x) / τ₁ ^ 2 = 2 / τ₁ ^ 2 * ez (ψ x) (ψx x) (ψy x) := by
      ring
    rw [e1] at h
    linarith
  have hg : Integrable
      (fun x => (2 / τ₁ ^ 2 + 4 * ϑ ^ 2) * ezF ψ ψx ψy x + 4 * ϑ * pF θ' e ψ ψx ψy x) μ :=
    (iez.const_mul _).add (ip.const_mul _)
  have hV0 : ∀ x, 0 ≤ VF θ θ' e ψ ψx ψy x := fun x => by unfold VF; positivity
  have hmono2 := integral_mono_of_nonneg (Filter.Eventually.of_forall hV0) hg
    (Filter.Eventually.of_forall hpt2)
  rw [integral_add (iez.const_mul _) (ip.const_mul _), integral_const_mul,
    integral_const_mul] at hmono2
  have h4 : 4 * ϑ * ∫ x, pF θ' e ψ ψx ψy x ∂μ
      ≤ 4 * ϑ * ((ϑ + 1) * ∫ x, ezF ψ ψx ψy x ∂μ) :=
    mul_le_mul_of_nonneg_left first (by linarith)
  linarith

/-! ### The cut off pair of line 890 -/

/-- A cut off pair (main.tex 890): `0 < τ₁ < τ₂ < 1`, `θ : ℝ → [0,1]` smooth and nondecreasing,
`θ = 0` on `(-∞, τ₁]`, `θ = 1` on `[τ₂, ∞)`. The paper's extra condition
`sup θ' ≤ 2/(τ₂ - τ₁)` is not used in `lem:QB` and is omitted, so the results below hold for a
larger class. -/
structure CutoffPair where
  τ₁ : ℝ
  τ₂ : ℝ
  θ : ℝ → ℝ
  τ₁_pos : 0 < τ₁
  τ₁_lt_τ₂ : τ₁ < τ₂
  τ₂_lt_one : τ₂ < 1
  smooth : ContDiff ℝ ∞ θ
  mono : Monotone θ
  nonneg : ∀ r, 0 ≤ θ r
  le_one : ∀ r, θ r ≤ 1
  eq_zero : ∀ r, r ≤ τ₁ → θ r = 0
  eq_one : ∀ r, τ₂ ≤ r → θ r = 1

namespace CutoffPair

variable (C : CutoffPair)

lemma deriv_eq_zero_of_le {r : ℝ} (hr : r ≤ C.τ₁) : deriv C.θ r = 0 := by
  apply IsLocalMin.deriv_eq_zero
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [C.eq_zero r hr]
  exact C.nonneg y

lemma deriv_eq_zero_of_ge {r : ℝ} (hr : C.τ₂ ≤ r) : deriv C.θ r = 0 := by
  apply IsLocalMax.deriv_eq_zero
  refine Filter.Eventually.of_forall (fun y => ?_)
  rw [C.eq_one r hr]
  exact C.le_one y

lemma deriv_nonneg (r : ℝ) : 0 ≤ deriv C.θ r := C.mono.deriv_nonneg

lemma continuous_deriv : Continuous (deriv C.θ) := by
  have h1 : ContDiff ℝ 1 C.θ := C.smooth.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  exact h1.continuous_deriv le_rfl

lemma bddAbove_deriv : BddAbove (Set.range (deriv C.θ)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := C.τ₁) (b := C.τ₂)).bddAbove_image
    C.continuous_deriv.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨r, rfl⟩
  by_cases h1 : r ≤ C.τ₁
  · rw [C.deriv_eq_zero_of_le h1]; exact le_max_right _ _
  by_cases h2 : C.τ₂ ≤ r
  · rw [C.deriv_eq_zero_of_ge h2]; exact le_max_right _ _
  push Not at h1 h2
  exact (hM (Set.mem_image_of_mem _ ⟨h1.le, h2.le⟩)).trans (le_max_left _ _)

/-- `ϑ := sup θ'` (main.tex 890). -/
noncomputable def vartheta : ℝ := sSup (Set.range (deriv C.θ))

lemma deriv_le_vartheta (r : ℝ) : deriv C.θ r ≤ C.vartheta :=
  le_csSup C.bddAbove_deriv ⟨r, rfl⟩

end CutoffPair

/-- Lemma `lem:QB`, main.tex 911 to 916, for a cut off pair as defined on line 890, with
`θ' = deriv θ` and `ϑ = sup θ'`: with zero defect,
`∫ θ'(t)t³|p|² ≤ (ϑ+1) ∫ e_z` and `∫ |∂_z V_e|² ≤ (2/τ₁² + 8ϑ² + 4ϑ) ∫ e_z`.
Hypotheses as in `QB_integrated`; `flux` is the identity of `lem:QA` (line 895) with
`δ_Ω(P,e) = 0`. -/
theorem QB (C : CutoffPair) (μ : Measure X) (e : E) (ψ ψx ψy : X → E)
    (he : ‖e‖ = 1) (hψ : ∀ x, ‖ψ x‖ = 1)
    (hx : ∀ x, (⟪ψ x, ψx x⟫_ℂ).re = 0) (hy : ∀ x, (⟪ψ x, ψy x⟫_ℂ).re = 0)
    (iez : Integrable (ezF ψ ψx ψy) μ) (iχ : Integrable (chiF C.θ e ψ ψx ψy) μ)
    (ip : Integrable (pF (deriv C.θ) e ψ ψx ψy) μ) (iq : Integrable (qF (deriv C.θ) e ψ ψx ψy) μ)
    (flux : ∫ x, chiF C.θ e ψ ψx ψy x ∂μ + 2 * ∫ x, pF (deriv C.θ) e ψ ψx ψy x ∂μ
      = 0 + 2 * ∫ x, qF (deriv C.θ) e ψ ψx ψy x ∂μ) :
    ∫ x, pF (deriv C.θ) e ψ ψx ψy x ∂μ ≤ (C.vartheta + 1) * ∫ x, ezF ψ ψx ψy x ∂μ
    ∧ ∫ x, VF C.θ (deriv C.θ) e ψ ψx ψy x ∂μ
      ≤ (2 / C.τ₁ ^ 2 + 8 * C.vartheta ^ 2 + 4 * C.vartheta) * ∫ x, ezF ψ ψx ψy x ∂μ :=
  QB_integrated μ e ψ ψx ψy C.θ (deriv C.θ) C.τ₁ C.vartheta C.τ₁_pos
    (fun r => ⟨C.nonneg r, C.le_one r⟩) (fun r => ⟨C.deriv_nonneg r, C.deriv_le_vartheta r⟩)
    (fun r hr => ⟨C.eq_zero r hr, C.deriv_eq_zero_of_le hr⟩) he hψ hx hy iez iχ ip iq flux

/-- Numerical check of `K` against main.tex 924: `K(1/200, 400) = 1361600`,
`K(1/4, 8) = 576`. -/
theorem K_values :
    2 / (1 / 200 : ℝ) ^ 2 + 8 * 400 ^ 2 + 4 * 400 = 1361600
      ∧ 2 / (1 / 4 : ℝ) ^ 2 + 8 * 8 ^ 2 + 4 * 8 = 576 := by
  constructor <;> norm_num

end Integrated

/-! ## Instances -/

section Instances

/-- The constant data: `ψ = (1,0)`, `e = (3/5, 4/5)`, `∂ₓψ = (0,1)`, `∂ᵧψ = 0` in `ℂ²`. -/
lemma beta_zero (e ψ : EuclideanSpace ℂ (Fin 2)) : beta e ψ 0 = 0 := by
  simp [beta, dY]

lemma u0_norm : ‖u0‖ = 1 := single_norm 0
lemma u1_norm : ‖u1‖ = 1 := single_norm 1
lemma u01 : ⟪u0, u1⟫_ℂ = 0 := single_inner01

lemma pq_inst : p (eI u0 u1) u0 u1 0 = -50 / 27 ∧ q (eI u0 u1) u0 u1 0 = -50 / 27 := by
  have hb1 := beta_I u0_norm u1_norm u01 1
  rw [one_smul] at hb1
  rw [p_eq, q_eq, hb1, beta_zero]
  constructor <;> ring

lemma norm_inst_sq : ‖(-50 / 27 : ℂ)‖ ^ 2 = 2500 / 729 := by
  rw [show (-50 / 27 : ℂ) = ((-50 / 27 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  norm_num

lemma ez_inst : ez u0 u1 (0 : EuclideanSpace ℂ (Fin 2)) = 1 / 4 := by
  have hQ : Q u0 (dz u1 (0 : EuclideanSpace ℂ (Fin 2))) = (1 / 2 : ℂ) • u1 := by
    simp only [dz, smul_zero, sub_zero, Q, inner_smul_right, u01, mul_zero, zero_smul]
  rw [ez, hQ, norm_smul, u1_norm, mul_one]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]; norm_num

lemma F_inst : F u0 u1 (0 : EuclideanSpace ℂ (Fin 2)) = 0 := by
  simp [F, Q]

lemma t_inst : t (eI u0 u1) u0 = 9 / 25 := t_I u0_norm u01

/-- Non-vacuity of `dzV_sq_le` and `first_pointwise`: all hypotheses hold together at the point
`ψ = (1,0)`, `e = (3/5,4/5)`, `∂ₓψ = (0,1)`, `∂ᵧψ = 0`, with `τ₁ = 1/4`, `ϑ = 1`, `θ = 1/2`,
`θ' = 1`, where `t = 9/25 > τ₁`, `e_z = 1/4`, `F = 0`, `p = q = -50/27`, `t³|p|² = 4/25`. -/
theorem pointwise_instance :
    ‖u0‖ = 1 ∧ ‖eI u0 u1‖ = 1
      ∧ (⟪u0, u1⟫_ℂ).re = 0 ∧ (⟪u0, (0 : EuclideanSpace ℂ (Fin 2))⟫_ℂ).re = 0
      ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
      ∧ (t (eI u0 u1) u0 ≤ 1 / 4 → (1 / 2 : ℝ) = 0 ∧ (1 : ℝ) = 0)
      ∧ -2 * ez u0 u1 (0 : EuclideanSpace ℂ (Fin 2)) ≤ F u0 u1 0
      ∧ 0 ≤ t (eI u0 u1) u0 ^ 3 * ‖q (eI u0 u1) u0 u1 0‖ ^ 2
      ∧ t (eI u0 u1) u0 ^ 3 * ‖q (eI u0 u1) u0 u1 0‖ ^ 2 ≤ ez u0 u1 0
      ∧ t (eI u0 u1) u0 = 9 / 25 ∧ ez u0 u1 (0 : EuclideanSpace ℂ (Fin 2)) = 1 / 4
      ∧ F u0 u1 (0 : EuclideanSpace ℂ (Fin 2)) = 0
      ∧ t (eI u0 u1) u0 ^ 3 * ‖p (eI u0 u1) u0 u1 0‖ ^ 2 = 4 / 25 := by
  have h0 := u0_norm
  have h1 := u1_norm
  have h01 := u01
  refine ⟨h0, norm_eI h0 h1 h01, by rw [h01, zero_re], by rw [inner_zero_right, zero_re],
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_,
    F_ge_neg_two_ez h0 _ _, mul_nonneg (pow_nonneg (t_nonneg _ _) 3) (sq_nonneg _),
    tq_le_ez h0 (norm_eI h0 h1 h01) _ _, t_inst, ez_inst, F_inst, ?_⟩
  · rw [t_inst]; intro h; norm_num at h
  · rw [t_inst, pq_inst.1, norm_inst_sq]
    norm_num

/-- Instance data for `QB_integrated`: `θ = 0` on `(-∞, 1/4]`, `1/2` after; `θ' = 0` on
`(-∞, 1/4]`, `1` after; `τ₁ = 1/4`, `ϑ = 1`. -/
noncomputable def θI (r : ℝ) : ℝ := if r ≤ 1 / 4 then 0 else 1 / 2
noncomputable def θI' (r : ℝ) : ℝ := if r ≤ 1 / 4 then 0 else 1

/-- The constant fields on `Bool`. -/
noncomputable def ψI : Bool → EuclideanSpace ℂ (Fin 2) := fun _ => u0
noncomputable def ψxI : Bool → EuclideanSpace ℂ (Fin 2) := fun _ => u1
noncomputable def ψyI : Bool → EuclideanSpace ℂ (Fin 2) := fun _ => 0

lemma flux_inst (θ θ' : ℝ → ℝ) :
    ∫ x, chiF θ (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
        + 2 * ∫ x, pF θ' (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
      = 0 + 2 * ∫ x, qF θ' (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true) := by
  rw [integral_dirac, integral_dirac, integral_dirac]
  simp only [chiF, pF, qF, ψI, ψxI, ψyI, F_inst, pq_inst.1, pq_inst.2, mul_zero]

/-- Non-vacuity of `QB_integrated`: every hypothesis holds for the Dirac mass at `true` on
`Bool` with the constant fields above, and the quantities are nonzero:
`∫ e_z = 1/4`, `∫ θ'(t)t³|p|² = 4/25`. -/
theorem integrated_instance :
    (0 : ℝ) < 1 / 4 ∧ (∀ r, 0 ≤ θI r ∧ θI r ≤ 1) ∧ (∀ r, 0 ≤ θI' r ∧ θI' r ≤ 1)
      ∧ (∀ r, r ≤ 1 / 4 → θI r = 0 ∧ θI' r = 0)
      ∧ ‖eI u0 u1‖ = 1 ∧ (∀ x, ‖ψI x‖ = 1)
      ∧ (∀ x, (⟪ψI x, ψxI x⟫_ℂ).re = 0) ∧ (∀ x, (⟪ψI x, ψyI x⟫_ℂ).re = 0)
      ∧ Integrable (ezF ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (chiF θI (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (pF θI' (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (qF θI' (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ (∫ x, chiF θI (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
          + 2 * ∫ x, pF θI' (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
        = 0 + 2 * ∫ x, qF θI' (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true))
      ∧ ∫ x, ezF ψI ψxI ψyI x ∂(Measure.dirac true) = 1 / 4
      ∧ ∫ x, pF θI' (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true) = 4 / 25 := by
  have h0 := u0_norm
  have h1 := u1_norm
  have h01 := u01
  refine ⟨by norm_num, ?_, ?_, ?_, norm_eI h0 h1 h01, fun _ => h0,
    fun _ => by simp only [ψI, ψxI]; rw [h01, zero_re],
    fun _ => by simp only [ψI, ψyI]; rw [inner_zero_right, zero_re],
    Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite,
    flux_inst θI θI', ?_, ?_⟩
  · intro r; unfold θI; split_ifs <;> norm_num
  · intro r; unfold θI'; split_ifs <;> norm_num
  · intro r hr
    exact ⟨ite_eq_left_iff.2 (fun h => absurd hr h), ite_eq_left_iff.2 (fun h => absurd hr h)⟩
  · rw [integral_dirac]; exact ez_inst
  · have hθ : θI' (9 / 25) = 1 := by unfold θI'; norm_num
    rw [integral_dirac]
    simp only [pF, ψI, ψxI, ψyI]
    rw [t_inst, hθ, pq_inst.1, norm_inst_sq]
    norm_num

/-- A cut off pair: `θ(r) = smoothTransition(4(r - 1/4))`, `τ₁ = 1/4`, `τ₂ = 1/2`. -/
noncomputable def stdPair : CutoffPair where
  τ₁ := 1 / 4
  τ₂ := 1 / 2
  θ := fun r => Real.smoothTransition (4 * (r - 1 / 4))
  τ₁_pos := by norm_num
  τ₁_lt_τ₂ := by norm_num
  τ₂_lt_one := by norm_num
  smooth := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => 4 * (r - 1 / 4)) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  mono := by
    intro a b hab
    exact Real.smoothTransition.monotone (by linarith : 4 * (a - 1 / 4) ≤ 4 * (b - 1 / 4))
  nonneg := fun r => Real.smoothTransition.nonneg _
  le_one := fun r => Real.smoothTransition.le_one _
  eq_zero := by
    intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (r - 1 / 4) ≤ 0)
  eq_one := by
    intro r hr
    exact Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * (r - 1 / 4))

/-- Non-vacuity of `QB`: the cut off pair `stdPair` with the constant fields on the Dirac mass
satisfies every hypothesis, and `∫ e_z = 1/4 ≠ 0`. -/
theorem QB_instance :
    ‖eI u0 u1‖ = 1 ∧ (∀ x, ‖ψI x‖ = 1)
      ∧ (∀ x, (⟪ψI x, ψxI x⟫_ℂ).re = 0) ∧ (∀ x, (⟪ψI x, ψyI x⟫_ℂ).re = 0)
      ∧ Integrable (ezF ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (chiF stdPair.θ (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (pF (deriv stdPair.θ) (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ Integrable (qF (deriv stdPair.θ) (eI u0 u1) ψI ψxI ψyI) (Measure.dirac true)
      ∧ (∫ x, chiF stdPair.θ (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
          + 2 * ∫ x, pF (deriv stdPair.θ) (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true)
        = 0 + 2 * ∫ x, qF (deriv stdPair.θ) (eI u0 u1) ψI ψxI ψyI x ∂(Measure.dirac true))
      ∧ ∫ x, ezF ψI ψxI ψyI x ∂(Measure.dirac true) = 1 / 4 := by
  obtain ⟨-, -, -, -, he, hψ, hx, hy, iez, -, -, -, -, hez, -⟩ := integrated_instance
  exact ⟨he, hψ, hx, hy, iez, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite,
    flux_inst _ _, hez⟩

/-- Non-vacuity of `hasDerivAt_Ve` and `wirtinger_Ve`: the honest family `Ψf` of
`ChartFormulas` at the origin, `e = (3/5,4/5)`, `θ = id`. -/
theorem honest_instance :
    HasDerivAt (fun r : ℝ => r) 1 (t (eI u0 u1) (Ψf u0 u1 0 0))
      ∧ HasDerivAt (fun x => Ψf u0 u1 x 0) u1 0
      ∧ HasDerivAt (fun w => Ψf u0 u1 0 w) ((2 + I) • u1) 0
      ∧ s (eI u0 u1) (Ψf u0 u1 0 0) ≠ 0 := by
  obtain ⟨hx, hy⟩ := family_partials (e0 := u0) (e1 := u1)
  refine ⟨hasDerivAt_id _, hx, hy, ?_⟩
  rw [Ψf_zero, s_I u0_norm u01]
  norm_num

end Instances

end Qgeo.QBLemma

#print axioms Qgeo.QBLemma.F_eq_two_mul
#print axioms Qgeo.QBLemma.F_ge_neg_two_ez
#print axioms Qgeo.QBLemma.tq_le_ez
#print axioms Qgeo.QBLemma.first_pointwise
#print axioms Qgeo.QBLemma.norm_second_term_sq
#print axioms Qgeo.QBLemma.dzV_sq_le
#print axioms Qgeo.QBLemma.hasDerivAt_Ve
#print axioms Qgeo.QBLemma.wirtinger_Ve
#print axioms Qgeo.QBLemma.QB_integrated
#print axioms Qgeo.QBLemma.QB
#print axioms Qgeo.QBLemma.K_values
#print axioms Qgeo.QBLemma.pointwise_instance
#print axioms Qgeo.QBLemma.integrated_instance
#print axioms Qgeo.QBLemma.QB_instance
#print axioms Qgeo.QBLemma.honest_instance
