import Mathlib

/-!
# Chart formulas (Lemma `lem:Q0`) and the pointwise algebra of the weighted flux identity

Machine check of `qgeo/paper/main.tex`, appendix "Theorem Q":
* conventions, line 881: `t = |⟨e,ψ⟩|²`, `Y = ψ/⟨e,ψ⟩`, `y = Y - e ⊥ e`, `1 + |y|² = 1/t`,
  `ψ_e = Pe/t^{1/2}`, `a_e = i⟨ψ_e, dψ_e⟩`;
* Lemma `lem:Q0` (chart formulas), lines 883 to 888, items (1) to (5);
* the pointwise part of the proof of Lemma `lem:QA` (weighted flux identity), lines 892 to 900.

## Conventions (the same as `lean/wip/Densities.lean`)

* `⟪u, v⟫_ℂ` is conjugate linear in the FIRST argument (paper line 877).
* `Q v = v - ⟪ψ, v⟫ ψ`, `∂_z = (∂ₓ - i∂ᵧ)/2`, `∂_z̄ = (∂ₓ + i∂ᵧ)/2`, `e_z = |Q ∂_z ψ|²`.

## Modelling at one point

The data at a point are a unit vector `ψ`, a unit vector `e` with `s = ⟨e,ψ⟩ ≠ 0`, and the two
Cartesian derivative vectors `ψx = ∂ₓψ`, `ψy = ∂ᵧψ`. Since `|ψ| = 1` along the family, they obey
`Re⟨ψ,ψx⟩ = Re⟨ψ,ψy⟩ = 0` (proved for an honest curve in `re_inner_deriv_of_unit`); these two
hypotheses are used only in items (3), (4), (5). All other derivatives are BUILT from `ψx, ψy`:
* `dY e ψ v = s⁻¹ v - (⟨e,v⟩/s²) ψ` is the derivative of `Y = ψ/s` in a direction in which `ψ`
  has derivative `v` (quotient rule). The derivative of `y = Y - e` is the same vector.
* `dt e ψ v = 2 Re(s̄ ⟨e,v⟩)` is the derivative of `t = s̄ s` (NOT taken from `t = 1/(1+|y|²)`).
* `dpsiE e ψ v` is the product rule derivative of `ψ_e = t^{-1/2} (⟨ψ,e⟩ ψ)`.
* Wirtinger derivatives are `(f_x ∓ i f_y)/2` of these Cartesian derivatives (`dzY`, `dzbY`, `dzt`).
* A one form is its pair of Cartesian components; `a_e(∂_v) = i⟨ψ_e, ∂_vψ_e⟩`.
* The coefficient of `α ∧ β` on `dx ∧ dy` is `wedge α_x α_y β_x β_y = α_x β_y - α_y β_x`.
The section `Honest` proves with `HasDerivAt` that for any differentiable curve (hence for each
partial derivative of a two variable family) `s, Y, y, t, ψ_e` have exactly these derivatives,
so the pointwise formulas are what differentiation gives.

Stays on paper: `d a_e = F dx∧dy` (inherited, line 881), Stokes, and the integrals of `lem:QA`.
-/

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Qgeo.ChartFormulas

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `Q = 1 - |ψ⟩⟨ψ|`. -/
noncomputable def Q (ψ v : E) : E := v - ⟪ψ, v⟫_ℂ • ψ

/-- `∂_z ψ = (∂ₓψ - i ∂ᵧψ)/2`. -/
noncomputable def dz (ψx ψy : E) : E := (1 / 2 : ℂ) • (ψx - I • ψy)

/-- `e_z = |Q ∂_z ψ|²`. -/
noncomputable def ez (ψ ψx ψy : E) : ℝ := ‖Q ψ (dz ψx ψy)‖ ^ 2

/-- `s = ⟨e,ψ⟩`. -/
noncomputable def s (e ψ : E) : ℂ := ⟪e, ψ⟫_ℂ

/-- `t = t_e = |⟨e,ψ⟩|²`. -/
noncomputable def t (e ψ : E) : ℝ := normSq (s e ψ)

/-- `Y = ψ/⟨e,ψ⟩`. -/
noncomputable def Y (e ψ : E) : E := (s e ψ)⁻¹ • ψ

/-- `y = Y - e`. -/
noncomputable def y (e ψ : E) : E := Y e ψ - e

/-- Derivative of `Y` (and of `y`) in a direction in which `ψ` has derivative `v`. -/
noncomputable def dY (e ψ v : E) : E := (s e ψ)⁻¹ • v - (⟪e, v⟫_ℂ / s e ψ ^ 2) • ψ

/-- `∂_z y = (∂ₓy - i∂ᵧy)/2`. -/
noncomputable def dzY (e ψ ψx ψy : E) : E := (1 / 2 : ℂ) • (dY e ψ ψx - I • dY e ψ ψy)

/-- `∂_z̄ y = (∂ₓy + i∂ᵧy)/2`. -/
noncomputable def dzbY (e ψ ψx ψy : E) : E := (1 / 2 : ℂ) • (dY e ψ ψx + I • dY e ψ ψy)

/-- `β(∂_v) = ⟨y, ∂_v y⟩`, the one form `β = ⟨y, dy⟩` of the proof of (5). -/
noncomputable def beta (e ψ v : E) : ℂ := ⟪y e ψ, dY e ψ v⟫_ℂ

/-- `q = ⟨y, ∂_z y⟩`. -/
noncomputable def q (e ψ ψx ψy : E) : ℂ := ⟪y e ψ, dzY e ψ ψx ψy⟫_ℂ

/-- `p = ⟨y, ∂_z̄ y⟩`. -/
noncomputable def p (e ψ ψx ψy : E) : ℂ := ⟪y e ψ, dzbY e ψ ψx ψy⟫_ℂ

/-- Derivative of `t = s̄ s` in a direction in which `ψ` has derivative `v`. -/
noncomputable def dt (e ψ v : E) : ℝ := 2 * (conj (s e ψ) * ⟪e, v⟫_ℂ).re

/-- `∂_z t = (tₓ - i tᵧ)/2`. -/
noncomputable def dzt (e ψ ψx ψy : E) : ℂ := ((dt e ψ ψx : ℂ) - I * (dt e ψ ψy : ℂ)) / 2

/-- `P e = ⟨ψ,e⟩ ψ` for `P = |ψ⟩⟨ψ|`. -/
noncomputable def Pe (ψ e : E) : E := ⟪ψ, e⟫_ℂ • ψ

/-- Derivative of `P e` (product rule). -/
noncomputable def dPe (ψ e v : E) : E := ⟪v, e⟫_ℂ • ψ + ⟪ψ, e⟫_ℂ • v

/-- `ψ_e = P e / t^{1/2}`. -/
noncomputable def psiE (e ψ : E) : E := (((Real.sqrt (t e ψ))⁻¹ : ℝ) : ℂ) • Pe ψ e

/-- Derivative of `ψ_e` (product rule, `d(t^{-1/2}) = -dt/(2 t^{3/2})`). -/
noncomputable def dpsiE (e ψ v : E) : E :=
  (((Real.sqrt (t e ψ))⁻¹ : ℝ) : ℂ) • dPe ψ e v
    + ((-(dt e ψ v) / (2 * Real.sqrt (t e ψ) ^ 3) : ℝ) : ℂ) • Pe ψ e

/-- `a_e(∂_v) = i⟨ψ_e, ∂_v ψ_e⟩` (a complex number; item (4) shows it is real). -/
noncomputable def ae (e ψ v : E) : ℂ := I * ⟪psiE e ψ, dpsiE e ψ v⟫_ℂ

/-- Coefficient of `(a₁dx + a₂dy) ∧ (b₁dx + b₂dy)` on `dx ∧ dy`. -/
def wedge (a1 a2 b1 b2 : ℝ) : ℝ := a1 * b2 - a2 * b1

/-! ### Basic facts -/

lemma inner_self_of_unit {ψ : E} (hψ : ‖ψ‖ = 1) : ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ]; simp

lemma inner_Q_left {ψ : E} (hψ : ‖ψ‖ = 1) (v : E) : ⟪ψ, Q ψ v⟫_ℂ = 0 := by
  rw [Q, inner_sub_right, inner_smul_right, inner_self_of_unit hψ, mul_one, sub_self]

lemma inner_Q_right {ψ : E} (hψ : ‖ψ‖ = 1) (v : E) : ⟪Q ψ v, ψ⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_Q_left hψ, map_zero]

lemma inner_Q_Q {ψ : E} (hψ : ‖ψ‖ = 1) (u v : E) :
    ⟪Q ψ u, Q ψ v⟫_ℂ = ⟪u, Q ψ v⟫_ℂ := by
  rw [show Q ψ u = u - ⟪ψ, u⟫_ℂ • ψ from rfl, inner_sub_left, inner_smul_left,
    inner_Q_left hψ, mul_zero, sub_zero]

lemma norm_Q_sq {ψ : E} (hψ : ‖ψ‖ = 1) (v : E) :
    ‖Q ψ v‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 := by
  rw [Q, norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hψ, mul_one,
    ← inner_conj_symm v ψ, Complex.mul_conj, RCLike.re_to_complex, ofReal_re,
    ← Complex.sq_norm]
  ring

lemma t_eq_norm_sq (e ψ : E) : t e ψ = ‖s e ψ‖ ^ 2 := by
  rw [t, Complex.normSq_eq_norm_sq]

lemma t_ofReal (e ψ : E) : ((t e ψ : ℝ) : ℂ) = conj (s e ψ) * s e ψ := by
  rw [t, Complex.normSq_eq_conj_mul_self]

lemma t_pos {e ψ : E} (hs : s e ψ ≠ 0) : 0 < t e ψ := Complex.normSq_pos.2 hs

lemma conj_s_ne {e ψ : E} (hs : s e ψ ≠ 0) : conj (s e ψ) ≠ 0 := by
  rwa [Ne, map_eq_zero]

lemma inner_psi_e (e ψ : E) : ⟪ψ, e⟫_ℂ = conj (s e ψ) := (inner_conj_symm ψ e).symm

lemma rel_sqrt {e ψ : E} (hs : s e ψ ≠ 0) :
    ((Real.sqrt (t e ψ) : ℝ) : ℂ) ^ 2 = conj (s e ψ) * s e ψ := by
  rw [← ofReal_pow, Real.sq_sqrt (t_pos hs).le, t_ofReal]

/-! ### Line 881: `y ⊥ e` and `1 + |y|² = 1/t` -/

/-- main.tex 881: `y = Y - e ⊥ e`. -/
theorem inner_e_y {e ψ : E} (he : ‖e‖ = 1) (hs : s e ψ ≠ 0) : ⟪e, y e ψ⟫_ℂ = 0 := by
  rw [y, Y, inner_sub_right, inner_smul_right, inner_self_of_unit he]
  change (s e ψ)⁻¹ * s e ψ - 1 = 0
  rw [inv_mul_cancel₀ hs, sub_self]

lemma norm_Y_sq {e ψ : E} (hψ : ‖ψ‖ = 1) : ‖Y e ψ‖ ^ 2 = (t e ψ)⁻¹ := by
  rw [Y, norm_smul, hψ, mul_one, norm_inv, t_eq_norm_sq, inv_pow]

/-- main.tex 881: `1 + |y|² = 1/t`. -/
theorem one_add_norm_y_sq {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (hs : s e ψ ≠ 0) :
    1 + ‖y e ψ‖ ^ 2 = 1 / t e ψ := by
  have hY : Y e ψ = y e ψ + e := by rw [y, sub_add_cancel]
  have h := norm_Y_sq (e := e) hψ
  have h0 : ⟪y e ψ, e⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_e_y he hs, map_zero]
  rw [hY, norm_add_sq (𝕜 := ℂ), he, h0, map_zero, mul_zero, add_zero, one_pow] at h
  rw [one_div]
  linarith

/-! ### The derivative of `Y` -/

/-- The proof of (1): `∂(ψ/s) = Q∂ψ/s - ψ⟨e,Q∂ψ⟩/s²`. -/
lemma dY_eq_Q {e ψ : E} (hs : s e ψ ≠ 0) (v : E) :
    dY e ψ v = (s e ψ)⁻¹ • Q ψ v - (⟪e, Q ψ v⟫_ℂ / s e ψ ^ 2) • ψ := by
  have h1 : ⟪e, Q ψ v⟫_ℂ = ⟪e, v⟫_ℂ - ⟪ψ, v⟫_ℂ * s e ψ := by
    simp only [Q, s, inner_sub_right, inner_smul_right]
  rw [h1, dY, Q, smul_sub, smul_smul, sub_sub, ← add_smul]
  congr 2
  field_simp
  ring

/-- `⟨e, ∂y⟩ = 0` (the proof of (2)). -/
lemma inner_e_dY {e ψ : E} (hs : s e ψ ≠ 0) (v : E) : ⟪e, dY e ψ v⟫_ℂ = 0 := by
  have hs' : ⟪e, ψ⟫_ℂ = s e ψ := rfl
  simp only [dY, inner_sub_right, inner_smul_right, hs']
  first
    | (field_simp; ring)
    | field_simp

/-- `∂_z y` is `dY` applied to `∂_z ψ` (linearity). -/
lemma dzY_eq (e ψ ψx ψy : E) : dzY e ψ ψx ψy = dY e ψ (dz ψx ψy) := by
  simp only [dzY, dY, dz, inner_smul_right, inner_sub_right]
  module

/-- `⟨y, ∂_v y⟩ = ⟨ψ,v⟩/(s̄ s) - ⟨e,v⟩/(s̄ s²)`. -/
lemma beta_eq {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) :
    beta e ψ v = ⟪ψ, v⟫_ℂ / (conj (s e ψ) * s e ψ)
      - ⟪e, v⟫_ℂ / (conj (s e ψ) * s e ψ ^ 2) := by
  have hc := conj_s_ne hs
  have hs' : ⟪e, ψ⟫_ℂ = s e ψ := rfl
  simp only [beta, y, Y, dY, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, inner_self_of_unit hψ, map_inv₀, hs']
  field_simp
  ring

lemma beta_eq' {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) :
    beta e ψ v = ⟪ψ, v⟫_ℂ / ((t e ψ : ℝ) : ℂ)
      - conj (s e ψ) * ⟪e, v⟫_ℂ / ((t e ψ : ℝ) : ℂ) ^ 2 := by
  have hc := conj_s_ne hs
  rw [beta_eq hψ hs, t_ofReal]
  field_simp

lemma q_eq (e ψ ψx ψy : E) : q e ψ ψx ψy = (beta e ψ ψx - I * beta e ψ ψy) / 2 := by
  simp only [q, dzY, beta, inner_smul_right, inner_sub_right]; ring

lemma p_eq (e ψ ψx ψy : E) : p e ψ ψx ψy = (beta e ψ ψx + I * beta e ψ ψy) / 2 := by
  simp only [p, dzbY, beta, inner_smul_right, inner_add_right]; ring

/-! ### Item (1) -/

lemma norm_dY_sq {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) :
    ‖dY e ψ v‖ ^ 2 = ‖Q ψ v‖ ^ 2 / t e ψ + ‖⟪e, Q ψ v⟫_ℂ‖ ^ 2 / t e ψ ^ 2 := by
  have hn : ‖s e ψ‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [dY_eq_Q hs, norm_sub_sq (𝕜 := ℂ)]
  simp only [inner_smul_left, inner_smul_right, inner_Q_right hψ, mul_zero, map_zero, sub_zero,
    norm_smul, hψ, mul_one, t_eq_norm_sq, norm_div, norm_pow, norm_inv]
  field_simp

/-- `|⟨e, Q w⟩|² ≤ (1 - t)|Q w|²` (Cauchy Schwarz, `|Q e|² = 1 - t`). -/
lemma norm_inner_e_Q_sq_le {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (v : E) :
    ‖⟪e, Q ψ v⟫_ℂ‖ ^ 2 ≤ (1 - t e ψ) * ‖Q ψ v‖ ^ 2 := by
  have h1 : ⟪e, Q ψ v⟫_ℂ = ⟪Q ψ e, Q ψ v⟫_ℂ := (inner_Q_Q hψ e v).symm
  have h2 : ‖Q ψ e‖ ^ 2 = 1 - t e ψ := by
    rw [norm_Q_sq hψ, he, t_eq_norm_sq, s, norm_inner_symm]; ring
  rw [h1, ← h2, ← mul_pow]
  gcongr
  exact norm_inner_le_norm _ _

/-- Lemma `lem:Q0` (1), main.tex 884: `|∂_z y|² = |∂_z Y|² ≤ e_z/t²`. (`∂_z y = ∂_z Y` holds
because both are `dzY`, see `hasDerivAt_Y` and `hasDerivAt_y`.) -/
theorem item1 {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E) :
    ‖dzY e ψ ψx ψy‖ ^ 2 ≤ ez ψ ψx ψy / t e ψ ^ 2 := by
  have ht := t_pos hs
  have hB := norm_inner_e_Q_sq_le hψ he (dz ψx ψy)
  rw [dzY_eq, norm_dY_sq hψ hs, ez]
  have key : ‖Q ψ (dz ψx ψy)‖ ^ 2 / t e ψ + ‖⟪e, Q ψ (dz ψx ψy)⟫_ℂ‖ ^ 2 / t e ψ ^ 2
      = (‖Q ψ (dz ψx ψy)‖ ^ 2 * t e ψ + ‖⟪e, Q ψ (dz ψx ψy)⟫_ℂ‖ ^ 2) / t e ψ ^ 2 := by
    field_simp
  rw [key]
  gcongr
  linarith

/-! ### Item (2) -/

/-- Lemma `lem:Q0` (2), main.tex 884: `q = -⟨e, Q∂_zψ⟩/(s̄ s²)`. -/
theorem item2_formula {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E) :
    q e ψ ψx ψy = -⟪e, Q ψ (dz ψx ψy)⟫_ℂ / (conj (s e ψ) * s e ψ ^ 2) := by
  have hc := conj_s_ne hs
  have h1 : ⟪e, Q ψ (dz ψx ψy)⟫_ℂ = ⟪e, dz ψx ψy⟫_ℂ - ⟪ψ, dz ψx ψy⟫_ℂ * s e ψ := by
    simp only [Q, s, inner_sub_right, inner_smul_right]
  have hq : q e ψ ψx ψy = beta e ψ (dz ψx ψy) := by rw [q, beta, dzY_eq]
  rw [hq, beta_eq hψ hs, h1]
  field_simp
  ring

lemma t_cube_norm_q_sq {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E) :
    t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 = ‖⟪e, Q ψ (dz ψx ψy)⟫_ℂ‖ ^ 2 := by
  have hn : ‖s e ψ‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [item2_formula hψ hs]
  simp only [norm_div, norm_neg, norm_mul, norm_pow, RCLike.norm_conj, t_eq_norm_sq]
  field_simp

/-- Lemma `lem:Q0` (2), main.tex 884: `t³|q|² ≤ (1 - t) e_z`. -/
theorem item2_bound {e ψ : E} (hψ : ‖ψ‖ = 1) (he : ‖e‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E) :
    t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 ≤ (1 - t e ψ) * ez ψ ψx ψy := by
  rw [t_cube_norm_q_sq hψ hs, ez]
  exact norm_inner_e_Q_sq_le hψ he _

/-- Lemma `lem:Q0` (2), main.tex 884: `(1 - t) e_z ≤ e_z`. -/
theorem item2_bound' {e ψ : E} (hs : s e ψ ≠ 0) (ψx ψy : E) :
    (1 - t e ψ) * ez ψ ψx ψy ≤ ez ψ ψx ψy := by
  have ht := t_pos hs
  have h : 0 ≤ ez ψ ψx ψy := by unfold ez; positivity
  nlinarith

/-! ### Item (3) -/

lemma re_beta {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) (hv : (⟪ψ, v⟫_ℂ).re = 0) :
    (beta e ψ v).re = -(conj (s e ψ) * ⟪e, v⟫_ℂ).re / t e ψ ^ 2 := by
  rw [beta_eq' hψ hs, sub_re, ← ofReal_pow, div_ofReal_re, div_ofReal_re, hv]
  ring

/-- `dt = -2t² Re β` (the proof of (5)); needs `Re⟨ψ, v⟩ = 0`. -/
theorem dt_eq {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) (hv : (⟪ψ, v⟫_ℂ).re = 0) :
    dt e ψ v = -2 * t e ψ ^ 2 * (beta e ψ v).re := by
  have ht := (t_pos hs).ne'
  rw [re_beta hψ hs v hv, dt]
  field_simp

lemma item3_alg (B1 B2 : ℂ) (T : ℝ) :
    (((-2 * T ^ 2 * B1.re : ℝ) : ℂ) - I * ((-2 * T ^ 2 * B2.re : ℝ) : ℂ)) / 2
      = -((T : ℂ) ^ 2) * (conj ((B1 + I * B2) / 2) + (B1 - I * B2) / 2) := by
  have h2 : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hc : conj ((B1 + I * B2) / 2) = (conj B1 - I * conj B2) / 2 := by
    rw [map_div₀, map_add, map_mul, Complex.conj_I, h2]; ring
  rw [hc]
  push_cast
  rw [Complex.re_eq_add_conj, Complex.re_eq_add_conj]
  ring

/-- Lemma `lem:Q0` (3), main.tex 884: `∂_z t = -t²(p̄ + q)`. -/
theorem item3 {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E)
    (hx : (⟪ψ, ψx⟫_ℂ).re = 0) (hy : (⟪ψ, ψy⟫_ℂ).re = 0) :
    dzt e ψ ψx ψy = -((t e ψ : ℂ) ^ 2) * (conj (p e ψ ψx ψy) + q e ψ ψx ψy) := by
  rw [dzt, dt_eq hψ hs ψx hx, dt_eq hψ hs ψy hy, p_eq, q_eq]
  exact item3_alg _ _ _

/-! ### Item (4) -/

lemma scal_alpha (S : ℂ) (r : ℝ) (hS : S ≠ 0) (hr : r ≠ 0)
    (hrel : (r : ℂ) ^ 2 = conj S * S) :
    ((r⁻¹ : ℝ) : ℂ) * conj S = (r : ℂ) * S⁻¹ := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hcS : conj S = (r : ℂ) ^ 2 / S := by rw [hrel, mul_div_cancel_right₀ _ hS]
  push_cast
  rw [hcS]
  field_simp

lemma scal_gamma (S b : ℂ) (r D : ℝ) (hS : S ≠ 0) (hr : r ≠ 0)
    (hrel : (r : ℂ) ^ 2 = conj S * S) (hD : (D : ℂ) = conj S * b + S * conj b) :
    ((r⁻¹ : ℝ) : ℂ) * conj b + ((-D / (2 * r ^ 3) : ℝ) : ℂ) * conj S
      = -((r : ℂ) * (b / S ^ 2)) + ((D / (2 * r) : ℝ) : ℂ) * S⁻¹ := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hcS : conj S = (r : ℂ) ^ 2 / S := by rw [hrel, mul_div_cancel_right₀ _ hS]
  push_cast
  rw [hD, hcS]
  field_simp
  ring

/-- `ψ_e = t^{1/2} Y`. -/
lemma psiE_eq {e ψ : E} (hs : s e ψ ≠ 0) :
    psiE e ψ = ((Real.sqrt (t e ψ) : ℝ) : ℂ) • Y e ψ := by
  have hr : Real.sqrt (t e ψ) ≠ 0 := (Real.sqrt_pos.2 (t_pos hs)).ne'
  rw [psiE, Pe, Y, smul_smul, smul_smul, inner_psi_e, scal_alpha _ _ hs hr (rel_sqrt hs)]

/-- `∂ψ_e = t^{1/2} ∂Y + (dt/(2 t^{1/2})) Y`. -/
lemma dpsiE_eq {e ψ : E} (hs : s e ψ ≠ 0) (v : E) :
    dpsiE e ψ v = ((Real.sqrt (t e ψ) : ℝ) : ℂ) • dY e ψ v
      + ((dt e ψ v / (2 * Real.sqrt (t e ψ)) : ℝ) : ℂ) • Y e ψ := by
  have hr : Real.sqrt (t e ψ) ≠ 0 := (Real.sqrt_pos.2 (t_pos hs)).ne'
  have hD : ((dt e ψ v : ℝ) : ℂ) = conj (s e ψ) * ⟪e, v⟫_ℂ + s e ψ * conj ⟪e, v⟫_ℂ := by
    rw [dt]; push_cast
    rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]; ring
  have hα := scal_alpha (s e ψ) _ hs hr (rel_sqrt hs)
  have hγ := scal_gamma (s e ψ) ⟪e, v⟫_ℂ _ _ hs hr (rel_sqrt hs) hD
  rw [dpsiE, dPe, Pe, inner_psi_e e ψ, ← inner_conj_symm v e, dY, Y]
  set r := Real.sqrt (t e ψ)
  set S := s e ψ
  set b := ⟪e, v⟫_ℂ
  set D := dt e ψ v
  calc ((r⁻¹ : ℝ) : ℂ) • (conj b • ψ + conj S • v) + ((-D / (2 * r ^ 3) : ℝ) : ℂ) • conj S • ψ
      = (((r⁻¹ : ℝ) : ℂ) * conj S) • v
        + (((r⁻¹ : ℝ) : ℂ) * conj b + ((-D / (2 * r ^ 3) : ℝ) : ℂ) * conj S) • ψ := by module
    _ = ((r : ℂ) * S⁻¹) • v + (-((r : ℂ) * (b / S ^ 2)) + ((D / (2 * r) : ℝ) : ℂ) * S⁻¹) • ψ := by
        rw [hα, hγ]
    _ = (r : ℂ) • (S⁻¹ • v - (b / S ^ 2) • ψ) + ((D / (2 * r) : ℝ) : ℂ) • S⁻¹ • ψ := by module

lemma inner_Y_dY {e ψ : E} (hs : s e ψ ≠ 0) (v : E) : ⟪Y e ψ, dY e ψ v⟫_ℂ = beta e ψ v := by
  rw [beta, show Y e ψ = y e ψ + e by rw [y, sub_add_cancel], inner_add_left, inner_e_dY hs,
    add_zero]

lemma inner_Y_Y {e ψ : E} (hψ : ‖ψ‖ = 1) : ⟪Y e ψ, Y e ψ⟫_ℂ = ((t e ψ : ℝ) : ℂ)⁻¹ := by
  rw [Y, inner_smul_left, inner_smul_right, inner_self_of_unit hψ, t_ofReal, map_inv₀, mul_one,
    mul_inv]

/-- Lemma `lem:Q0` (4), main.tex 884: `a_e = -t Im⟨y, dy⟩`, componentwise; in particular
`a_e(∂_v)` is real. Needs `Re⟨ψ, v⟩ = 0`. -/
theorem item4 {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) (hv : (⟪ψ, v⟫_ℂ).re = 0) :
    ae e ψ v = ((-(t e ψ) * (beta e ψ v).im : ℝ) : ℂ) := by
  have ht := t_pos hs
  have hr := (Real.sqrt_pos.2 ht).ne'
  have hr' : ((Real.sqrt (t e ψ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have ht' : ((t e ψ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hrt : ((Real.sqrt (t e ψ) : ℝ) : ℂ) ^ 2 = ((t e ψ : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have hD := dt_eq hψ hs v hv
  rw [ae, psiE_eq hs, dpsiE_eq hs v, inner_smul_left, inner_add_right, inner_smul_right,
    inner_smul_right, inner_Y_dY hs, inner_Y_Y hψ, Complex.conj_ofReal]
  have key : ((Real.sqrt (t e ψ) : ℝ) : ℂ) * (((Real.sqrt (t e ψ) : ℝ) : ℂ) * beta e ψ v
      + ((dt e ψ v / (2 * Real.sqrt (t e ψ)) : ℝ) : ℂ) * ((t e ψ : ℝ) : ℂ)⁻¹)
      = ((t e ψ : ℝ) : ℂ) * beta e ψ v + ((dt e ψ v / (2 * t e ψ) : ℝ) : ℂ) := by
    push_cast
    rw [← hrt]
    field_simp
  have hq : dt e ψ v / (2 * t e ψ) = -(t e ψ * (beta e ψ v).re) := by
    rw [hD]
    first
      | (field_simp; ring)
      | field_simp
  rw [key, hq]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-! ### Item (5) -/

lemma item5_alg (B1 B2 : ℂ) (T : ℝ) :
    wedge (-2 * T ^ 2 * B1.re) (-2 * T ^ 2 * B2.re) (-T * B1.im) (-T * B2.im)
      = -2 * T ^ 3 * (‖(B1 + I * B2) / 2‖ ^ 2 - ‖(B1 - I * B2) / 2‖ ^ 2) := by
  rw [wedge, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Lemma `lem:Q0` (5), main.tex 884: `dt ∧ a_e = -2t³(|p|² - |q|²) dx∧dy`. -/
theorem item5 {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E)
    (hx : (⟪ψ, ψx⟫_ℂ).re = 0) (hy : (⟪ψ, ψy⟫_ℂ).re = 0) :
    wedge (dt e ψ ψx) (dt e ψ ψy) (ae e ψ ψx).re (ae e ψ ψy).re
      = -2 * t e ψ ^ 3 * (‖p e ψ ψx ψy‖ ^ 2 - ‖q e ψ ψx ψy‖ ^ 2) := by
  rw [dt_eq hψ hs ψx hx, dt_eq hψ hs ψy hy, item4 hψ hs ψx hx, item4 hψ hs ψy hy, ofReal_re,
    ofReal_re, p_eq, q_eq]
  exact item5_alg _ _ _

/-! ### Lemma `lem:QA`, pointwise part -/

/-- main.tex 899: Leibniz rule `d(θ(t) a) = θ'(t) dt ∧ a + θ(t) da` for honest partial
derivatives of a function `T` and a one form `a = a₁dx + a₂dy` of two variables. -/
theorem d_theta_mul (θ : ℝ → ℝ) (θ' : ℝ) (T a1 a2 : ℝ → ℝ → ℝ) (x0 y0 Tx Ty a2x a1y : ℝ)
    (hθ : HasDerivAt θ θ' (T x0 y0))
    (hTx : HasDerivAt (fun x => T x y0) Tx x0) (hTy : HasDerivAt (fun w => T x0 w) Ty y0)
    (ha2 : HasDerivAt (fun x => a2 x y0) a2x x0) (ha1 : HasDerivAt (fun w => a1 x0 w) a1y y0) :
    deriv (fun x => θ (T x y0) * a2 x y0) x0 - deriv (fun w => θ (T x0 w) * a1 x0 w) y0
      = θ' * wedge Tx Ty (a1 x0 y0) (a2 x0 y0) + θ (T x0 y0) * (a2x - a1y) := by
  have h1 : HasDerivAt (fun x => θ (T x y0) * a2 x y0)
      (θ' * Tx * a2 x0 y0 + θ (T x0 y0) * a2x) x0 := (hθ.comp x0 hTx).mul ha2
  have h2 : HasDerivAt (fun w => θ (T x0 w) * a1 x0 w)
      (θ' * Ty * a1 x0 y0 + θ (T x0 y0) * a1y) y0 := (hθ.comp y0 hTy).mul ha1
  rw [h1.deriv, h2.deriv, wedge]
  ring

/-- Proof of `lem:QA`, main.tex 899, pointwise: with `d a_e = F dx∧dy` (inherited, line 881) and
item (5), the density of `F dx∧dy - d(θ(t) a_e)` is `χF + 2θ't³|p|² - 2θ't³|q|²`, `χ = 1 - θ`,
which is the integrand identity of main.tex 895. -/
theorem QA_density {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (ψx ψy : E)
    (hx : (⟪ψ, ψx⟫_ℂ).re = 0) (hy : (⟪ψ, ψy⟫_ℂ).re = 0) (θ θ' F : ℝ) :
    F - (θ' * wedge (dt e ψ ψx) (dt e ψ ψy) (ae e ψ ψx).re (ae e ψ ψy).re + θ * F)
      = (1 - θ) * F + 2 * θ' * t e ψ ^ 3 * ‖p e ψ ψx ψy‖ ^ 2
        - 2 * θ' * t e ψ ^ 3 * ‖q e ψ ψx ψy‖ ^ 2 := by
  rw [item5 hψ hs ψx ψy hx hy]
  ring

end Pointwise

/-! ## Honest derivatives along a curve -/

section Honest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {c : ℝ → E} {v : E} {τ : ℝ}

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r => (f r).re) f'.re x := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r => (f r).im) f'.im x := by
  simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun r => normSq (f r)) (2 * ((f x).re * f'.re + (f x).im * f'.im)) x := by
  have h := ((hasDerivAt_re hf).fun_mul (hasDerivAt_re hf)).fun_add
    ((hasDerivAt_im hf).fun_mul (hasDerivAt_im hf))
  convert h using 1
  · funext r; exact normSq_apply _
  · ring

/-- `|ψ| = 1` along a curve forces `Re⟨ψ, ψ'⟩ = 0`. -/
theorem re_inner_deriv_of_unit (hc : HasDerivAt c v τ) (hu : ∀ r, ‖c r‖ = 1) :
    (⟪c τ, v⟫_ℂ).re = 0 := by
  have h := hc.inner ℂ hc
  have h0 : HasDerivAt (fun r => ⟪c r, c r⟫_ℂ) 0 τ := by
    have : (fun r => ⟪c r, c r⟫_ℂ) = fun _ => (1 : ℂ) :=
      funext fun r => inner_self_of_unit (hu r)
    rw [this]; exact hasDerivAt_const τ 1
  have h2 := congrArg Complex.re (h.unique h0)
  rw [add_re, ← inner_conj_symm v (c τ), conj_re, zero_re] at h2
  linarith

theorem hasDerivAt_s (e : E) (hc : HasDerivAt c v τ) :
    HasDerivAt (fun r => s e (c r)) ⟪e, v⟫_ℂ τ := by
  have h := (hasDerivAt_const τ e).inner ℂ hc
  simpa [s] using h

/-- The quotient rule model `dY` is the derivative of `Y = ψ/⟨e,ψ⟩`. -/
theorem hasDerivAt_Y (e : E) (hc : HasDerivAt c v τ) (hs : s e (c τ) ≠ 0) :
    HasDerivAt (fun r => Y e (c r)) (dY e (c τ) v) τ := by
  have h1 : HasDerivAt (fun r => (s e (c r))⁻¹) (-(s e (c τ) ^ 2)⁻¹ * ⟪e, v⟫_ℂ) τ :=
    (hasDerivAt_inv hs).comp τ (hasDerivAt_s e hc)
  refine (h1.fun_smul hc).congr_deriv ?_
  rw [dY]
  module

/-- `y = Y - e` has the same derivative `dY`. -/
theorem hasDerivAt_y (e : E) (hc : HasDerivAt c v τ) (hs : s e (c τ) ≠ 0) :
    HasDerivAt (fun r => y e (c r)) (dY e (c τ) v) τ :=
  (hasDerivAt_Y e hc hs).sub_const e

/-- `dt` is the derivative of `t = |⟨e,ψ⟩|²`. -/
theorem hasDerivAt_t (e : E) (hc : HasDerivAt c v τ) :
    HasDerivAt (fun r => t e (c r)) (dt e (c τ) v) τ := by
  have h := hasDerivAt_normSq (hasDerivAt_s e hc)
  refine h.congr_deriv ?_
  simp only [dt, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `dpsiE` is the derivative of `ψ_e = P e / t^{1/2}`. -/
theorem hasDerivAt_psiE (e : E) (hc : HasDerivAt c v τ) (hs : s e (c τ) ≠ 0) :
    HasDerivAt (fun r => psiE e (c r)) (dpsiE e (c τ) v) τ := by
  have ht := t_pos hs
  have hr := (Real.sqrt_pos.2 ht).ne'
  have hT := hasDerivAt_t e hc
  have hC := ((hT.sqrt ht.ne').fun_inv hr).ofReal_comp
  have hP : HasDerivAt (fun r => Pe (c r) e) (dPe (c τ) e v) τ := by
    refine ((hc.inner ℂ (hasDerivAt_const τ e)).fun_smul hc).congr_deriv ?_
    rw [dPe, inner_zero_right, zero_add, add_comm]
  refine (hC.fun_smul hP).congr_deriv ?_
  rw [dpsiE]
  congr 3
  first
    | (field_simp; ring)
    | field_simp

/-- Two variable family: the Wirtinger derivative of the honest partials of `y` is `dzY`,
of `y` with `∂_z̄` is `dzbY`, the Wirtinger derivative of the honest partials of `t` is `dzt`,
and `i⟨ψ_e, ∂ψ_e⟩` of the honest partials of `ψ_e` is `a_e`. -/
theorem wirtinger_honest (e : E) (Ψ : ℝ → ℝ → E) (x0 y0 : ℝ) (ψx ψy : E)
    (hx : HasDerivAt (fun x => Ψ x y0) ψx x0) (hy : HasDerivAt (fun w => Ψ x0 w) ψy y0)
    (hs : s e (Ψ x0 y0) ≠ 0) :
    (1 / 2 : ℂ) • (deriv (fun x => y e (Ψ x y0)) x0 - I • deriv (fun w => y e (Ψ x0 w)) y0)
        = dzY e (Ψ x0 y0) ψx ψy
      ∧ (1 / 2 : ℂ) • (deriv (fun x => y e (Ψ x y0)) x0 + I • deriv (fun w => y e (Ψ x0 w)) y0)
        = dzbY e (Ψ x0 y0) ψx ψy
      ∧ (((deriv (fun x => t e (Ψ x y0)) x0 : ℝ) : ℂ)
          - I * ((deriv (fun w => t e (Ψ x0 w)) y0 : ℝ) : ℂ)) / 2 = dzt e (Ψ x0 y0) ψx ψy
      ∧ I * ⟪psiE e (Ψ x0 y0), deriv (fun x => psiE e (Ψ x y0)) x0⟫_ℂ = ae e (Ψ x0 y0) ψx
      ∧ I * ⟪psiE e (Ψ x0 y0), deriv (fun w => psiE e (Ψ x0 w)) y0⟫_ℂ = ae e (Ψ x0 y0) ψy := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_y e hx hs).deriv, (hasDerivAt_y e hy hs).deriv, dzY]
  · rw [(hasDerivAt_y e hx hs).deriv, (hasDerivAt_y e hy hs).deriv, dzbY]
  · rw [(hasDerivAt_t e hx).deriv, (hasDerivAt_t e hy).deriv, dzt]
  · rw [(hasDerivAt_psiE e hx hs).deriv, ae]
  · rw [(hasDerivAt_psiE e hy hs).deriv, ae]

end Honest

/-! ## Explicit instance -/

section Instance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `e = (3/5) e₀ + (4/5) e₁`. -/
noncomputable def eI (e0 e1 : E) : E := ((3 / 5 : ℝ) : ℂ) • e0 + ((4 / 5 : ℝ) : ℂ) • e1

variable {e0 e1 : E}

lemma inner10 (h01 : ⟪e0, e1⟫_ℂ = 0) : ⟪e1, e0⟫_ℂ = 0 := by
  rw [← inner_conj_symm, h01, map_zero]

lemma s_I (h0 : ‖e0‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) : s (eI e0 e1) e0 = ((3 / 5 : ℝ) : ℂ) := by
  simp only [s, eI, inner_add_left, inner_smul_left, Complex.conj_ofReal,
    inner_self_of_unit h0, inner10 h01]
  ring

lemma inner_eI_e1 (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    ⟪eI e0 e1, e1⟫_ℂ = ((4 / 5 : ℝ) : ℂ) := by
  simp only [eI, inner_add_left, inner_smul_left, Complex.conj_ofReal, inner_self_of_unit h1, h01]
  ring

lemma norm_eI (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) : ‖eI e0 e1‖ = 1 := by
  have h : ⟪eI e0 e1, eI e0 e1⟫_ℂ = 1 := by
    simp only [eI, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_self_of_unit h0, inner_self_of_unit h1, h01, inner10 h01]
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖eI e0 e1‖ ^ 2 = 1 := by
    have h' := congrArg Complex.re h
    simpa [sq] using h'
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]

lemma t_I (h0 : ‖e0‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) : t (eI e0 e1) e0 = 9 / 25 := by
  rw [t, s_I h0 h01, normSq_ofReal]; norm_num

lemma beta_I (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (k : ℂ) :
    beta (eI e0 e1) e0 (k • e1) = k * (-100 / 27) := by
  have hs : s (eI e0 e1) e0 ≠ 0 := by rw [s_I h0 h01]; norm_num
  rw [beta_eq h0 hs, inner_smul_right, inner_smul_right, h01, inner_eI_e1 h1 h01, s_I h0 h01,
    Complex.conj_ofReal]
  push_cast
  ring

lemma q_I (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    q (eI e0 e1) e0 e1 ((2 + I) • e1) = -100 / 27 + 100 / 27 * I := by
  have hb1 := beta_I h0 h1 h01 1
  rw [one_smul] at hb1
  rw [q_eq, hb1, beta_I h0 h1 h01]
  apply Complex.ext <;> simp <;> norm_num

lemma p_I (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    p (eI e0 e1) e0 e1 ((2 + I) • e1) = -100 / 27 * I := by
  have hb1 := beta_I h0 h1 h01 1
  rw [one_smul] at hb1
  rw [p_eq, hb1, beta_I h0 h1 h01]
  apply Complex.ext <;> simp <;> norm_num

lemma ez_I (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    ez e0 e1 ((2 + I) • e1) = 2 := by
  have hw : dz e1 ((2 + I) • e1) = ((1 / 2 : ℂ) * (1 - I * (2 + I))) • e1 := by
    simp only [dz]; module
  have hQ : Q e0 e1 = e1 := by rw [Q, h01, zero_smul, sub_zero]
  have hc : ‖(1 / 2 : ℂ) * (1 - I * (2 + I))‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; norm_num
  rw [ez, hw]
  simp only [Q] at hQ ⊢
  rw [inner_smul_right, h01, mul_zero, zero_smul, sub_zero, norm_smul, h1, mul_one, hc]

/-- Non-vacuity on an orthonormal pair: `ψ = e₀`, `e = (3/5)e₀ + (4/5)e₁`, `∂ₓψ = e₁`,
`∂ᵧψ = (2+i)e₁` satisfy every hypothesis of items (1) to (5) and `QA_density`, with
`t = 9/25`, `e_z = 2`, `q = -100/27 + (100/27)i ≠ 0`, `p = -(100/27)i ≠ 0`, `|p| ≠ |q|`.
Here the bound (2) is attained, `t³|q|² = (1-t)e_z = 32/25`, and the coefficient of
`dt ∧ a_e` is `32/25 ≠ 0`. -/
theorem instance_values (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    ‖e0‖ = 1 ∧ ‖eI e0 e1‖ = 1 ∧ s (eI e0 e1) e0 ≠ 0
      ∧ (⟪e0, e1⟫_ℂ).re = 0 ∧ (⟪e0, (2 + I) • e1⟫_ℂ).re = 0
      ∧ t (eI e0 e1) e0 = 9 / 25 ∧ ez e0 e1 ((2 + I) • e1) = 2
      ∧ q (eI e0 e1) e0 e1 ((2 + I) • e1) = -100 / 27 + 100 / 27 * I
      ∧ p (eI e0 e1) e0 e1 ((2 + I) • e1) = -100 / 27 * I
      ∧ q (eI e0 e1) e0 e1 ((2 + I) • e1) ≠ 0 ∧ p (eI e0 e1) e0 e1 ((2 + I) • e1) ≠ 0
      ∧ ‖p (eI e0 e1) e0 e1 ((2 + I) • e1)‖ ^ 2 = 10000 / 729
      ∧ ‖q (eI e0 e1) e0 e1 ((2 + I) • e1)‖ ^ 2 = 20000 / 729
      ∧ t (eI e0 e1) e0 ^ 3 * ‖q (eI e0 e1) e0 e1 ((2 + I) • e1)‖ ^ 2
          = (1 - t (eI e0 e1) e0) * ez e0 e1 ((2 + I) • e1)
      ∧ wedge (dt (eI e0 e1) e0 e1) (dt (eI e0 e1) e0 ((2 + I) • e1))
          (ae (eI e0 e1) e0 e1).re (ae (eI e0 e1) e0 ((2 + I) • e1)).re = 32 / 25 := by
  have hs : s (eI e0 e1) e0 ≠ 0 := by rw [s_I h0 h01]; norm_num
  have hx : (⟪e0, e1⟫_ℂ).re = 0 := by rw [h01, zero_re]
  have hy : (⟪e0, (2 + I) • e1⟫_ℂ).re = 0 := by rw [inner_smul_right, h01, mul_zero, zero_re]
  have hq := q_I h0 h1 h01
  have hp := p_I h0 h1 h01
  have hqn : ‖q (eI e0 e1) e0 e1 ((2 + I) • e1)‖ ^ 2 = 20000 / 729 := by
    rw [hq, Complex.sq_norm, normSq_apply]; simp; norm_num
  have hpn : ‖p (eI e0 e1) e0 e1 ((2 + I) • e1)‖ ^ 2 = 10000 / 729 := by
    rw [hp, Complex.sq_norm, normSq_apply]; simp; norm_num
  refine ⟨h0, norm_eI h0 h1 h01, hs, hx, hy, t_I h0 h01, ez_I h0 h1 h01, hq, hp, ?_, ?_, hpn, hqn,
    ?_, ?_⟩
  · rw [hq]; intro h; have := congrArg Complex.re h; norm_num at this
  · rw [hp]; intro h; have := congrArg Complex.im h; simp at this
  · rw [hqn, t_I h0 h01, ez_I h0 h1 h01]; norm_num
  · rw [item5 h0 hs e1 ((2 + I) • e1) hx hy, hpn, hqn, t_I h0 h01]; norm_num

/-- A curve satisfying the hypotheses of the `Honest` theorems: `c(r) = e^{ir} e₀`, `e = e₀`. -/
theorem curve_instance (h0 : ‖e0‖ = 1) (τ0 : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (r * I) • e0) ((Complex.exp (τ0 * I) * I) • e0) τ0
      ∧ (∀ r : ℝ, ‖Complex.exp (r * I) • e0‖ = 1)
      ∧ s e0 (Complex.exp (τ0 * I) • e0) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id τ0).ofReal_comp).mul_const I).cexp.smul_const e0
    simpa using h
  · intro r; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, h0, one_mul]
  · rw [s, inner_smul_right, inner_self_of_unit h0, mul_one]; exact Complex.exp_ne_zero _

/-- Instance for `d_theta_mul`: `θ = id`, `T = x`, `a₁ = y`, `a₂ = x y`. -/
theorem leibniz_instance (x0 y0 : ℝ) :
    HasDerivAt (fun r : ℝ => r) 1 ((fun x _ : ℝ => x) x0 y0)
      ∧ HasDerivAt (fun x => (fun x _ : ℝ => x) x y0) 1 x0
      ∧ HasDerivAt (fun w => (fun x _ : ℝ => x) x0 w) 0 y0
      ∧ HasDerivAt (fun x => (fun x w : ℝ => x * w) x y0) y0 x0
      ∧ HasDerivAt (fun w => (fun _ w : ℝ => w) x0 w) 1 y0 := by
  refine ⟨hasDerivAt_id _, hasDerivAt_id _, hasDerivAt_const _ _, ?_, hasDerivAt_id _⟩
  simpa using (hasDerivAt_id x0).mul_const y0

/-! ### An explicit smooth unit family realising the instance -/

/-- `w(x,y) = x + (2+i) y`. -/
noncomputable def wf (x w : ℝ) : ℂ := (x : ℂ) + (2 + I) * (w : ℂ)

/-- `Ψ(x,y) = (e₀ + w(x,y) e₁)/√(1 + |w|²)`, a smooth family of unit vectors. -/
noncomputable def Ψf (e0 e1 : E) (x w : ℝ) : E :=
  (((Real.sqrt (1 + normSq (wf x w)))⁻¹ : ℝ) : ℂ) • (e0 + wf x w • e1)

lemma Ψf_zero : Ψf e0 e1 0 0 = e0 := by
  simp [Ψf, wf]

lemma norm_Ψf (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) (x w : ℝ) :
    ‖Ψf e0 e1 x w‖ = 1 := by
  have hpos : 0 < 1 + normSq (wf x w) := by linarith [normSq_nonneg (wf x w)]
  have hr := Real.sqrt_pos.2 hpos
  have hv : ‖e0 + wf x w • e1‖ ^ 2 = 1 + normSq (wf x w) := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, h01, mul_zero, norm_smul, h0, h1, mul_one,
      Complex.sq_norm]
    simp
  have hv' : ‖e0 + wf x w • e1‖ = Real.sqrt (1 + normSq (wf x w)) := by
    rw [← hv, Real.sqrt_sq (norm_nonneg _)]
  rw [Ψf, norm_smul, hv', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
    inv_mul_cancel₀ hr.ne']

lemma hasDerivAt_Ψf_scalar {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    HasDerivAt (fun r => (((Real.sqrt (1 + normSq (f r)))⁻¹ : ℝ) : ℂ) • (e0 + f r • e1))
      (f' • e1) 0 := by
  have hpos : 0 < 1 + normSq (f 0) := by linarith [normSq_nonneg (f 0)]
  have hC := ((((hasDerivAt_normSq hf).const_add 1).sqrt hpos.ne').fun_inv
    (Real.sqrt_pos.2 hpos).ne').ofReal_comp
  have hV : HasDerivAt (fun r => e0 + f r • e1) (f' • e1) 0 := (hf.smul_const e1).const_add e0
  refine (hC.fun_smul hV).congr_deriv ?_
  simp [hf0]

/-- The honest partial derivatives of `Ψ` at the origin are `e₁` and `(2+i)e₁`. -/
theorem family_partials :
    HasDerivAt (fun x => Ψf e0 e1 x 0) e1 0 ∧ HasDerivAt (fun w => Ψf e0 e1 0 w) ((2 + I) • e1) 0 := by
  constructor
  · have hf : HasDerivAt (fun x : ℝ => wf x 0) 1 0 := by
      simpa [wf] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact (hasDerivAt_Ψf_scalar (e0 := e0) (e1 := e1) hf (by simp [wf])).congr_deriv (one_smul _ _)
  · have hf : HasDerivAt (fun w : ℝ => wf 0 w) (2 + I) 0 := by
      simpa [wf] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (2 + I)
    exact hasDerivAt_Ψf_scalar (e0 := e0) (e1 := e1) hf (by simp [wf])

/-- Honest check on the smooth unit family `Ψ`: the coefficient of `dt ∧ a_e` computed from the
honest partial derivatives of `t_e(Ψ)` and of `ψ_e(Ψ)` (with `a_e(∂_v) = i⟨ψ_e, ∂_vψ_e⟩`) at the
origin is `32/25`, the value `-2t³(|p|² - |q|²)` of item (5) on `instance_values`. -/
theorem family_check (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h01 : ⟪e0, e1⟫_ℂ = 0) :
    (∀ x w, ‖Ψf e0 e1 x w‖ = 1)
      ∧ wedge (deriv (fun x => t (eI e0 e1) (Ψf e0 e1 x 0)) 0)
        (deriv (fun w => t (eI e0 e1) (Ψf e0 e1 0 w)) 0)
        (I * ⟪psiE (eI e0 e1) (Ψf e0 e1 0 0),
          deriv (fun x => psiE (eI e0 e1) (Ψf e0 e1 x 0)) 0⟫_ℂ).re
        (I * ⟪psiE (eI e0 e1) (Ψf e0 e1 0 0),
          deriv (fun w => psiE (eI e0 e1) (Ψf e0 e1 0 w)) 0⟫_ℂ).re = 32 / 25 := by
  obtain ⟨hx, hy⟩ := family_partials (e0 := e0) (e1 := e1)
  have hs : s (eI e0 e1) (Ψf e0 e1 0 0) ≠ 0 := by rw [Ψf_zero, s_I h0 h01]; norm_num
  refine ⟨norm_Ψf h0 h1 h01, ?_⟩
  obtain ⟨-, -, -, hax, hay⟩ := wirtinger_honest (eI e0 e1) (Ψf e0 e1) 0 0 _ _ hx hy hs
  rw [hax, hay, (hasDerivAt_t _ hx).deriv, (hasDerivAt_t _ hy).deriv, Ψf_zero]
  exact (instance_values h0 h1 h01).2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Instance

/-! ## The instance in `ℂ²` -/

section C2

lemma single_norm (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 i

lemma single_inner01 :
    ⟪(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (show (0 : Fin 2) ≠ 1 by decide)

/-- Non-vacuity in `ℂ²`: concrete `ψ, e, ∂ₓψ, ∂ᵧψ` meeting all hypotheses of items (1) to (5),
with `q ≠ 0`, `p ≠ 0`, `|p| ≠ |q|`. -/
theorem nonvacuous_C2 :
    ∃ ψ e ψx ψy : EuclideanSpace ℂ (Fin 2),
      ‖ψ‖ = 1 ∧ ‖e‖ = 1 ∧ s e ψ ≠ 0 ∧ (⟪ψ, ψx⟫_ℂ).re = 0 ∧ (⟪ψ, ψy⟫_ℂ).re = 0
        ∧ q e ψ ψx ψy ≠ 0 ∧ p e ψ ψx ψy ≠ 0 ∧ ‖p e ψ ψx ψy‖ ≠ ‖q e ψ ψx ψy‖ := by
  obtain ⟨h0, he, hs, hx, hy, -, -, -, -, hq, hp, hpn, hqn, -, -⟩ :=
    instance_values (single_norm 0) (single_norm 1) single_inner01
  refine ⟨_, _, _, _, h0, he, hs, hx, hy, hq, hp, ?_⟩
  intro h
  have := congrArg (· ^ 2) h
  simp only [hpn, hqn] at this
  norm_num at this


/-- `e₀ = (1, 0)` in `ℂ²`. -/
noncomputable abbrev u0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
/-- `e₁ = (0, 1)` in `ℂ²`. -/
noncomputable abbrev u1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- The instance evaluated in `ℂ²`: `ψ = (1,0)`, `e = (3/5, 4/5)`, `∂ₓψ = (0,1)`,
`∂ᵧψ = (0, 2+i)`; all hypotheses hold and `t = 9/25`, `e_z = 2`, `q = -100/27 + (100/27)i`,
`p = -(100/27)i`, `t³|q|² = (1-t)e_z`, `dt ∧ a_e = (32/25) dx∧dy`. -/
theorem instance_values_C2 :
    ‖u0‖ = 1 ∧ ‖eI u0 u1‖ = 1 ∧ s (eI u0 u1) u0 ≠ 0
      ∧ (⟪u0, u1⟫_ℂ).re = 0 ∧ (⟪u0, (2 + I) • u1⟫_ℂ).re = 0
      ∧ t (eI u0 u1) u0 = 9 / 25 ∧ ez u0 u1 ((2 + I) • u1) = 2
      ∧ q (eI u0 u1) u0 u1 ((2 + I) • u1) = -100 / 27 + 100 / 27 * I
      ∧ p (eI u0 u1) u0 u1 ((2 + I) • u1) = -100 / 27 * I
      ∧ q (eI u0 u1) u0 u1 ((2 + I) • u1) ≠ 0 ∧ p (eI u0 u1) u0 u1 ((2 + I) • u1) ≠ 0
      ∧ ‖p (eI u0 u1) u0 u1 ((2 + I) • u1)‖ ^ 2 = 10000 / 729
      ∧ ‖q (eI u0 u1) u0 u1 ((2 + I) • u1)‖ ^ 2 = 20000 / 729
      ∧ t (eI u0 u1) u0 ^ 3 * ‖q (eI u0 u1) u0 u1 ((2 + I) • u1)‖ ^ 2
          = (1 - t (eI u0 u1) u0) * ez u0 u1 ((2 + I) • u1)
      ∧ wedge (dt (eI u0 u1) u0 u1) (dt (eI u0 u1) u0 ((2 + I) • u1))
          (ae (eI u0 u1) u0 u1).re (ae (eI u0 u1) u0 ((2 + I) • u1)).re = 32 / 25 :=
  instance_values (single_norm 0) (single_norm 1) single_inner01

end C2

end Qgeo.ChartFormulas

#print axioms Qgeo.ChartFormulas.inner_e_y
#print axioms Qgeo.ChartFormulas.one_add_norm_y_sq
#print axioms Qgeo.ChartFormulas.item1
#print axioms Qgeo.ChartFormulas.item2_formula
#print axioms Qgeo.ChartFormulas.item2_bound
#print axioms Qgeo.ChartFormulas.item2_bound'
#print axioms Qgeo.ChartFormulas.item3
#print axioms Qgeo.ChartFormulas.item4
#print axioms Qgeo.ChartFormulas.item5
#print axioms Qgeo.ChartFormulas.dt_eq
#print axioms Qgeo.ChartFormulas.d_theta_mul
#print axioms Qgeo.ChartFormulas.QA_density
#print axioms Qgeo.ChartFormulas.re_inner_deriv_of_unit
#print axioms Qgeo.ChartFormulas.hasDerivAt_Y
#print axioms Qgeo.ChartFormulas.hasDerivAt_y
#print axioms Qgeo.ChartFormulas.hasDerivAt_t
#print axioms Qgeo.ChartFormulas.hasDerivAt_psiE
#print axioms Qgeo.ChartFormulas.wirtinger_honest
#print axioms Qgeo.ChartFormulas.instance_values
#print axioms Qgeo.ChartFormulas.curve_instance
#print axioms Qgeo.ChartFormulas.leibniz_instance
#print axioms Qgeo.ChartFormulas.nonvacuous_C2
#print axioms Qgeo.ChartFormulas.family_check
#print axioms Qgeo.ChartFormulas.instance_values_C2
