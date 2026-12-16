import Qgeo.SymMain

/-!
# The equality case of the reduced range one bound (Corollary `appK:K2`)

Paper: `qgeo/paper/app_kappa1.tex`, Corollary `appK:K2` (lines 368 to 373), the gauge remark after
it (line 375), Lemma `appK:B1` (lines 31 to 36). Definitions: `Qgeo/SymDefs.lean` only.

* `Qgeo.Sym.equality_iff`: for `A > 0` and `q̃ ∈ 𝒬`,
  `(p̄/π) J(q̃, p_A) = 31/48 ↔ A = 1/2 ∧ q̃ = q_{11/32} + c p_{1/2}` for some `c ∈ ℂ`.
* `Qgeo.Sym.gauge_unique`: if moreover `∫ p_{1/2} q̃ = 0`, then `c = 0`, so `q̃ = q_{11/32}`
  (`gauge_c_zero`: `c = 0` from the representation and `∫ p q̃ = 0` alone).
* `Qgeo.Sym.kernel`: Lemma `appK:B1` for `f = p_{1/2}` and range one `q` (instance:
  `kernel_instance`).
* Non-vacuity: `qstar_add_mem_Q` (every `q_{11/32} + c p_{1/2}` is in `𝒬`), `equality_witness`
  (equality at `A = 1/2`, `q̃ = q_{11/32}`), `qstar_orth` (`q_{11/32}` satisfies the gauge condition).

Route (differs from the paper's proof in two places):
1. `A = 1/2`: the chain of `bound_pos` read backwards and Proposition `appK:prop5`
   (`Qgeo.kappaInt_min`), as in the paper.
2. Minimisers: instead of the vanishing cross term on the affine space `𝒬_fin`, the parallelogram law
   `J((q̃ + q*)/2) + ∫|∂_z((q̃ - q*)/(2p))|² = (J(q̃) + J(q*))/2` (pointwise, in `[0, ∞]`, no
   integrability needed). The average is in `𝒬`, so `J` of it is at least `31π/96`; hence
   `∂_z((q̃ - q*)/p) = 0` almost everywhere on `{p > 0}`, and everywhere on the open set
   `(-π, π)² ∩ {p > 0}` by continuity.
3. Lemma `appK:B1` is not formalised in general. It is replaced, for `p = p_{1/2}` and range one `q`,
   by evaluation of the numerator `2p²∂_z(d/p)` at the eight points `{-π/2, 0, π/2}² \ {0}`:
   the resulting `8 × 9` linear system has rank 8 and kernel spanned by the coefficients of `p_{1/2}`
   (certificate coefficients found by sympy, checked by `linear_combination`).

What stays on paper: Proposition `appK:R` and Section `appK:sec:normal` (the limit pair and its
normalisation), Lemma `appK:A0` (the case `A = 0`), the derivation of `∫ p q̃ = 0` from (R0) in
the gauge remark (here it is a hypothesis), Lemma `appK:B1` in general, and the "other frames"
paragraph.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-! ## Linear algebra of the basis `T9` -/

/-- Coefficients of `p_{1/2} = 3/2 - (cos k_x + cos k_y)/2 - cos k_x cos k_y/2`. -/
def pHc : Fin 9 → ℂ := ![3 / 2, -1 / 2, -1 / 2, -1 / 2, 0, 0, 0, 0, 0]

theorem pA_half_cast (x y : ℝ) :
    (pA (1 / 2) x y : ℂ) = 3 / 2 - (Real.cos x : ℂ) / 2 - (Real.cos y : ℂ) / 2
      - (Real.cos x : ℂ) * (Real.cos y : ℂ) / 2 := by
  simp only [pA]
  push_cast
  ring

theorem T9_pHc (x y : ℝ) : T9 pHc x y = (pA (1 / 2) x y : ℂ) := by
  rw [pA_half_cast]
  simp only [T9, pHc, Matrix.cons_val]
  ring

theorem T9_lin (a b : Fin 9 → ℂ) (c : ℂ) (x y : ℝ) :
    T9 (fun i => a i + c * b i) x y = T9 a x y + c * T9 b x y := by
  simp only [T9]
  ring

theorem T9_sub (a b : Fin 9 → ℂ) (x y : ℝ) : T9 (a - b) x y = T9 a x y - T9 b x y := by
  simp only [T9, Pi.sub_apply]
  ring

theorem dzq_sub (a b : Fin 9 → ℂ) (A s₁ s₂ x y : ℝ) :
    dzq (a - b) A s₁ s₂ x y = dzq a A s₁ s₂ x y - dzq b A s₁ s₂ x y := by
  simp only [dzq, T9, dX, dY, Pi.sub_apply, Matrix.cons_val]
  ring

theorem dzq_lin (a b : Fin 9 → ℂ) (c : ℂ) (A s₁ s₂ x y : ℝ) :
    dzq (fun i => a i + c * b i) A s₁ s₂ x y = dzq a A s₁ s₂ x y + c * dzq b A s₁ s₂ x y := by
  simp only [dzq, T9, dX, dY, Matrix.cons_val]
  ring

/-- `∂_z(p/p) = 0`. -/
theorem dzq_pHc (x y : ℝ) : dzq pHc (1 / 2) 0 0 x y = 0 := by
  simp only [dzq, T9, dX, dY, pHc, Matrix.cons_val, pN, pA, pNx, pNy]
  rw [div_eq_zero_iff]
  left
  push_cast
  ring

/-- Membership in `𝒬` for `T9 d`: three linear conditions. -/
theorem T9_mem_Q_iff (d : Fin 9 → ℂ) :
    T9 d ∈ Q ↔ d 0 + d 1 + d 2 + d 3 = 0 ∧ (d 4 + d 6 - Complex.I * (d 5 + d 7)) / 2 = 1 ∧
      (d 4 + d 6 + Complex.I * (d 5 + d 7)) / 2 = 0 := by
  have h0 : T9 d 0 0 = d 0 + d 1 + d 2 + d 3 := by simp [T9]
  show RangeOne (T9 d) ∧ T9 d 0 0 = 0 ∧ dz (T9 d) 0 0 = 1 ∧ dzb (T9 d) 0 0 = 0 ↔ _
  rw [dz_T9, dzb_T9, T9_dX_zero, T9_dY_zero, h0]
  exact ⟨fun h => h.2, fun h => ⟨(rangeOne_iff _).2 ⟨d, rfl⟩, h⟩⟩

theorem avgc_mem_Q {a b : Fin 9 → ℂ} (ha : T9 a ∈ Q) (hb : T9 b ∈ Q) : T9 (avgc a b) ∈ Q := by
  rw [T9_mem_Q_iff] at ha hb ⊢
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  simp only [avgc]
  exact ⟨by linear_combination (a1 + b1) / 2, by linear_combination (a2 + b2) / 2,
    by linear_combination (a3 + b3) / 2⟩

theorem qstar_add_eq (c : ℂ) :
    (fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ))
      = T9 (fun i => qbc (11 / 32) i + c * pHc i) := by
  funext x y
  rw [T9_lin, ← qb_eq_T9, T9_pHc]

/-- Every `q_{11/32} + c p_{1/2}` is admissible. -/
theorem qstar_add_mem_Q (c : ℂ) : (fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ)) ∈ Q := by
  rw [qstar_add_eq c, T9_mem_Q_iff]
  have h := qb_mem_Q (11 / 32)
  rw [qb_eq_T9, T9_mem_Q_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [pHc, Matrix.cons_val]
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-! ## The minimum at `A = 1/2` -/

theorem pbar_half : pbar (pA (1 / 2)) = 2 := by
  rw [pbar_pA]; norm_num

theorem J_qstar : J (qb (11 / 32)) (pA (1 / 2)) = ENNReal.ofReal (31 * π / 96) := by
  rw [J_qb_eq (A := 1 / 2) (by norm_num), JAb_eq (A := 1 / 2) (by norm_num), Qgeo.J_half_min]

theorem J_half_lower {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    ENNReal.ofReal (31 * π / 96) ≤ J q (pA (1 / 2)) := by
  obtain ⟨b, hb, -⟩ := exists_qb_le (1 / 2) hq
  rw [J_qb_eq (A := 1 / 2) (by norm_num), JAb_eq (A := 1 / 2) (by norm_num)] at hb
  exact (ENNReal.ofReal_le_ofReal (Qgeo.J_half_ge b)).trans hb

theorem J_qstar_add (c : ℂ) :
    J (fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ)) (pA (1 / 2))
      = ENNReal.ofReal (31 * π / 96) := by
  rw [qstar_add_eq c, ← pN_zero, J_T9, ← J_qstar, qb_eq_T9, ← pN_zero, J_T9]
  refine lintegral_congr fun k => ?_
  rw [dzq_lin (qbc (11 / 32)) pHc c, dzq_pHc, mul_zero, add_zero]

/-! ## The parallelogram law -/

theorem norm_para (u w : ℂ) :
    ENNReal.ofReal (‖(u + w) / 2‖ ^ 2) + ENNReal.ofReal (‖(u - w) / 2‖ ^ 2)
      = ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (1 / 2)
        + ENNReal.ofReal (‖w‖ ^ 2) * ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h := parallelogram_law_with_norm ℝ u w
  rw [norm_div, norm_div, Complex.norm_two]
  linear_combination h / 4

theorem J_para (A s₁ s₂ : ℝ) (a b : Fin 9 → ℂ) :
    J (T9 (avgc a b)) (pN A s₁ s₂)
      + ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq (a - b) A s₁ s₂ k.1 k.2 / 2‖ ^ 2)
      = J (T9 a) (pN A s₁ s₂) * ENNReal.ofReal (1 / 2)
        + J (T9 b) (pN A s₁ s₂) * ENNReal.ofReal (1 / 2) := by
  simp only [J_T9]
  have hm : ∀ d : Fin 9 → ℂ, Measurable fun k : ℝ × ℝ =>
      ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
    fun d => ((measurable_dzq d A s₁ s₂).norm.pow_const 2).ennreal_ofReal
  calc (∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq (avgc a b) A s₁ s₂ k.1 k.2‖ ^ 2))
        + ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq (a - b) A s₁ s₂ k.1 k.2 / 2‖ ^ 2)
      = ∫⁻ k in Spos A s₁ s₂, (ENNReal.ofReal (‖dzq (avgc a b) A s₁ s₂ k.1 k.2‖ ^ 2)
          + ENNReal.ofReal (‖dzq (a - b) A s₁ s₂ k.1 k.2 / 2‖ ^ 2)) :=
        (lintegral_add_left' (hm (avgc a b)).aemeasurable _).symm
    _ = ∫⁻ k in Spos A s₁ s₂, (ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2) * ENNReal.ofReal (1 / 2)
          + ENNReal.ofReal (‖dzq b A s₁ s₂ k.1 k.2‖ ^ 2) * ENNReal.ofReal (1 / 2)) := by
        refine lintegral_congr fun k => ?_
        rw [dzq_avg, dzq_sub]
        exact norm_para _ _
    _ = (∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2))
            * ENNReal.ofReal (1 / 2)
          + (∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq b A s₁ s₂ k.1 k.2‖ ^ 2))
            * ENNReal.ofReal (1 / 2) := by
        rw [lintegral_add_left' ((hm a).mul_const _).aemeasurable,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- A minimiser differs from `q*` by a function with `∂_z(·/p) = 0` a.e. on `{p > 0}`. -/
theorem diff_zero_ae {a : Fin 9 → ℂ} (ha : T9 a ∈ Q)
    (hJ : J (T9 a) (pA (1 / 2)) = ENNReal.ofReal (31 * π / 96)) :
    ∀ᵐ k ∂(volume.restrict (Spos (1 / 2) 0 0)),
      dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2 = 0 := by
  have hb : T9 (qbc (11 / 32)) ∈ Q := by rw [← qb_eq_T9]; exact qb_mem_Q _
  have hJb : J (T9 (qbc (11 / 32))) (pA (1 / 2)) = ENNReal.ofReal (31 * π / 96) := by
    rw [← qb_eq_T9]; exact J_qstar
  have hm : ENNReal.ofReal (31 * π / 96) ≤ J (T9 (avgc a (qbc (11 / 32)))) (pA (1 / 2)) :=
    J_half_lower (avgc_mem_Q ha hb)
  have hP := J_para (1 / 2) 0 0 a (qbc (11 / 32))
  rw [pN_zero, hJ, hJb] at hP
  have hMM : ENNReal.ofReal (31 * π / 96) * ENNReal.ofReal (1 / 2)
      + ENNReal.ofReal (31 * π / 96) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (31 * π / 96) := by
    rw [← mul_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hMM] at hP
  set D := ∫⁻ k in Spos (1 / 2) 0 0,
    ENNReal.ofReal (‖dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2 / 2‖ ^ 2) with hD_def
  have h1 : ENNReal.ofReal (31 * π / 96) + D ≤ ENNReal.ofReal (31 * π / 96) + 0 := by
    rw [add_zero]
    calc ENNReal.ofReal (31 * π / 96) + D
        ≤ J (T9 (avgc a (qbc (11 / 32)))) (pA (1 / 2)) + D := by gcongr
      _ = ENNReal.ofReal (31 * π / 96) := hP
  have hD : D = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h1) zero_le
  have hmeas : Measurable fun k : ℝ × ℝ =>
      ENNReal.ofReal (‖dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2 / 2‖ ^ 2) :=
    (((measurable_dzq _ _ _ _).div_const 2).norm.pow_const 2).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hmeas).1 hD
  filter_upwards [hae] with k hk
  simp only [Pi.zero_apply] at hk
  have h2 : ‖dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2 / 2‖ ^ 2 = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.1 hk) (sq_nonneg _)
  have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
  rw [norm_eq_zero, div_eq_zero_iff] at h3
  exact h3.resolve_right two_ne_zero

/-! ## From almost everywhere to the open set `(-π, π)² ∩ {p > 0}` -/

/-- `(-π, π)² ∩ {p_{1/2} > 0}`. -/
def UH : Set (ℝ × ℝ) := (Set.Ioo (-π) π ×ˢ Set.Ioo (-π) π) ∩ {k | 0 < pN (1 / 2) 0 0 k.1 k.2}

theorem isOpen_UH : IsOpen UH :=
  (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const (continuous_pN _ _ _))

theorem UH_sub : UH ⊆ Spos (1 / 2) 0 0 := by
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hp⟩
  exact Set.mem_inter (Set.mk_mem_prod (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)) hp

theorem continuousOn_dzq (e : Fin 9 → ℂ) :
    ContinuousOn (fun k : ℝ × ℝ => dzq e (1 / 2) 0 0 k.1 k.2) UH := by
  have h1 := continuous_T9 (dX e)
  have h2 := continuous_T9 (dY e)
  have h3 := continuous_T9 e
  have hp := Complex.continuous_ofReal.comp (continuous_pN (1 / 2) 0 0)
  have hx := Complex.continuous_ofReal.comp (continuous_pNx (1 / 2) 0 0)
  have hy := Complex.continuous_ofReal.comp (continuous_pNy (1 / 2) 0 0)
  have hnum : Continuous fun k : ℝ × ℝ =>
      ((T9 (dX e) k.1 k.2 - Complex.I * T9 (dY e) k.1 k.2) * (pN (1 / 2) 0 0 k.1 k.2 : ℂ)
        - T9 e k.1 k.2 * ((pNx (1 / 2) 0 0 k.1 k.2 : ℂ)
          - Complex.I * (pNy (1 / 2) 0 0 k.1 k.2 : ℂ))) :=
    ((h1.sub (continuous_const.mul h2)).mul hp).sub (h3.mul (hx.sub (continuous_const.mul hy)))
  have hden : Continuous fun k : ℝ × ℝ => 2 * (pN (1 / 2) 0 0 k.1 k.2 : ℂ) ^ 2 :=
    continuous_const.mul (hp.pow 2)
  unfold dzq
  refine hnum.continuousOn.div hden.continuousOn fun k hk => ?_
  have hpk : 0 < pN (1 / 2) 0 0 k.1 k.2 := hk.2
  have hp' : (pN (1 / 2) 0 0 k.1 k.2 : ℂ) ≠ 0 := by exact_mod_cast hpk.ne'
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hp')

theorem eqOn_UH {a : Fin 9 → ℂ} (ha : T9 a ∈ Q)
    (hJ : J (T9 a) (pA (1 / 2)) = ENNReal.ofReal (31 * π / 96)) :
    ∀ k ∈ UH, dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2 = 0 := by
  have hU := ae_restrict_of_ae_restrict_of_subset UH_sub (diff_zero_ae ha hJ)
  have hEq : Set.EqOn (fun k : ℝ × ℝ => dzq (a - qbc (11 / 32)) (1 / 2) 0 0 k.1 k.2)
      (fun _ => 0) UH :=
    Measure.eqOn_open_of_ae_eq hU isOpen_UH (continuousOn_dzq _) continuousOn_const
  exact fun k hk => hEq hk

/-! ## Lemma `appK:B1` for `p_{1/2}`, by evaluation at eight points -/

/-- The numerator `2p²∂_z(T9 e/p)` vanishes where `∂_z(T9 e/p)` does. -/
theorem num_zero {e : Fin 9 → ℂ} {x y : ℝ} (hp : 0 < pN (1 / 2) 0 0 x y)
    (h : dzq e (1 / 2) 0 0 x y = 0) :
    (T9 (dX e) x y - Complex.I * T9 (dY e) x y) * (pN (1 / 2) 0 0 x y : ℂ)
      - T9 e x y * ((pNx (1 / 2) 0 0 x y : ℂ) - Complex.I * (pNy (1 / 2) 0 0 x y : ℂ)) = 0 := by
  have hp' : (pN (1 / 2) 0 0 x y : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold dzq at h
  rcases div_eq_zero_iff.1 h with h | h
  · exact h
  · exact absurd h (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp'))

theorem num_at {e : Fin 9 → ℂ} (hz : ∀ k ∈ UH, dzq e (1 / 2) 0 0 k.1 k.2 = 0) {x y : ℝ}
    (hx : -π < x ∧ x < π) (hy : -π < y ∧ y < π) (hp : 0 < pN (1 / 2) 0 0 x y) :
    (T9 (dX e) x y - Complex.I * T9 (dY e) x y) * (pN (1 / 2) 0 0 x y : ℂ)
      - T9 e x y * ((pNx (1 / 2) 0 0 x y : ℂ) - Complex.I * (pNy (1 / 2) 0 0 x y : ℂ)) = 0 :=
  num_zero hp (hz (x, y) (Set.mem_inter (Set.mk_mem_prod hx hy) hp))

theorem hm_pi : -π < -(π / 2) ∧ -(π / 2) < π := by
  constructor <;> linarith [pi_pos]

theorem h0_pi : -π < (0 : ℝ) ∧ (0 : ℝ) < π := by
  constructor <;> linarith [pi_pos]

theorem hp_pi : -π < π / 2 ∧ π / 2 < π := by
  constructor <;> linarith [pi_pos]

section points

variable {e : Fin 9 → ℂ} (hz : ∀ k ∈ UH, dzq e (1 / 2) 0 0 k.1 k.2 = 0)
include hz

theorem PtE0 : e 0 * (1 / 2 - Complex.I / 2) + 3 * e 1 / 2 - 3 * e 2 * Complex.I / 2
    + e 4 * (Complex.I / 2 - 1 / 2) + e 5 * (Complex.I / 2 - 1 / 2) + 3 * e 6 * Complex.I / 2
    - 3 * e 7 / 2 + e 8 * (1 / 2 - Complex.I / 2) = 0 := by
  have h := num_at hz hm_pi hm_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  push_cast at h
  linear_combination h

theorem PtE1 : e 0 + e 1 + e 2 + e 3 - e 4 - e 5 * Complex.I - e 6 + e 8 * Complex.I = 0 := by
  have h := num_at hz hm_pi h0_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] at h
  push_cast at h
  linear_combination h

theorem PtE2 : e 0 * (Complex.I / 2 + 1 / 2) + 3 * e 1 / 2 + 3 * e 2 * Complex.I / 2
    + e 4 * (-Complex.I / 2 - 1 / 2) + e 5 * (Complex.I / 2 + 1 / 2) - 3 * e 6 * Complex.I / 2
    + 3 * e 7 / 2 + e 8 * (-Complex.I / 2 - 1 / 2) = 0 := by
  have h := num_at hz hm_pi hp_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  push_cast at h
  linear_combination h

theorem PtE3 : -e 0 * Complex.I - e 1 * Complex.I - e 2 * Complex.I - e 3 * Complex.I + e 4
    + e 5 * Complex.I + e 7 * Complex.I - e 8 = 0 := by
  have h := num_at hz h0_pi hm_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] at h
  push_cast at h
  linear_combination h

theorem PtE4 : e 0 * Complex.I + e 1 * Complex.I + e 2 * Complex.I + e 3 * Complex.I + e 4
    + e 5 * Complex.I + e 7 * Complex.I + e 8 = 0 := by
  have h := num_at hz h0_pi hp_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] at h
  push_cast at h
  linear_combination h

theorem PtE5 : e 0 * (-Complex.I / 2 - 1 / 2) - 3 * e 1 / 2 - 3 * e 2 * Complex.I / 2
    + e 4 * (-Complex.I / 2 - 1 / 2) + e 5 * (Complex.I / 2 + 1 / 2) - 3 * e 6 * Complex.I / 2
    + 3 * e 7 / 2 + e 8 * (Complex.I / 2 + 1 / 2) = 0 := by
  have h := num_at hz hp_pi hm_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  push_cast at h
  linear_combination h

theorem PtE6 : -e 0 - e 1 - e 2 - e 3 - e 4 - e 5 * Complex.I - e 6 - e 8 * Complex.I = 0 := by
  have h := num_at hz hp_pi h0_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero] at h
  push_cast at h
  linear_combination h

theorem PtE7 : e 0 * (Complex.I / 2 - 1 / 2) - 3 * e 1 / 2 + 3 * e 2 * Complex.I / 2
    + e 4 * (Complex.I / 2 - 1 / 2) + e 5 * (Complex.I / 2 - 1 / 2) + 3 * e 6 * Complex.I / 2
    - 3 * e 7 / 2 + e 8 * (Complex.I / 2 - 1 / 2) = 0 := by
  have h := num_at hz hp_pi hp_pi (by norm_num [pN, pA])
  simp only [T9, dX, dY, pN, pA, pNx, pNy, Matrix.cons_val,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  push_cast at h
  linear_combination h

theorem PtG0 : e 0 + 3 * e 1 = 0 := by
  linear_combination (1/2) * PtE0 hz + (1/4) * PtE1 hz + (1/2) * PtE2 hz + (-Complex.I/4) * PtE3 hz
    + (Complex.I/4) * PtE4 hz + (-1/2) * PtE5 hz + (-1/4) * PtE6 hz + (-1/2) * PtE7 hz
    + (-e 0/2 - e 1/2 - e 2/2 - e 3/2) * Complex.I_sq

theorem PtG2 : -e 1 + e 2 = 0 := by
  linear_combination (Complex.I/6 - 1/6) * PtE0 hz + (-1/6) * PtE1 hz + (-Complex.I/6 - 1/6) * PtE2 hz
    + (Complex.I/6) * PtE3 hz + (-Complex.I/6) * PtE4 hz + (Complex.I/6 + 1/6) * PtE5 hz
    + (1/6) * PtE6 hz + (1/6 - Complex.I/6) * PtE7 hz
    + (2*e 0/3 + e 1/3 + 4*e 2/3 + e 3/3) * Complex.I_sq

theorem PtG3 : -e 1 + e 3 = 0 := by
  linear_combination (-Complex.I/6 - 1/3) * PtE0 hz + (1/6) * PtE1 hz + (Complex.I/6 - 1/3) * PtE2 hz
    + (Complex.I/3) * PtE3 hz + (-Complex.I/3) * PtE4 hz + (1/3 - Complex.I/6) * PtE5 hz
    + (-1/6) * PtE6 hz + (Complex.I/6 + 1/3) * PtE7 hz
    + (e 0/3 + 2*e 1/3 - e 2/3 + 2*e 3/3) * Complex.I_sq

theorem PtG4 : e 4 = 0 := by
  linear_combination (Complex.I/20 - 1/4) * PtE0 hz + (-3/20) * PtE1 hz + (-Complex.I/20 - 1/4) * PtE2 hz
    + (3/20) * PtE3 hz + (3/20) * PtE4 hz + (-Complex.I/20 - 1/4) * PtE5 hz + (-3/20) * PtE6 hz
    + (Complex.I/20 - 1/4) * PtE7 hz + (-e 4/10 - 3*e 6/10) * Complex.I_sq

theorem PtG5 : e 5 = 0 := by
  linear_combination (1/20 - Complex.I/4) * PtE0 hz + (3*Complex.I/20) * PtE1 hz
    + (-Complex.I/4 - 1/20) * PtE2 hz + (-3*Complex.I/20) * PtE3 hz + (-3*Complex.I/20) * PtE4 hz
    + (-Complex.I/4 - 1/20) * PtE5 hz + (3*Complex.I/20) * PtE6 hz + (1/20 - Complex.I/4) * PtE7 hz
    + (11*e 5/10 + 3*e 7/10) * Complex.I_sq

theorem PtG6 : e 6 = 0 := by
  linear_combination (-Complex.I/10) * PtE0 hz + (-1/5) * PtE1 hz + (Complex.I/10) * PtE2 hz
    + (-3/10) * PtE3 hz + (-3/10) * PtE4 hz + (Complex.I/10) * PtE5 hz + (-1/5) * PtE6 hz
    + (-Complex.I/10) * PtE7 hz + (e 4/5 + 3*e 6/5) * Complex.I_sq

theorem PtG7 : e 7 = 0 := by
  linear_combination (-1/10) * PtE0 hz + (-3*Complex.I/10) * PtE1 hz + (1/10) * PtE2 hz
    + (-Complex.I/5) * PtE3 hz + (-Complex.I/5) * PtE4 hz + (1/10) * PtE5 hz
    + (-3*Complex.I/10) * PtE6 hz + (-1/10) * PtE7 hz + (-e 5/5 + 2*e 7/5) * Complex.I_sq

theorem PtG8 : e 8 = 0 := by
  linear_combination (-Complex.I/4) * PtE1 hz + (-1/4) * PtE3 hz + (1/4) * PtE4 hz
    + (Complex.I/4) * PtE6 hz + (e 8/2) * Complex.I_sq

/-- **Lemma `appK:B1` (app_kappa1.tex lines 31 to 36) for `f = p_{1/2}` and range one `q`.** If
`∂_z(T9 e/p_{1/2}) = 0` on `(-π, π)² ∩ {p_{1/2} > 0}`, then `T9 e = c p_{1/2}` with `c = -2 e₁`.
The hypothesis is stated through the explicit quotient formula `dzq` (equal to `∂_z(T9 e/p)` where
`p ≠ 0`, `dz_div_T9`) on the fixed open set `UH`, not on an arbitrary open set as in B1; only
the eight points `{-π/2, 0, π/2}² \ {0}` of `UH` are used. Instance: `kernel_instance`. -/
theorem kernel (x y : ℝ) : T9 e x y = (-2 * e 1) * (pA (1 / 2) x y : ℂ) := by
  rw [pA_half_cast]
  simp only [T9]
  linear_combination PtG0 hz + (Real.cos y : ℂ) * PtG2 hz
    + ((Real.cos x : ℂ) * (Real.cos y : ℂ)) * PtG3 hz + (Real.sin x : ℂ) * PtG4 hz
    + (Real.sin y : ℂ) * PtG5 hz + ((Real.sin x : ℂ) * (Real.cos y : ℂ)) * PtG6 hz
    + ((Real.cos x : ℂ) * (Real.sin y : ℂ)) * PtG7 hz + ((Real.sin x : ℂ) * (Real.sin y : ℂ)) * PtG8 hz

end points

/-- The hypothesis of `kernel` holds for `e = p_{1/2}` (non-vacuity). -/
theorem kernel_instance : ∀ k ∈ UH, dzq pHc (1 / 2) 0 0 k.1 k.2 = 0 :=
  fun k _ => dzq_pHc k.1 k.2

/-! ## The equality case -/

/-- Equality forces `A = 1/2` (Proposition `appK:prop5`, equality case). -/
theorem eq_half {A : ℝ} (hA : 0 < A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h : ENNReal.ofReal (pbar (pA A) / π) * J q (pA A) = ENNReal.ofReal (31 / 48)) :
    A = 1 / 2 := by
  obtain ⟨b, hb, -⟩ := exists_qb_le A hq
  rw [J_qb_eq hA, JAb_eq hA] at hb
  have h1 : ENNReal.ofReal (pbar (pA A) / π * Qgeo.Jint A b) ≤ ENNReal.ofReal (31 / 48) := by
    rw [ENNReal.ofReal_mul (by rw [pbar_pA A]; positivity), ← h]
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  have hbdd : BddBelow (Set.range fun b' => Qgeo.Jint A b' / π) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b', rfl⟩
    exact div_nonneg (Jint_nonneg A b') pi_pos.le
  have hΦ : Qgeo.PhiInt A ≤ Qgeo.Jint A b / π := by
    unfold Qgeo.PhiInt
    exact ciInf_le hbdd b
  have hm : 0 ≤ max 2 (4 * A) := le_trans (by norm_num) (le_max_left 2 (4 * A))
  rw [pbar_pA A] at h1
  have hk : Qgeo.kappaInt A ≤ 31 / 48 := by
    unfold Qgeo.kappaInt
    calc max 2 (4 * A) * Qgeo.PhiInt A ≤ max 2 (4 * A) * (Qgeo.Jint A b / π) :=
          mul_le_mul_of_nonneg_left hΦ hm
      _ = max 2 (4 * A) / π * Qgeo.Jint A b := by ring
      _ ≤ 31 / 48 := h1
  exact (Qgeo.kappaInt_min hA).2.1 (le_antisymm hk (Qgeo.kappaInt_min hA).1)

theorem ofReal_31_48 : ENNReal.ofReal (31 / 48)
    = ENNReal.ofReal (2 / π) * ENNReal.ofReal (31 * π / 96) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := pi_pos.ne'
  field_simp
  ring

/-- At `A = 1/2`, equality forces `q̃ = q_{11/32} + c p_{1/2}`. -/
theorem forward_half {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h : ENNReal.ofReal (pbar (pA (1 / 2)) / π) * J q (pA (1 / 2)) = ENNReal.ofReal (31 / 48)) :
    ∃ c : ℂ, ∀ x y : ℝ, q x y = qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ) := by
  rw [pbar_half, ofReal_31_48] at h
  have h2pi : ENNReal.ofReal (2 / π) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hJ := (ENNReal.mul_right_inj h2pi ENNReal.ofReal_ne_top).1 h
  have hq' := hq
  obtain ⟨hR, -⟩ := hq'
  obtain ⟨a, rfl⟩ := (rangeOne_iff q).1 hR
  refine ⟨-2 * (a - qbc (11 / 32)) 1, fun x y => ?_⟩
  have hk := kernel (eqOn_UH hq hJ) x y
  rw [T9_sub] at hk
  rw [qb_eq_T9]
  linear_combination hk

/-- **Corollary `appK:K2`, reduced form** (app_kappa1.tex lines 368 to 373). For `A > 0` and
`q̃ ∈ 𝒬`: `(p̄/π) J(q̃, p_A) = 31/48` iff `A = 1/2` and `q̃ = q_{11/32} + c p_{1/2}` for some
`c ∈ ℂ`. The limit pair and its reduction to `(q̃, p_A)` (Proposition `appK:R`, Section
`appK:sec:normal`, Lemma `appK:cubic`, Lemma `appK:A0`) stay on paper. -/
theorem equality_iff {A : ℝ} (hA : 0 < A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    ENNReal.ofReal (pbar (pA A) / π) * J q (pA A) = ENNReal.ofReal (31 / 48) ↔
      A = 1 / 2 ∧ ∃ c : ℂ, ∀ x y : ℝ, q x y = qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ) := by
  constructor
  · intro h
    have hA2 := eq_half hA hq h
    subst hA2
    exact ⟨rfl, forward_half hq h⟩
  · rintro ⟨rfl, c, hc⟩
    have hqc : q = fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ) :=
      funext fun x => funext fun y => hc x y
    rw [hqc, J_qstar_add, pbar_half, ofReal_31_48]

/-! ## The gauge -/

/-- `k ↦ -k`. -/
def Ng (k : ℝ × ℝ) : ℝ × ℝ := (-k.1, -k.2)

theorem mp_Ng : MeasurePreserving Ng volume volume := by
  have h2 : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  exact h2

/-- `k ↦ -k` as a measurable equivalence. -/
def Ngeq : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := Ng
  invFun := Ng
  left_inv k := by simp [Ng]
  right_inv k := by simp [Ng]
  measurable_toFun := measurable_fst.neg.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.neg.prodMk measurable_snd.neg

theorem me_Ng : MeasurableEmbedding Ng := Ngeq.measurableEmbedding

theorem preimage_Ng : Ng ⁻¹' square = square := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Ng, square, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `∫ p_{1/2} q_{11/32} = 0`: `p` is even and `q_b` is odd. -/
theorem qstar_orth : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2 = 0 := by
  have h := mp_Ng.setIntegral_preimage_emb me_Ng
    (fun k : ℝ × ℝ => (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2) square
  rw [preimage_Ng] at h
  have hodd : ∀ k : ℝ × ℝ, (pA (1 / 2) (Ng k).1 (Ng k).2 : ℂ) * qb (11 / 32) (Ng k).1 (Ng k).2
      = -((pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2) := by
    intro k
    simp only [Ng, pA, qb, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  simp only [hodd, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem pA_half_pos {x y : ℝ} (hx : x ∈ Set.Ioo (π / 2) π) (hy : y ∈ Set.Ioo (π / 2) π) :
    0 < pA (1 / 2) x y := by
  have cx := Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, pi_pos])
  have cy := Real.cos_neg_of_pi_div_two_lt_of_lt hy.1 (by linarith [hy.2, pi_pos])
  have := Real.neg_one_le_cos x
  have := Real.neg_one_le_cos y
  have hprod : 0 ≤ -Real.cos x * (1 + Real.cos y) :=
    mul_nonneg (by linarith) (by linarith)
  unfold pA
  nlinarith

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem integral_pp_pos : 0 < ∫ k in square, pA (1 / 2) k.1 k.2 * pA (1 / 2) k.1 k.2 := by
  have hc : Continuous fun k : ℝ × ℝ => pA (1 / 2) k.1 k.2 * pA (1 / 2) k.1 k.2 := by
    unfold pA; fun_prop
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun k => mul_self_nonneg _)
    (hc.continuousOn.integrableOn_compact square_compact)]
  have hsub : Set.Ioo (π / 2) π ×ˢ Set.Ioo (π / 2) π
      ⊆ Function.support (fun k : ℝ × ℝ => pA (1 / 2) k.1 k.2 * pA (1 / 2) k.1 k.2) ∩ square := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hp := pA_half_pos hx hy
    refine Set.mem_inter ?_ ?_
    · rw [Function.mem_support]
      exact (mul_pos hp hp).ne'
    · exact Set.mk_mem_prod ⟨by linarith [hx.1, pi_pos], hx.2.le⟩
        ⟨by linarith [hy.1, pi_pos], hy.2.le⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have h : 0 < π - π / 2 := by linarith [pi_pos]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 h).ne' (ENNReal.ofReal_pos.2 h).ne'

theorem integral_pp_ne :
    ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ) ≠ 0 := by
  have h : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ)
      = ((∫ k in square, pA (1 / 2) k.1 k.2 * pA (1 / 2) k.1 k.2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext k
    exact (Complex.ofReal_mul _ _).symm
  rw [h, Ne, Complex.ofReal_eq_zero]
  exact integral_pp_pos.ne'

/-- If `q̃ = q_{11/32} + c p_{1/2}` and `∫ p_{1/2} q̃ = 0`, then `c = 0` (line 375: `c ∫ p² = 0`). -/
theorem gauge_c_zero {q : ℝ → ℝ → ℂ} {c : ℂ}
    (hc : ∀ x y : ℝ, q x y = qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ))
    (horth : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * q k.1 k.2 = 0) : c = 0 := by
  have hI1 : IntegrableOn (fun k : ℝ × ℝ => (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2)
      square := by
    have hc1 : Continuous fun k : ℝ × ℝ => (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2 := by
      unfold pA qb; fun_prop
    exact hc1.continuousOn.integrableOn_compact square_compact
  have hI2 : IntegrableOn (fun k : ℝ × ℝ => (pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ))
      square := by
    have hc2 : Continuous fun k : ℝ × ℝ => (pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ) := by
      unfold pA; fun_prop
    exact hc2.continuousOn.integrableOn_compact square_compact
  have hsplit : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * q k.1 k.2
      = (∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2)
        + c * ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ) := by
    rw [← integral_const_mul, ← integral_add hI1 (hI2.const_mul c)]
    congr 1
    funext k
    rw [hc]
    ring
  rw [hsplit, qstar_orth, zero_add] at horth
  exact (mul_eq_zero.1 horth).resolve_right integral_pp_ne

/-- **The gauge remark after Corollary `appK:K2`** (app_kappa1.tex line 375): with the
normalisation `∫ p q̃ = 0`, the constant `c` of `equality_iff` is `0`, so the optimal profile is
exactly `q_{11/32}`. That `∫ p q̃ = 0` holds in the gauge of Proposition `appK:R` (from (R0))
stays on paper; here it is a hypothesis. -/
theorem gauge_unique {A : ℝ} (hA : 0 < A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h : ENNReal.ofReal (pbar (pA A) / π) * J q (pA A) = ENNReal.ofReal (31 / 48))
    (horth : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * q k.1 k.2 = 0) :
    A = 1 / 2 ∧ (∀ c : ℂ, (∀ x y : ℝ, q x y = qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ)) →
      c = 0) ∧ q = qb (11 / 32) := by
  obtain ⟨hA2, c, hc⟩ := (equality_iff hA hq).1 h
  refine ⟨hA2, fun c' hc' => gauge_c_zero hc' horth, ?_⟩
  have hc0 := gauge_c_zero hc horth
  funext x y
  rw [hc, hc0, zero_mul, add_zero]

/-! ## Non-vacuity -/

/-- Equality holds at `A = 1/2`, `q̃ = q_{11/32}` (the constant `31/48` is attained). -/
theorem equality_witness :
    ENNReal.ofReal (pbar (pA (1 / 2)) / π) * J (qb (11 / 32)) (pA (1 / 2))
      = ENNReal.ofReal (31 / 48) := by
  rw [pbar_half, J_qstar, ofReal_31_48]

/-- All hypotheses of `gauge_unique` hold together at `A = 1/2`, `q̃ = q_{11/32}`; all hypotheses of
`equality_iff` and its right side hold at `A = 1/2`, `q̃ = q_{11/32} + c p_{1/2}` for every `c`. -/
theorem nonvacuous :
    (qb (11 / 32) ∈ Q ∧
      ENNReal.ofReal (pbar (pA (1 / 2)) / π) * J (qb (11 / 32)) (pA (1 / 2))
        = ENNReal.ofReal (31 / 48) ∧
      ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2 = 0) ∧
    ∀ c : ℂ, (fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ)) ∈ Q ∧
      ENNReal.ofReal (pbar (pA (1 / 2)) / π)
        * J (fun x y => qb (11 / 32) x y + c * (pA (1 / 2) x y : ℂ)) (pA (1 / 2))
        = ENNReal.ofReal (31 / 48) :=
  ⟨⟨qb_mem_Q _, equality_witness, qstar_orth⟩, fun c =>
    ⟨qstar_add_mem_Q c, (equality_iff (by norm_num) (qstar_add_mem_Q c)).2
      ⟨rfl, c, fun _ _ => rfl⟩⟩⟩

end Qgeo.Sym

#print axioms Qgeo.Sym.equality_iff
#print axioms Qgeo.Sym.gauge_unique
#print axioms Qgeo.Sym.nonvacuous
#print axioms Qgeo.Sym.gauge_c_zero
#print axioms Qgeo.Sym.kernel
#print axioms Qgeo.Sym.kernel_instance
