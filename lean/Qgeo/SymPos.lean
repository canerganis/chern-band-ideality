import Qgeo.SymAvg
import Qgeo.TorusMain

/-!
# Lemma `appK:sym` for `A > 0`, and the reduced 31/48 bound over all of `𝒬`

* `JAb_eq`, `J_qb_eq`: for `A > 0`, `J(q_b, p_A)` (lower integral over `{p_A > 0}`) and
  `J(A, b)` (over the whole square) both equal `Qgeo.Jint A b` of `Qgeo/Torus.lean`.
* `qb_mem_Q`: every `q_b` is admissible.
* `pbar_pA`: `max p_A = max(2, 4A)` for `A ≥ 0`.
* `sym`: **Lemma `appK:sym`**: for `A > 0`, `min_{q̃ ∈ 𝒬} J(q̃, p_A) = min_b J(A, b)`, both minima
  attained.
* `bound_pos`: for `A > 0` and every `q̃ ∈ 𝒬`, `(p̄/π) J(q̃, p_A) ≥ 31/48`.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory
open scoped ENNReal

theorem Jint_nonneg (A b : ℝ) : 0 ≤ Qgeo.Jint A b := by
  unfold Qgeo.Jint
  exact integral_nonneg fun k => by unfold Qgeo.Jdens; positivity

/-- `J(A, b)` as a lower integral is the Bochner integral `Qgeo.Jint A b` (`A > 0`). -/
theorem JAb_eq {A : ℝ} (hA : 0 < A) (b : ℝ) : JAb A b = ENNReal.ofReal (Qgeo.Jint A b) := by
  rw [Qgeo.Jint, ofReal_integral_eq_lintegral_ofReal (Qgeo.J_integrable A b hA)
    (ae_of_all _ fun k => by unfold Qgeo.Jdens; positivity)]
  rfl

theorem pA_nonneg {A : ℝ} (hA : 0 < A) (x y : ℝ) : 0 ≤ pA A x y := by
  have h := Qgeo.pXY_ge hA (Real.neg_one_le_cos x) (Real.cos_le_one x) (Real.neg_one_le_cos y)
    (Real.cos_le_one y)
  have : pA A x y = Qgeo.pXY A (Real.cos x) (Real.cos y) := Qgeo.pA_eq A x y
  rw [this]
  have h1 : 0 ≤ min A 1 * ((1 - Real.cos x) + (1 - Real.cos y)) :=
    mul_nonneg (le_min hA.le zero_le_one) (by linarith [Real.cos_le_one x, Real.cos_le_one y])
  linarith

/-- For `A > 0`, `J(q_b, p_A) = J(A, b)`: the two integrals differ by a null set. -/
theorem J_qb_eq {A : ℝ} (hA : 0 < A) (b : ℝ) : J (qb b) (pA A) = JAb A b := by
  unfold J JAb
  have hB : MeasurableSet {k : ℝ × ℝ | 0 < pA A k.1 k.2} := by
    have hcont : Continuous fun k : ℝ × ℝ => pA A k.1 k.2 := by unfold pA; fun_prop
    exact measurableSet_lt measurable_const hcont.measurable
  rw [← lintegral_inter_add_sdiff _ square hB]
  have hnull : volume (square \ {k : ℝ × ℝ | 0 < pA A k.1 k.2}) = 0 := by
    apply measure_mono_null _ Qgeo.null_cos_one
    intro k hk
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hk
    by_contra hc
    exact Qgeo.pA_ne_zero hA hc (le_antisymm hk.2 (pA_nonneg hA k.1 k.2))
  rw [setLIntegral_measure_zero _ _ hnull, add_zero]

theorem qb_mem_Q (b : ℝ) : qb b ∈ Q := by
  refine ⟨(rangeOne_iff _).2 ⟨qbc b, qb_eq_T9 b⟩, by simp [qb], ?_, ?_⟩
  · rw [qb_eq_T9, dz_T9, T9_dX_zero, T9_dY_zero]
    simp only [qbc, Matrix.cons_val]
    push_cast
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [qb_eq_T9, dzb_T9, T9_dX_zero, T9_dY_zero]
    simp only [qbc, Matrix.cons_val]
    push_cast
    linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- `p_A ≤ max(2, 4A)`. -/
theorem pA_le_max (A x y : ℝ) : pA A x y ≤ max 2 (4 * A) := by
  set M := max 2 (4 * A)
  set a := 1 + Real.cos x
  set c := 1 + Real.cos y
  have ha0 : 0 ≤ a := by linarith [Real.neg_one_le_cos x]
  have ha2 : 0 ≤ 2 - a := by linarith [Real.cos_le_one x]
  have hc0 : 0 ≤ c := by linarith [Real.neg_one_le_cos y]
  have hc2 : 0 ≤ 2 - c := by linarith [Real.cos_le_one y]
  have hM4 : 0 ≤ M - 4 * A := by linarith [le_max_right 2 (4 * A)]
  have hM2 : 0 ≤ M - 2 := by linarith [le_max_left 2 (4 * A)]
  have key : M - pA A x y = ((M - 4 * A) * ((2 - a) * (2 - c)) + (M - 2) * (a * (2 - c))
      + (M - 2) * ((2 - a) * c) + M * (a * c)) / 4 := by
    simp only [pA, a, c]; ring
  have : 0 ≤ ((M - 4 * A) * ((2 - a) * (2 - c)) + (M - 2) * (a * (2 - c))
      + (M - 2) * ((2 - a) * c) + M * (a * c)) / 4 := by
    have : 0 ≤ M := by linarith
    positivity
  linarith

/-- `p̄ = max p_A = max(2, 4A)` (the paper uses it for `A ≥ 0`). -/
theorem pbar_pA (A : ℝ) : pbar (pA A) = max 2 (4 * A) := by
  unfold pbar
  apply IsGreatest.csSup_eq
  have hpi : (Real.pi, Real.pi) ∈ square := by
    simp only [square, Set.mem_prod, Set.mem_Icc]
    have := Real.pi_pos
    exact ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩
  have h0 : (Real.pi, (0 : ℝ)) ∈ square := by
    simp only [square, Set.mem_prod, Set.mem_Icc]
    have := Real.pi_pos
    exact ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · rcases le_total 2 (4 * A) with h | h
    · rw [max_eq_right h]
      exact ⟨(Real.pi, Real.pi), hpi, by simp [pA]; ring⟩
    · rw [max_eq_left h]
      exact ⟨(Real.pi, 0), h0, by simp [pA]; ring⟩
  · rintro _ ⟨k, -, rfl⟩
    exact pA_le_max A k.1 k.2

/-- `jt₂(A) > 0` for every `A > 0`. -/
theorem jt2_pos {A : ℝ} (hA : 0 < A) : 0 < Qgeo.jt2 A := by
  by_cases h : A = 1 / 2
  · subst h; rw [Qgeo.jt2_half]; norm_num
  · rw [(Qgeo.jt_eq_j hA h).2.2]; exact Qgeo.j2_pos hA h

/-- The minimiser of `b ↦ J(A, b)`. -/
def bstar (A : ℝ) : ℝ := -Qgeo.jt1 A / (2 * Qgeo.jt2 A)

theorem Jint_bstar_le {A : ℝ} (hA : 0 < A) (b : ℝ) : Qgeo.Jint A (bstar A) ≤ Qgeo.Jint A b := by
  rw [Qgeo.Jint_eq_jt hA, Qgeo.Jint_eq_jt hA]
  have h2 := jt2_pos hA
  have key : Qgeo.jt0 A + Qgeo.jt1 A * b + Qgeo.jt2 A * b ^ 2
      - (Qgeo.jt0 A + Qgeo.jt1 A * bstar A + Qgeo.jt2 A * bstar A ^ 2)
      = Qgeo.jt2 A * (b - bstar A) ^ 2 := by
    unfold bstar; field_simp; ring
  have : 0 ≤ Qgeo.jt2 A * (b - bstar A) ^ 2 := by positivity
  have hpi := Real.pi_pos
  nlinarith

/-- **Lemma `appK:sym`.** For `A > 0`, `min_{q̃ ∈ 𝒬} J(q̃, p_A) = min_{b ∈ ℝ} J(A, b)`: both sets
of values have the same least element, and it is finite. -/
theorem sym {A : ℝ} (hA : 0 < A) :
    ∃ m : ℝ≥0∞, m ≠ ⊤ ∧ IsLeast ((fun q => J q (pA A)) '' Q) m ∧ IsLeast (Set.range (JAb A)) m := by
  have hle : ∀ b, JAb A (bstar A) ≤ JAb A b := fun b => by
    rw [JAb_eq hA, JAb_eq hA]; exact ENNReal.ofReal_le_ofReal (Jint_bstar_le hA b)
  refine ⟨JAb A (bstar A), by rw [JAb_eq hA]; exact ENNReal.ofReal_ne_top,
    ⟨⟨qb (bstar A), qb_mem_Q _, J_qb_eq hA _⟩, ?_⟩, ⟨⟨bstar A, rfl⟩, ?_⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨b, hb, -⟩ := exists_qb_le A hq
    exact (hle b).trans ((J_qb_eq hA b).symm.le.trans hb)
  · rintro _ ⟨b, rfl⟩
    exact hle b

/-- **The reduced bound for `A > 0`.** For every `q̃ ∈ 𝒬`, `(p̄/π) J(q̃, p_A) ≥ 31/48`, with
`p̄ = max p_A` (uses `Qgeo.kappaInt_min`, the 31/48 inequality with `Φ` from the integral). -/
theorem bound_pos {A : ℝ} (hA : 0 < A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pA A) / Real.pi) * J q (pA A) := by
  obtain ⟨b, hb, -⟩ := exists_qb_le A hq
  rw [J_qb_eq hA, JAb_eq hA] at hb
  refine le_trans ?_ (by gcongr :
    ENNReal.ofReal (pbar (pA A) / Real.pi) * ENNReal.ofReal (Qgeo.Jint A b)
      ≤ ENNReal.ofReal (pbar (pA A) / Real.pi) * J q (pA A))
  rw [← ENNReal.ofReal_mul (by rw [pbar_pA A]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk := (Qgeo.kappaInt_min hA).1
  have hbdd : BddBelow (Set.range fun b' => Qgeo.Jint A b' / Real.pi) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b', rfl⟩
    exact div_nonneg (Jint_nonneg A b') Real.pi_pos.le
  have hΦ : Qgeo.PhiInt A ≤ Qgeo.Jint A b / Real.pi := by
    unfold Qgeo.PhiInt
    exact ciInf_le hbdd b
  unfold Qgeo.kappaInt at hk
  rw [pbar_pA A]
  have hm : 0 ≤ max 2 (4 * A) := le_trans (by norm_num) (le_max_left 2 (4 * A))
  calc (31 / 48 : ℝ) ≤ max 2 (4 * A) * Qgeo.PhiInt A := hk
    _ ≤ max 2 (4 * A) * (Qgeo.Jint A b / Real.pi) := mul_le_mul_of_nonneg_left hΦ hm
    _ = max 2 (4 * A) / Real.pi * Qgeo.Jint A b := by ring

end Qgeo.Sym
