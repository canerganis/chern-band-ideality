import Qgeo.PartA
import Qgeo.Checker

/-!
# The integral family `I m t = ∫₀¹ s^(2m) / (1 + t s²) ds`

`L = I 0` and `L₃ = I 3`. For `t > -1`:

* `I_step`: `I m t = 1/(2m+1) - t I (m+1) t`;
* `I_ser`: `I m t = ser t m N + (-t)ᴺ I (m+N) t` (`ser` is the computable partial sum);
* a priori bounds, and `I m` is antitone in `t`.
-/

noncomputable section

namespace Qgeo

open intervalIntegral

def I (m : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ (2 * m) / (1 + t * s ^ 2)

theorem L_eq_I (t : ℝ) : L t = I 0 t := by
  unfold L I; simp

theorem L3_eq_I (t : ℝ) : L3 t = I 3 t := by
  unfold L3 I; norm_num

theorem I_integrable (m : ℕ) {t : ℝ} (ht : -1 < t) :
    IntervalIntegrable (fun s : ℝ => s ^ (2 * m) / (1 + t * s ^ 2)) MeasureTheory.volume 0 1 := by
  have h : ContinuousOn (fun s : ℝ => s ^ (2 * m) / (1 + t * s ^ 2)) (Set.uIcc 0 1) :=
    ContinuousOn.div (continuous_pow _).continuousOn
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
      (fun s hs => (one_add_pos ht hs).ne')
  exact h.intervalIntegrable

theorem integral_pow_even (m : ℕ) : ∫ s in (0 : ℝ)..1, s ^ (2 * m) = 1 / (2 * (m : ℝ) + 1) := by
  rw [integral_pow]; push_cast; norm_num

theorem I_step (m : ℕ) {t : ℝ} (ht : -1 < t) :
    I m t = 1 / (2 * (m : ℝ) + 1) - t * I (m + 1) t := by
  have hcongr : Set.EqOn (fun s : ℝ => s ^ (2 * m) / (1 + t * s ^ 2))
      (fun s => s ^ (2 * m) - t * (s ^ (2 * (m + 1)) / (1 + t * s ^ 2))) (Set.uIcc 0 1) := by
    intro s hs
    have := (one_add_pos ht hs).ne'
    simp only
    field_simp
    ring
  unfold I
  rw [integral_congr hcongr, integral_sub ((continuous_pow _).intervalIntegrable _ _)
    ((I_integrable (m + 1) ht).const_mul _), integral_const_mul, integral_pow_even]

/-- The partial sum identity. -/
theorem I_ser (q : ℚ) {t : ℝ} (hq : (q : ℝ) = t) (ht : -1 < t) :
    ∀ N m, I m t = (ser q m N : ℝ) + (-t) ^ N * I (m + N) t := by
  intro N
  induction N with
  | zero => intro m; simp [ser]
  | succ N ih =>
    intro m
    rw [I_step m ht, ih (m + 1), ser]
    push_cast
    rw [hq, show m + 1 + N = m + (N + 1) by ring]
    ring

theorem I_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ I m t := by
  unfold I
  apply integral_nonneg zero_le_one
  intro s hs
  have : 0 < 1 + t * s ^ 2 := by positivity
  exact div_nonneg (pow_nonneg hs.1 _) this.le

theorem I_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : I m t ≤ 1 / (2 * (m : ℝ) + 1) := by
  rw [← integral_pow_even]
  unfold I
  apply integral_mono_on zero_le_one (I_integrable m (by linarith))
    ((continuous_pow _).intervalIntegrable _ _)
  intro s hs
  have hpos : 0 < 1 + t * s ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have h0 : 0 ≤ s ^ (2 * m) := pow_nonneg hs.1 _
  nlinarith [mul_nonneg h0 (mul_nonneg ht (sq_nonneg s))]

theorem I_neg_ge (m : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    1 / (2 * (m : ℝ) + 1) ≤ I m (-τ) := by
  rw [← integral_pow_even]
  unfold I
  apply integral_mono_on zero_le_one ((continuous_pow _).intervalIntegrable _ _)
    (I_integrable m (by linarith))
  intro s hs
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hpos : 0 < 1 + -τ * s ^ 2 := by nlinarith [sq_nonneg s]
  rw [le_div_iff₀ hpos]
  have hp : 0 ≤ s ^ (2 * m) := pow_nonneg hs.1 _
  nlinarith [mul_nonneg hp (mul_nonneg h0 (sq_nonneg s))]

theorem I_neg_le (m : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    I m (-τ) ≤ 1 / ((1 - τ) * (2 * (m : ℝ) + 1)) := by
  have hτ : 0 < 1 - τ := by linarith
  have e : 1 / ((1 - τ) * (2 * (m : ℝ) + 1)) = (1 / (1 - τ)) * (1 / (2 * (m : ℝ) + 1)) := by
    field_simp
  rw [e, ← integral_pow_even, ← integral_const_mul]
  unfold I
  apply integral_mono_on zero_le_one (I_integrable m (by linarith))
    (((continuous_pow _).intervalIntegrable _ _).const_mul _)
  intro s hs
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hpos : 0 < 1 + -τ * s ^ 2 := by nlinarith [sq_nonneg s]
  have hp : 0 ≤ s ^ (2 * m) := pow_nonneg hs.1 _
  rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hτ]
  nlinarith [mul_nonneg hp (mul_nonneg h0 (sub_nonneg.mpr hs2))]

theorem I_anti (m : ℕ) {t₁ t₂ : ℝ} (h1 : -1 < t₁) (h12 : t₁ ≤ t₂) : I m t₂ ≤ I m t₁ := by
  unfold I
  apply integral_mono_on zero_le_one (I_integrable m (by linarith)) (I_integrable m h1)
  intro s hs
  have hs' : s ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact hs
  have p1 := one_add_pos h1 hs'
  have p2 := one_add_pos (show -1 < t₂ by linarith) hs'
  have hp : 0 ≤ s ^ (2 * m) := pow_nonneg hs.1 _
  rw [div_le_div_iff₀ p2 p1]
  nlinarith [mul_nonneg hp (mul_nonneg (sub_nonneg.mpr h12) (sq_nonneg s))]

end Qgeo
