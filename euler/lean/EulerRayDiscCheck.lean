import Qgeo.EulerRayDisc

/-!
Checks for `EulerRayDisc.rayMean_eq_disc` (E_proof 2.4).

* `rayMean_one`: the ray coordinate mean of the constant `1` is `1` (a real computation through
  `EulerMomentTrig.moment 0`, not the zero convention).
* `disc_area`: `rayMean_eq_disc` at `F = 1` gives `∫_{|z|<1} 1 dz = π`, so the normalisation
  `dz/π` is the right one.
* `rayMean_eq_disc_2pi_false`: the same statement with `1/(2π)` in place of `1/π` is false.
-/

open scoped Real
open MeasureTheory EulerMomentTrig EulerRayDisc

namespace EulerRayDiscCheck

theorem rayMean_one : rayMean (fun _ _ => (1 : ℝ)) = 1 := by
  unfold rayMean
  have h0 : ∫ t in (-1 : ℝ)..1, (1 : ℝ) * |t| = 1 := by
    have h := moment 0
    simp only [pow_zero, Nat.zero_mod, ite_true, Nat.cast_zero, zero_add] at h
    rw [h]
    norm_num
  show (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ∫ t in (-1 : ℝ)..1, (1 : ℝ) * |t| = 1
  rw [h0, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

theorem disc_area : ∫ _z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, (1 : ℝ) = π := by
  have h := rayMean_eq_disc (F := fun _ => (1 : ℝ)) continuous_const
  rw [rayMean_one] at h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp at h
  linarith

theorem rayMean_eq_disc_2pi_false :
    ¬ ∀ F : ℝ × ℝ → ℝ, Continuous F →
      rayMean (fun θ t => F (t * Real.cos θ, t * Real.sin θ))
        = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, F z := by
  intro h
  have h1 := h (fun _ => 1) continuous_const
  have h2 := rayMean_eq_disc (F := fun _ => (1 : ℝ)) continuous_const
  rw [rayMean_one] at h1 h2
  have hpi := Real.pi_pos
  rw [disc_area] at h1 h2
  field_simp at h1
  linarith

end EulerRayDiscCheck

#print axioms EulerRayDiscCheck.rayMean_one
#print axioms EulerRayDiscCheck.disc_area
#print axioms EulerRayDiscCheck.rayMean_eq_disc_2pi_false
