import Qgeo.EulerDeg4

/-!
Wrong-statement controls for `EulerDeg4.lean`, same proofs as the main statements. Each must fail.
-/

open Filter Topology

namespace EulerDeg4

open EulerLocal

/-- The eigenvalue with the square dropped: `-(1 + |z|²)` instead of `-(1 + |z|²)²`. -/
def muWrong (p : ℝ × ℝ) : ℝ := -(1 + p.1 ^ 2 + p.2 ^ 2)

/-- CONTROL: `wrap_simple` with the eigenvalue `muWrong`. -/
lemma wrap_simple_wrong (p : ℝ × ℝ) : SimpleBottom (wrapM p) (m0 p) (m1 p) (m2 p) (muWrong p) := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + p.1 ^ 2 + p.2 ^ 2) * w = 1 ∧ (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ = w :=
    ⟨_, mul_inv_cancel₀ (den_pos p).ne', rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [wrapM, m0, m1, m2, muWrong, div_eq_mul_inv, hwd]
    ring
  · simp only [wrapM, m0, m1, m2, muWrong, div_eq_mul_inv, hwd]
    ring
  · simp only [wrapM, m0, m1, m2, muWrong, div_eq_mul_inv, hwd]
    ring
  · intro u0 u1 u2 hperp hne
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    simp only [m0, m1, m2, div_eq_mul_inv, hwd] at hperp
    have hh : u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1) = 0 := by
      have : w * (u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1)) = 0 := by
        linear_combination hperp
      exact (mul_eq_zero.1 this).resolve_left hw0
    have hq : qf (wrapM p) u0 u1 u2
        = -(u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1)) ^ 2 := by
      simp only [qf, wrapM]
      ring
    have hu : 0 < u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
      by_contra hc
      push Not at hc
      have a0 : u0 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      have a1 : u1 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      have a2 : u2 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      exact hne ⟨(pow_eq_zero_iff two_ne_zero).1 a0, (pow_eq_zero_iff two_ne_zero).1 a1,
        (pow_eq_zero_iff two_ne_zero).1 a2⟩
    rw [hq, hh]
    simp only [muWrong]
    have hd := den_pos p
    have : 0 < (1 + p.1 ^ 2 + p.2 ^ 2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := mul_pos hd hu
    nlinarith

/-- CONTROL: `degree4_fails` with the limit `-e₃` in place of `e₃` (then the conclusion of
Lemma L holds for `m`, since `m ≠ e₃` at every finite point). -/
theorem degree4_fails_wrong : ¬ LemmaLConc m0 m1 m2 0 0 (-1) := by
  intro h
  apply h (0, 0)
  simp only [m0, m1, m2]
  norm_num

/-- `P4` with the coefficient of `X²` in the `(1,1)` entry changed from `-4` to `4`. -/
def P4w : Poly4 :=
  ⟨⟨0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0⟩, ⟨4, 0, 0, 0, 0, 2⟩,
   ⟨0, -4, 0, 0, 0, 0⟩, ⟨0, 0, 0, -4, 0, 2⟩, ⟨0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0⟩,
   ⟨0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, -1⟩, Z0, ⟨0, 0, 0, 0, 0, -2⟩, Z0,
   ⟨0, 0, 0, 0, 0, -1⟩⟩

/-- CONTROL: `wrap_eq_eval4` with one wrong coefficient (`P4w`). The statement is then false. -/
theorem wrap_eq_eval4_wrong : (fun p : ℝ × ℝ => eval4 P4w p.1 p.2) = wrapM := by
  funext p
  apply Sym3.ext' <;> simp only [eval4, ev4, P4w, wrapM, Z0] <;> ring

end EulerDeg4
