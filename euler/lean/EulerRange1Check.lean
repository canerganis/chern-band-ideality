import Qgeo.EulerRange1

/-!
Non vacuity of `range1_antipode_all`: the constant `H = diag(1, 2, 0)` with `n = e₃`, `μ = 0`
meets every hypothesis. This rules out contradictory hypotheses and says nothing more.
-/

open Filter Topology Real

namespace EulerLocal

lemma bottom_trig_D0 (x : ℝ) : SimpleBottom (trig D0 Z0 Z0 x) 0 0 1 0 := by
  refine ⟨⟨by simp [trig, D0, Z0], by simp [trig, D0, Z0], by simp [trig, D0, Z0]⟩, ?_⟩
  intro u0 u1 u2 h hne
  have hu2 : u2 = 0 := by linarith
  subst hu2
  have h01 : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ⟨hc.1, hc.2, rfl⟩
  simp only [qf, trig, D0, Z0]
  rcases h01 with h0 | h1
  · nlinarith [mul_self_pos.2 h0, mul_self_nonneg u1]
  · nlinarith [mul_self_pos.2 h1, mul_self_nonneg u0]

example : ∀ x : ℝ, ¬ ((fun _ : ℝ => (0 : ℝ)) x = -(fun _ : ℝ => (0 : ℝ)) π ∧
    (fun _ : ℝ => (0 : ℝ)) x = -(fun _ : ℝ => (0 : ℝ)) π ∧
    (fun _ : ℝ => (1 : ℝ)) x = -(fun _ : ℝ => (1 : ℝ)) π) :=
  range1_antipode_all D0 Z0 Z0 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    continuous_const continuous_const continuous_const
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by norm_num) bottom_trig_D0

end EulerLocal
