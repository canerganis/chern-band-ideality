import Qgeo.EulerPlane

/-!
Non vacuity of `lemmaL_plane`: the constant polynomial `diag(1, 2, 0)` with `n = e₃`, `μ = 0`,
limit `e₃` meets every hypothesis. This rules out contradictory hypotheses and says nothing more.
-/

open Filter Topology Real

namespace EulerLocal

/-- The constant polynomial `diag(1, 2, 0)`. -/
def PD0 : Poly3 := ⟨D0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0⟩

lemma bottom_PD0 (X Y : ℝ) : SimpleBottom (eval PD0 X Y) 0 0 1 0 := by
  refine ⟨⟨by simp [eval, ev, PD0, D0, Z0], by simp [eval, ev, PD0, D0, Z0],
    by simp [eval, ev, PD0, D0, Z0]⟩, ?_⟩
  intro u0 u1 u2 h hne
  have hu2 : u2 = 0 := by linarith
  subst hu2
  have h01 : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ⟨hc.1, hc.2, rfl⟩
  simp only [qf, eval, ev, PD0, D0, Z0]
  rcases h01 with h0 | h1
  · nlinarith [mul_self_pos.2 h0, mul_self_nonneg u1]
  · nlinarith [mul_self_pos.2 h1, mul_self_nonneg u0]

example : ∀ p : ℝ × ℝ, ¬ ((fun _ : ℝ × ℝ => (0 : ℝ)) p = -0 ∧
    (fun _ : ℝ × ℝ => (0 : ℝ)) p = -0 ∧ (fun _ : ℝ × ℝ => (1 : ℝ)) p = -1) :=
  lemmaL_plane PD0 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 0 1
    continuous_const continuous_const continuous_const (fun _ => by norm_num)
    (fun p => bottom_PD0 p.1 p.2) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds

end EulerLocal
