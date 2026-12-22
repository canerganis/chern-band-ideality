import Qgeo.EulerHomotopy

/-!
Non vacuity for `EulerHomotopy.lean`: the hypotheses of `cor72_homotopy` hold for the constant
`H = diag(1, 2, 0)` (`A = diag(1, 2, 0)`, `B = C = 0`) with `n = e₃`, and those of
`lemmaL_null_homotopy` for the constant polynomial `diag(1, 2, 0)` with `n = e₃`, limit `e₃`. This
rules out contradictory hypotheses and says nothing more.
-/

open Filter Topology Real

namespace EulerHomotopy

open EulerLocal

lemma bottom_trig_D0' (x : ℝ) : SimpleBottom (trig D0 Z0 Z0 x) 0 0 1 0 := by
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

/-- The constant polynomial `diag(1, 2, 0)`. -/
def PD0' : Poly3 := ⟨D0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0⟩

lemma bottom_PD0' (X Y : ℝ) : SimpleBottom (eval PD0' X Y) 0 0 1 0 := by
  refine ⟨⟨by simp [eval, ev, PD0', D0, Z0], by simp [eval, ev, PD0', D0, Z0],
    by simp [eval, ev, PD0', D0, Z0]⟩, ?_⟩
  intro u0 u1 u2 h hne
  have hu2 : u2 = 0 := by linarith
  subst hu2
  have h01 : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ⟨hc.1, hc.2, rfl⟩
  simp only [qf, eval, ev, PD0', D0, Z0]
  rcases h01 with h0 | h1
  · nlinarith [mul_self_pos.2 h0, mul_self_nonneg u1]
  · nlinarith [mul_self_pos.2 h1, mul_self_nonneg u0]

example : True := by
  have := cor72_homotopy (fun _ => D0) (fun _ => Z0) (fun _ => Z0) (fun _ => 0) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) continuous_const continuous_const continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => by norm_num) (fun x _ => bottom_trig_D0' x)
  trivial

example : True := by
  have := lemmaL_null_homotopy PD0' (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 0 1
    continuous_const continuous_const continuous_const (fun _ => by norm_num)
    (fun p => bottom_PD0' p.1 p.2) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  trivial

/-- The hypothesis `a ≠ -b` of `nrm2_pos` cannot be dropped: `a = e₁`, `b = -e₁`, `s = 1/2`. -/
example : ¬ ∀ s a0 a1 a2 b0 b1 b2 : ℝ, 0 ≤ s → s ≤ 1 → a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1 →
    b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 → 0 < nrm2 s a0 a1 a2 b0 b1 b2 := by
  intro h
  have := h (1 / 2) 1 0 0 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [nrm2] at this
  norm_num at this

end EulerHomotopy
