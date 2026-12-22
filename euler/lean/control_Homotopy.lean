import Qgeo.EulerHomotopy

/-!
Wrong-statement controls for `EulerHomotopy.lean`, same proofs as the main statements. Each must fail.
-/

open Filter Topology Real

namespace EulerHomotopy

open EulerLocal

/-- CONTROL: `nrm2_pos` with the hypothesis `a ≠ -b` dropped (false for `b = -a`, `s = 1/2`). -/
lemma nrm2_pos_wrong (s a0 a1 a2 b0 b1 b2 : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) :
    0 < nrm2 s a0 a1 a2 b0 b1 b2 := by
  have h0 : 0 ≤ nrm2 s a0 a1 a2 b0 b1 b2 := by
    simp only [nrm2]
    positivity
  rcases h0.eq_or_lt with h | h
  · exfalso
    simp only [nrm2] at h
    have q0 : ((1 - s) * a0 + s * b0) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have q1 : ((1 - s) * a1 + s * b1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have q2 : ((1 - s) * a2 + s * b2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have c0 := (pow_eq_zero_iff two_ne_zero).1 q0
    have c1 := (pow_eq_zero_iff two_ne_zero).1 q1
    have c2 := (pow_eq_zero_iff two_ne_zero).1 q2
    have key : (1 - s) ^ 2 = s ^ 2 := by
      have e : (1 - s) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) = s ^ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
        linear_combination ((1 - s) * a0 - s * b0) * c0 + ((1 - s) * a1 - s * b1) * c1
          + ((1 - s) * a2 - s * b2) * c2
      rw [ha, hb] at e
      linarith
    have hs : s = 1 / 2 := by nlinarith
    subst hs
    exact hne ⟨by linarith, by linarith, by linarith⟩
  · exact h

/-- CONTROL: `lemmaL_null_homotopy` with the end of the homotopy claimed to be `-v` (false, since
`v` is a unit vector). -/
theorem null_end_wrong (P : Poly3) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hunit : ∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1)
    (hbot : ∀ p, SimpleBottom (eval P p.1 p.2) (n0 p) (n1 p) (n2 p) (μ p))
    (h0 : Tendsto n0 (cocompact (ℝ × ℝ)) (𝓝 v0)) (h1 : Tendsto n1 (cocompact (ℝ × ℝ)) (𝓝 v1))
    (h2 : Tendsto n2 (cocompact (ℝ × ℝ)) (𝓝 v2)) (p : ℝ × ℝ) :
    homC n0 (fun _ => v0) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2) (1, p) = -v0 ∧
    homC n1 (fun _ => v1) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2) (1, p) = -v1 ∧
    homC n2 (fun _ => v2) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2) (1, p) = -v2 := by
  have h := (lemmaL_null_homotopy P n0 n1 n2 μ v0 v1 v2 hc0 hc1 hc2 hunit hbot h0 h1 h2).2.2.2.2.2.1 p
  exact h

/-- CONTROL: `cor72_homotopy` with the end map `n(0, y)` in place of `n(π, y)` (first component;
false in general, e.g. for `H = [[-1, ε cos x, 0], [ε cos x, 1, 0], [0, 0, 1]]`). -/
theorem cor72_end_wrong (A B C : ℝ → Sym3) (n0 n1 n2 μ : ℝ × ℝ → ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hx0 : ∀ x y, n0 (x + 2 * π, y) = n0 (x, y)) (hx1 : ∀ x y, n1 (x + 2 * π, y) = n1 (x, y))
    (hx2 : ∀ x y, n2 (x + 2 * π, y) = n2 (x, y))
    (hy0 : ∀ x y, n0 (x, y + 2 * π) = n0 (x, y)) (hy1 : ∀ x y, n1 (x, y + 2 * π) = n1 (x, y))
    (hy2 : ∀ x y, n2 (x, y + 2 * π) = n2 (x, y))
    (hunit : ∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1)
    (hbot : ∀ x y, SimpleBottom (trig (A y) (B y) (C y) x) (n0 (x, y)) (n1 (x, y)) (n2 (x, y))
      (μ (x, y))) (p : ℝ × ℝ) :
    homC n0 (atPi n0) n0 n1 n2 (atPi n0) (atPi n1) (atPi n2) (1, p) = n0 (0, p.2) :=
  ((cor72_homotopy A B C n0 n1 n2 μ hc0 hc1 hc2 hx0 hx1 hx2 hy0 hy1 hy2 hunit hbot).2.2.2.2.2.1 p).1

end EulerHomotopy
