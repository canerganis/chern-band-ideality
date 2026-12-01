import Qgeo.SymA0
import Qgeo.Cubic

/-!
# Lemma `appK:sym`, Lemma `appK:cubic`, the `A = 0` value and the reduced range one bound

Definitions: `Qgeo/SymDefs.lean` only (with `Qgeo.Jint`, `Qgeo.kappaInt` of `Qgeo/Torus.lean`
used inside the proofs, never in the statements below).

* `Qgeo.Sym.sym`: Lemma `appK:sym`.
* `Qgeo.Sym.exists_qb_le`: its core, for every real `A` (including `A = 0`).
* `Qgeo.Sym.cubic`: Lemma `appK:cubic`.
* `Qgeo.Sym.J_A0`: `J(q_{1/2}, p⁽⁰⁾) = π/2`.
* `Qgeo.Sym.reduced_bound`: `(p̄/π) J(q̃, p_A) ≥ 31/48` for `A > 0` and every `q̃ ∈ 𝒬`; for `A = 0`
  under the conclusion `∇q̃(π, π) = 0` of Steps 1 and 2 of Lemma `appK:A0`.
* `Qgeo.Sym.reduced_bound_normal`: the same for every normal form `p ≥ 0` (with cubic terms).

Without the hypothesis at `A = 0` the bound is false: numerically
`J(q_b, p⁽⁰⁾)/π = 1/3 - 2b/3 + 2b²`, so `q_{1/6}` gives `(2/π) J = 5/9 < 31/48`. This agrees with the
paper (Section `appK:sec:A0`: "(appK:31) alone is not enough"), it is not a gap in it.
-/

noncomputable section

namespace Qgeo.Sym

open Real

/-- **The reduced range one bound** for the profiles `p_A`, `A ≥ 0`. -/
theorem reduced_bound {A : ℝ} (hA : 0 ≤ A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h0 : A = 0 → deriv (fun s => q s π) π = 0 ∧ deriv (fun s => q π s) π = 0) :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pA A) / π) * J q (pA A) := by
  rcases hA.lt_or_eq with h | h
  · exact bound_pos h hq
  · subst h
    obtain ⟨hx, hy⟩ := h0 rfl
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) (bound_A0 hq hx hy)

theorem two_le_pbar_pN (A s₁ s₂ : ℝ) : 2 ≤ pbar (pN A s₁ s₂) := by
  unfold pbar
  have hK : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous fun k : ℝ × ℝ => pN A s₁ s₂ k.1 k.2 := continuous_pN A s₁ s₂
  have hmem : (π, (0 : ℝ)) ∈ square := by
    simp only [square, Set.mem_prod, Set.mem_Icc]
    have := pi_pos
    exact ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩
  have hv : pN A s₁ s₂ π 0 = 2 := by simp [pN, pA]; ring
  rw [← hv]
  exact le_csSup (hK.bddAbove_image hc.continuousOn) ⟨_, hmem, rfl⟩

/-- **The reduced range one bound for every normal form** `p = pN A s₁ s₂ ≥ 0`. If
`(s₁, s₂) ≠ 0`, `J = ∞` (Lemma `appK:cubic`); otherwise `p = p_A` with `A ≥ 0`
(from `p(π, π) = 4A`), and `reduced_bound` applies. -/
theorem reduced_bound_normal {A s₁ s₂ : ℝ} (hp : ∀ x y, 0 ≤ pN A s₁ s₂ x y)
    {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h0 : A = 0 → (s₁, s₂) = (0, 0) →
      deriv (fun s => q s π) π = 0 ∧ deriv (fun s => q π s) π = 0) :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pN A s₁ s₂) / π) * J q (pN A s₁ s₂) := by
  by_cases hs : (s₁, s₂) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    have hA : 0 ≤ A := by
      have h := hp π π
      simp [pN, pA] at h
      nlinarith
    rw [pN_zero]
    exact reduced_bound hA hq fun hA0 => h0 hA0 rfl
  · rw [cubic hs hq, ENNReal.mul_top]
    · exact le_top
    · have := two_le_pbar_pN A s₁ s₂
      have : 0 < pbar (pN A s₁ s₂) / π := div_pos (by linarith) pi_pos
      simpa using this

end Qgeo.Sym

#print axioms Qgeo.Sym.rangeOne_iff
#print axioms Qgeo.Sym.exists_qb_le
#print axioms Qgeo.Sym.qb_mem_Q
#print axioms Qgeo.Sym.sym
#print axioms Qgeo.Sym.bound_pos
#print axioms Qgeo.Sym.pbar_pA
#print axioms Qgeo.Sym.J_A0
#print axioms Qgeo.Sym.bound_A0
#print axioms Qgeo.Sym.cubic
#print axioms Qgeo.Sym.reduced_bound
#print axioms Qgeo.Sym.reduced_bound_normal
