import Qgeo.EulerRouteA

/-!
Non vacuity for `EulerRouteA.lean`: the hypotheses of the main statements hold together for explicit
data. This rules out contradictory hypotheses and says nothing more.

* Lemmas 4.1 and 4.2: `P = e₁e₃ᵀ + e₃e₁ᵀ` (constant, in `𝒫₂`, not a multiple of `Q₀`), with
  `ϱ = σ = 1`: the coefficient hypotheses hold for every unit `u`.
* Lemma 4.3: `Q₀` itself satisfies `𝒰(Q₀) = 0`.
* Lemma 4.4: `M = I`, `m = e₃`, `s = e₁`, `n = e₁`, `μ = N = K = 1` (so `n ≠ m`).
-/

namespace EulerRouteA

open EulerLocal

/-- `e₁e₃ᵀ + e₃e₁ᵀ` as a constant element of `𝒫₂`. -/
def Pex : Poly3 := ⟨⟨0, 0, 1, 0, 0, 0⟩, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0⟩

lemma Pex_in3 : InP3 Pex := by
  unfold InP3
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma Pex_in : InP2 Pex := by
  unfold InP2
  exact ⟨Pex_in3, rfl, rfl, rfl, rfl⟩

lemma Pex_G (u0 u1 : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (i : ℕ) (hi : i ≤ 7) :
    Gc Pex u0 u1 i ^ 2 ≤ 36 := by
  have h0 : u0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u1]
  interval_cases i <;>
    simp only [Gc, ak, bk, dirS, aF, bF, qf, lineS, Pex, Z0] <;> nlinarith

lemma Pex_K (u0 u1 : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (i : ℕ) (hi : i ≤ 5) :
    Kc Pex u0 u1 i ^ 2 ≤ 36 := by
  have h1 : u1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u0]
  interval_cases i <;>
    simp only [Kc, ck, ek, dirS, cF, eF, bil, Mv0, Mv1, Mv2, lineS, Pex, Z0] <;> nlinarith

/-- Lemma 4.1 applies to `Pex` with `ϱ = 1`. -/
example (t u0 u1 : ℝ) (ht : |t| ≤ 1) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval Pex (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7510 * 1) ^ 2 * nsq w :=
  lemma41 Pex Pex_in 1 zero_le_one
    (fun u0 u1 hu i hi => by have := Pex_G u0 u1 hu i (by omega); nlinarith)
    (fun u0 u1 hu i hi => by have := Pex_K u0 u1 hu i (by omega); nlinarith) t u0 u1 ht hu w

/-- Lemma 4.2 applies to `Pex` with `σ = 1`. -/
example : (∀ w : V3, |qf (eval Pex 0 0) w.x w.y w.z| ≤ 6000 * 1 * nsq w) ∧
    (∀ w : V3, nsq (mv (eval Pex 0 0) w) ≤ (6000 * 1) ^ 2 * nsq w) :=
  lemma42 Pex Pex_in3 1 zero_le_one
    (fun u0 u1 hu i hi => by have := Pex_G u0 u1 hu i hi; nlinarith)

/-- `Pex` is not a multiple of `Q₀`. -/
example : ¬ ∃ κ : ℝ, Pex = kQ0 κ := by
  rintro ⟨κ, h⟩
  have := congrArg (fun P : Poly3 => P.c0.a02) h
  simp [Pex, kQ0, Z0] at this

/-- `𝒰(Q₀) = 0` (the converse half of Lemma 4.3). -/
example : UZero (kQ0 1) := (lemma43_kernel (kQ0 1) ⟨rfl, rfl, rfl, rfl⟩).2 ⟨1, rfl⟩

/-- `I` as a `Sym3`. -/
def Id3 : Sym3 := ⟨1, 0, 0, 1, 0, 1⟩

/-- Lemma 4.4 (i) and (ii), abstract forms, for `M = I`, `m = e₃`, `s = e₁`, `n = e₁`. -/
example : (1 : ℝ) ^ 2 ≤ 1 ^ 2 ∧ nsq (Rv Id3 ⟨0, 0, 1⟩) ≤ (2 * 1) ^ 2 * nsq (vsub ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) :=
  lemma44_i_abs Id3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ 1 1 (by simp [nsq, dot]) (by simp [nsq, dot])
    (by ext <;> simp [mv, smul, Id3, Mv0, Mv1, Mv2])
    (fun w => by simp only [nsq, dot, mv, Id3, Mv0, Mv1, Mv2]; nlinarith)

example : dot ⟨1, 0, 0⟩ (mv Id3 ⟨0, 0, 1⟩) ^ 2 ≤ (2 * 1) ^ 2 * nsq (vsub ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) :=
  lemma44_ii_abs Id3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ 1 1 (by simp [nsq, dot]) (by simp [nsq, dot])
    (by simp [dot]) (by simp [nsq, dot]) (by ext <;> simp [mv, smul, Id3, Mv0, Mv1, Mv2])
    (fun w => by
      simp only [nsq, dot, mv, projMS, Id3, Mv0, Mv1, Mv2]
      nlinarith [sq_nonneg w.y])

end EulerRouteA
