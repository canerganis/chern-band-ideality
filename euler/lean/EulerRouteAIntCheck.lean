import Qgeo.EulerRouteAInt
import Qgeo.EulerRayDiscNorms

/-!
Non vacuity and the zero convention checks for `EulerMomentTrig.lean` and `EulerRouteAInt.lean`.

* `Pex = e₁e₃ᵀ + e₃e₁ᵀ` (redefined here: `EulerRouteACheck.lean` is not a module) is in `𝒫₂`, and
  Lemmas 4.1 and 4.2 end to end apply to it.
* `rho2_Pex_pos`, `sigma2_Pex_pos`: `ϱ²(Pex) > 0`, `σ²(Pex) > 0`. So `ϱ`, `σ` are not the junk value
  `0` of a non integrable function here (the lower bound comes from `hG_of_rho`, `hG_of_sigma`).
* `rho_Q0`: `ϱ(Q₀) = 0`, consistent with `lemma43_kernel` (`𝒰(Q₀) = 0`).
* Lemma 4.4 integrated: the hypotheses hold together for `M = I`, `n = e₁`, `N = U = 1`.
* Statements proved false, used by the controls: the moment formula and the identity
  `∫ q² |t| = qᵀGq` with the weight `|t|` dropped; `G² ≤ 15 S²`, `G² ≤ 15 |R|²`, `K² ≤ 3 |R|²`.
  (T) with `2q` is proved false in `EulerMomentTrig.T_2q_false`; its classical form with `2q` in
  `T_classical_2q_false`; `ϱ² = (1/2π) ∫_{B₁} |R(P)|²` in `rho2_eq_disc_2pi_false`.
-/

open scoped Real
open EulerLocal EulerRouteA EulerMomentTrig EulerRouteAInt

namespace EulerRouteAIntCheck

/-- `e₁e₃ᵀ + e₃e₁ᵀ` as a constant element of `𝒫₂` (same as `Pex` of `EulerRouteACheck.lean`). -/
def Pex : Poly3 := ⟨⟨0, 0, 1, 0, 0, 0⟩, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0, Z0⟩

lemma Pex_in3 : InP3 Pex := by
  unfold InP3
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma Pex_in : InP2 Pex := by
  unfold InP2
  exact ⟨Pex_in3, rfl, rfl, rfl, rfl⟩

/-- Lemma 4.1 end to end applies to `Pex`. -/
example (t u0 u1 : ℝ) (ht : |t| ≤ 1) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval Pex (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7510 * rho Pex) ^ 2 * nsq w :=
  lemma41_int Pex Pex_in t u0 u1 ht hu w

/-- Lemma 4.2 end to end applies to `Pex`. -/
example : (∀ w : V3, |qf (eval Pex 0 0) w.x w.y w.z| ≤ 6000 * sigma Pex * nsq w) ∧
    (∀ w : V3, nsq (mv (eval Pex 0 0) w) ≤ (6000 * sigma Pex) ^ 2 * nsq w) :=
  lemma42_int Pex Pex_in3

lemma Pex_G0 : Gc Pex 1 0 0 = 1 := by
  simp [Gc, bk, bF, dirS, Pex]

/-- `ϱ²(Pex) > 0`. -/
theorem rho2_Pex_pos : 0 < rho2 Pex := by
  have h := hG_of_rho Pex Pex_in 1 0 (by norm_num) 0 (by norm_num)
  rw [Pex_G0] at h
  rw [rho_sq]
  nlinarith [sq_nonneg (rho Pex)]

/-- `σ²(Pex) > 0`. -/
theorem sigma2_Pex_pos : 0 < sigma2 Pex := by
  have h := hG_of_sigma Pex Pex_in3 1 0 (by norm_num) 0 (by norm_num)
  rw [Pex_G0] at h
  rw [sigma_sq]
  nlinarith [sq_nonneg (sigma Pex)]

/-- `ϱ(Q₀) = 0`: the integrand `|R(Q₀)|²` vanishes on `|t| ≤ 1` (because `𝒰(Q₀) = 0`,
`lemma43_kernel`, and `m ∈ span(u, e₃)`). -/
theorem rho_Q0 : rho (kQ0 1) = 0 := by
  have hUZ : UZero (kQ0 1) := (lemma43_kernel (kQ0 1) ⟨rfl, rfl, rfl, rfl⟩).2 ⟨1, rfl⟩
  have hz : ∀ θ t : ℝ, |t| ≤ 1 → Rsq (kQ0 1) θ t = 0 := by
    intro θ t ht
    have hu := Real.cos_sq_add_sin_sq θ
    obtain ⟨hmm, -, -, hms, -, -⟩ := frame (Real.cos θ) (Real.sin θ) t hu
    have h1 : dot (mF (Real.cos θ) (Real.sin θ) t) (mF (Real.cos θ) (Real.sin θ) t) = 1 := hmm
    have h2 : dot (sF (Real.cos θ) (Real.sin θ) t) (mF (Real.cos θ) (Real.sin θ) t) = 0 := by
      simp only [dot] at hms ⊢
      linarith
    have hm : piU (Real.cos θ) (Real.sin θ) (mF (Real.cos θ) (Real.sin θ) t)
        = mF (Real.cos θ) (Real.sin θ) t := by
      rw [← projMS_eq_piU _ _ t hu]
      ext <;> simp only [projMS, h1, h2] <;> ring
    have h0 : mv (eval (kQ0 1) (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)
        = ⟨0, 0, 0⟩ := by
      rw [← hm]
      exact hUZ t _ _ ht hu _
    unfold Rsq
    rw [Rv, h0]
    simp [nsq, dot, vsub, smul]
  have hin : ∀ θ : ℝ, ∫ t in (-1 : ℝ)..1, Rsq (kQ0 1) θ t * |t| = 0 := by
    intro θ
    have e : ∫ t in (-1 : ℝ)..1, Rsq (kQ0 1) θ t * |t| = ∫ t in (-1 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (by norm_num)] at ht
      show Rsq (kQ0 1) θ t * |t| = 0
      rw [hz θ t (abs_le.2 ⟨ht.1, ht.2⟩), zero_mul]
    rw [e, intervalIntegral.integral_zero]
  have h2 : rho2 (kQ0 1) = 0 := by
    unfold rho2 rayMean
    simp_rw [hin]
    simp
  rw [rho, h2, Real.sqrt_zero]

/-! ### Lemma 4.4 integrated: hypotheses hold together -/

/-- `I` as a `Sym3`. -/
def Id3 : Sym3 := ⟨1, 0, 0, 1, 0, 1⟩

lemma cs_const (A : Sym3) : CS (fun _ : ℝ × ℝ => A) :=
  ⟨continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const⟩

lemma cv_const (a : V3) : CV (fun _ : ℝ × ℝ => a) :=
  ⟨continuous_const, continuous_const, continuous_const⟩

example : Real.sqrt (rayMean (RsqF (fun _ => Id3))) ≤ 2 * 1 * Real.sqrt (rayMean (DsqF (fun _ => ⟨1, 0, 0⟩))) :=
  lemma44_i_int_sqrt (fun _ => Id3) (fun _ => ⟨1, 0, 0⟩) (fun _ => 1) 1 zero_le_one
    (cs_const _) (cv_const _) (fun _ _ => by simp [nsq, dot])
    (fun _ _ => by ext <;> simp [mv, smul, Id3, Mv0, Mv1, Mv2])
    (fun _ _ w => by simp only [nsq, dot, mv, Id3, Mv0, Mv1, Mv2]; nlinarith)

example : Real.sqrt (rayMean (SsqF (fun _ => Id3))) ≤ 2 * 1 * Real.sqrt (rayMean (DsqF (fun _ => ⟨1, 0, 0⟩))) :=
  lemma44_ii_int_sqrt (fun _ => Id3) (fun _ => ⟨1, 0, 0⟩) (fun _ => 1) 1 zero_le_one
    (cs_const _) (cv_const _) (fun _ _ => by simp [nsq, dot])
    (fun _ _ => by ext <;> simp [mv, smul, Id3, Mv0, Mv1, Mv2])
    (fun t u0 u1 _ hu w => by
      simp only [nsq, dot, mv, piU, Id3, Mv0, Mv1, Mv2]
      nlinarith [sq_nonneg (u0 * w.y - u1 * w.x), sq_nonneg (u0 * w.x + u1 * w.y)])

/-! ### Statements proved false (for the controls) -/

/-- The moment formula with the weight `|t|` dropped is false (`k = 0`: `∫_{-1}^{1} 1 = 2 ≠ 1`). -/
theorem moment_noweight_false :
    ¬ ∀ k : ℕ, ∫ t in (-1 : ℝ)..1, t ^ k = if k % 2 = 0 then 2 / ((k : ℝ) + 2) else 0 := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- `∫ q² dt = qᵀ G_n q` (weight `|t|` dropped) is false (`n = 0`, `q = 1`). -/
theorem integral_sq_poly_noweight_false :
    ¬ ∀ (n : ℕ) (q : ℕ → ℝ), ∫ t in (-1 : ℝ)..1, (∑ i ∈ Finset.range (n + 1), q i * t ^ i) ^ 2
      = EulerGram.gramForm n q := by
  intro h
  have h0 := h 0 (fun _ => 1)
  simp [EulerGram.gramForm, EulerGram.gramEntry] at h0

/-- `G² ≤ 15 S²` is false: `M = e₁e₃ᵀ + e₃e₁ᵀ`, `u = (1, 0)`, `t = 1` give `G² = 16`, `S² = 1`. -/
theorem ptG_S_15_false : ¬ ∀ (M : Sym3) (u0 u1 t : ℝ), |t| ≤ 1 →
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 15 * dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 := by
  intro h
  have h1 := h ⟨0, 0, 1, 0, 0, 0⟩ 1 0 1 (by norm_num)
  simp only [dot, sF, mF, mv, Mv0, Mv1, Mv2] at h1
  norm_num at h1

/-- `G² ≤ 15 |R|²` is false (same data, `|R|² = 1`). -/
theorem ptG_R_15_false : ¬ ∀ (M : Sym3) (u0 u1 t : ℝ), u0 ^ 2 + u1 ^ 2 = 1 → |t| ≤ 1 →
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 15 * nsq (Rv M (mF u0 u1 t)) := by
  intro h
  have h1 := h ⟨0, 0, 1, 0, 0, 0⟩ 1 0 1 (by norm_num) (by norm_num)
  simp only [dot, nsq, Rv, vsub, smul, sF, mF, mv, Mv0, Mv1, Mv2] at h1
  norm_num at h1

/-- `K² ≤ 3 |R|²` is false: `M = e₁e₂ᵀ + e₂e₁ᵀ`, `u = (1, 0)`, `t = 1` give `K² = 4`, `|R|² = 1`. -/
theorem ptK_R_3_false : ¬ ∀ (M : Sym3) (u0 u1 t : ℝ), u0 ^ 2 + u1 ^ 2 = 1 → |t| ≤ 1 →
    ((1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))) ^ 2 ≤ 3 * nsq (Rv M (mF u0 u1 t)) := by
  intro h
  have h1 := h ⟨0, 1, 0, 0, 0, 0⟩ 1 0 1 (by norm_num) (by norm_num)
  simp only [dot, nsq, Rv, vsub, smul, vF, mF, mv, Mv0, Mv1, Mv2] at h1
  norm_num at h1

/-- (T) in classical form with `2q` in place of `2q+1` is false: at `q = 1`, `1 + 2 cos θ` is the
Dirichlet kernel `D₁`, so `D₁(0)² = 9 > 2 · 3`. -/
theorem T_classical_2q_false :
    ¬ ∀ (q : ℕ) (a b : ℕ → ℝ) (θ₀ : ℝ), EulerMomentTrig.trigPoly q a b θ₀ ^ 2
      ≤ (2 * (q : ℝ)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
          EulerMomentTrig.trigPoly q a b θ ^ 2) := by
  intro h
  have e : EulerMomentTrig.trigPoly 1 (fun k => if k = 0 then 1 else 2) (fun _ => 0)
      = EulerMomentTrig.dirichlet 1 := by
    funext θ
    norm_num [EulerMomentTrig.trigPoly, EulerMomentTrig.dirichlet, Finset.sum_range_succ]
    ring
  have h0 := h 1 (fun k => if k = 0 then 1 else 2) (fun _ => 0) 0
  rw [e, EulerMomentTrig.dirichlet_mean, EulerMomentTrig.dirichlet_zero] at h0
  norm_num at h0

/-- `ϱ² = (1/2π) ∫_{|z|<1} |R(P)|² dz` (instead of `1/π`) is false: with
`EulerRayDiscNorms.rho2_eq_disc` it would force `ϱ²(Pex) = 0`. -/
theorem rho2_eq_disc_2pi_false :
    ¬ ∀ P : Poly3, rho2 P
      = (1 / (2 * π)) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, EulerRayDiscNorms.RZ P z := by
  intro h
  have h1 := h Pex
  have h2 := EulerRayDiscNorms.rho2_eq_disc Pex
  have hpos := rho2_Pex_pos
  have hpi := Real.pi_pos
  set I := ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, EulerRayDiscNorms.RZ Pex z
  have hI : I = 0 := by
    have e : (1 / π) * I = (1 / (2 * π)) * I := h2.symm.trans h1
    have hc : (1 / π - 1 / (2 * π)) * I = 0 := by rw [sub_mul, e, sub_self]
    have hne : (1 / π - 1 / (2 * π)) ≠ 0 := by
      have e2 : 1 / π - 1 / (2 * π) = 1 / (2 * π) := by ring
      rw [e2]
      positivity
    exact (mul_eq_zero.1 hc).resolve_left hne
  rw [h2, hI, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end EulerRouteAIntCheck

#print axioms EulerRouteAIntCheck.rho2_Pex_pos
#print axioms EulerRouteAIntCheck.sigma2_Pex_pos
#print axioms EulerRouteAIntCheck.rho_Q0
#print axioms EulerRouteAIntCheck.moment_noweight_false
#print axioms EulerRouteAIntCheck.integral_sq_poly_noweight_false
#print axioms EulerRouteAIntCheck.ptG_S_15_false
#print axioms EulerRouteAIntCheck.ptG_R_15_false
#print axioms EulerRouteAIntCheck.ptK_R_3_false
#print axioms EulerRouteAIntCheck.T_classical_2q_false
#print axioms EulerRouteAIntCheck.rho2_eq_disc_2pi_false
