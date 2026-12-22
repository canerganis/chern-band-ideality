import Qgeo.EulerRouteAInt
import Qgeo.EulerRayDisc

/-!
# `ϱ` and `η` as disc integrals (E_proof 2.4 and Section 4.1)

`EulerRouteAInt` defines `ϱ² = ‖R(P)‖₂²` and `η²` in ray coordinates. With
`EulerRayDisc.rayMean_eq_disc` they are the disc integrals of E_proof:

* `rho2_eq_disc`: `ϱ² = (1/π) ∫_{|z|<1} |R(P)(z)|² dz` (E_proof line 95: `‖·‖₂` is `L²(B₁, dz/π)`).
* `rayMean_RsqF_eq_disc`: the same for `‖R(M)‖₂²` with a continuous field `M` (Lemma 4.4).
* `rayMean_DsqF_eq_disc`: `η² = (1/π) ∫_{B₁} |n - m|² dz` (E_proof line 298) for continuous `n`.

Here `m(z) = (2z, |z|² - 1)/(1 + |z|²)` is written as a function of `z`; `mF_eq` shows it is the ray
coordinate `m(t u_θ)` of `EulerRouteA`.

Not here: `σ² = ‖S(P)‖₂²` and `‖S(M)‖₂²`. `s` changes sign under `(t, θ) ↦ (-t, θ + π)` and
`S(P)²` is not continuous at `z = 0`, so `rayMean_eq_disc` (continuous integrands) does not apply as is.
-/

open scoped Real
open EulerLocal EulerRouteA EulerMomentTrig EulerRouteAInt EulerRayDisc

namespace EulerRayDiscNorms

/-- `m(z) = (2 z₁, 2 z₂, |z|² - 1)/(1 + |z|²)`. -/
noncomputable def mZ (z : ℝ × ℝ) : V3 :=
  ⟨2 * z.1 / (1 + (z.1 ^ 2 + z.2 ^ 2)), 2 * z.2 / (1 + (z.1 ^ 2 + z.2 ^ 2)),
    (z.1 ^ 2 + z.2 ^ 2 - 1) / (1 + (z.1 ^ 2 + z.2 ^ 2))⟩

lemma mF_eq (θ t : ℝ) : mF (Real.cos θ) (Real.sin θ) t = mZ (t * Real.cos θ, t * Real.sin θ) := by
  have h : (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 = t ^ 2 := by
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq θ
  simp only [mF, mZ, h]
  congr 1 <;> ring

lemma cv_mZ : CV mZ := by
  have hd : ∀ z : ℝ × ℝ, 1 + (z.1 ^ 2 + z.2 ^ 2) ≠ 0 := fun z => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mZ]
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd

lemma cs_evalZ (P : Poly3) : CS (fun z : ℝ × ℝ => EulerLocal.eval P z.1 z.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [EulerLocal.eval, EulerLocal.ev] <;> fun_prop

/-- `|R(P)(z)|²` as a function of `z`. -/
noncomputable def RZ (P : Poly3) (z : ℝ × ℝ) : ℝ := nsq (Rv (EulerLocal.eval P z.1 z.2) (mZ z))

/-- **E_proof 2.4 for `ϱ`.** `ϱ² = ‖R(P)‖₂² = (1/π) ∫_{|z|<1} |R(P)(z)|² dz`. -/
theorem rho2_eq_disc (P : Poly3) :
    rho2 P = (1 / π) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, RZ P z := by
  have e : Rsq P = fun θ t => RZ P (t * Real.cos θ, t * Real.sin θ) := by
    funext θ t
    simp only [Rsq, RZ, mF_eq]
  unfold rho2
  rw [e]
  exact rayMean_eq_disc (cv_nsq (cv_Rv (cs_evalZ P) cv_mZ))

/-- **E_proof 2.4 for `‖R(M)‖₂`** (Lemma 4.4 (i)), `M` continuous. -/
theorem rayMean_RsqF_eq_disc {M : ℝ × ℝ → Sym3} (hM : CS M) :
    rayMean (RsqF M)
      = (1 / π) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, nsq (Rv (M z) (mZ z)) := by
  have e : RsqF M = fun θ t => nsq (Rv (M (t * Real.cos θ, t * Real.sin θ))
      (mZ (t * Real.cos θ, t * Real.sin θ))) := by
    funext θ t
    simp only [RsqF, mF_eq]
  rw [e]
  exact rayMean_eq_disc (F := fun z => nsq (Rv (M z) (mZ z))) (cv_nsq (cv_Rv hM cv_mZ))

/-- **E_proof 2.4 for `η`** (E_proof line 298): `η² = (1/π) ∫_{|z|<1} |n(z) - m(z)|² dz`,
`n` continuous. -/
theorem rayMean_DsqF_eq_disc {n : ℝ × ℝ → V3} (hn : CV n) :
    rayMean (DsqF n)
      = (1 / π) * ∫ z in {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1}, nsq (vsub (n z) (mZ z)) := by
  have e : DsqF n = fun θ t => nsq (vsub (n (t * Real.cos θ, t * Real.sin θ))
      (mZ (t * Real.cos θ, t * Real.sin θ))) := by
    funext θ t
    simp only [DsqF, mF_eq]
  rw [e]
  exact rayMean_eq_disc (F := fun z => nsq (vsub (n z) (mZ z))) (cv_nsq (cv_vsub hn cv_mZ))

end EulerRayDiscNorms

#print axioms EulerRayDiscNorms.rho2_eq_disc
#print axioms EulerRayDiscNorms.rayMean_RsqF_eq_disc
#print axioms EulerRayDiscNorms.rayMean_DsqF_eq_disc
