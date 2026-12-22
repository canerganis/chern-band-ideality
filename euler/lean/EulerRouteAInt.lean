import Qgeo.EulerRouteA
import Qgeo.EulerMomentTrig

/-!
# Route A of `E_proof.md` with the integrals: Lemmas 4.1, 4.2 and 4.4 end to end

`EulerRouteA.lean` proves Lemmas 4.1 and 4.2 from the coefficient bounds `hG`, `hK` taken as
hypotheses. Here those bounds are derived, so the two lemmas hold with `ϱ`, `σ` defined as integrals.

* Pointwise bounds of E_proof 4.2 (`ptG_S`, `ptG_R`, `ptK_R`): for `|t| ≤ 1`,
  `G² ≤ 16 S(M)²`, `G² ≤ 16 |R(M)|²`, `K² ≤ 4 |R(M)|²`, `G = (1+t²)² S(M)`, `K = (1+t²) vᵀMm`.
* `tp_Gc`, `tp_Gc2`, `tp_Kc2` (E_proof 4.2 and proofs of Lemmas 4.1, 4.2): `θ ↦ G_i(cos θ, sin θ)` is a
  trigonometric polynomial of degree `≤ 5` for every `P` of degree `≤ 3`, of degree `≤ 4` for
  `P ∈ 𝒫₂`; `θ ↦ K_i(cos θ, sin θ)` has degree `≤ 4` for `P ∈ 𝒫₂`.
* `rho2 P = (1/2π) ∫_0^{2π} ∫_{-1}^{1} |R(P)(t u_θ)|² |t| dt dθ`, `u_θ = (cos θ, sin θ)`, and `sigma2`
  the same with `S(P)²` (fixed decision of the session lead: ray coordinates, iterated integral);
  `rho = √rho2`, `sigma = √sigma2`.
* `hG_of_rho`, `hK_of_rho`, `hG_of_sigma`: the hypotheses `hG`, `hK` of `EulerRouteA.lemma41`,
  `EulerRouteA.lemma42`, proved, via (T) (`EulerMomentTrig.TP.sq_le`), (U)
  (`EulerGram.gramU{4,6,7}` with `EulerMomentTrig.integral_sq_poly`) and the pointwise bounds.
* `lemma41_int`, `lemma41_C14_int`, `lemma42_int`: Lemmas 4.1 and 4.2 with no coefficient hypotheses.
* `lemma44_i_int`, `lemma44_ii_int` and the square root forms: Lemma 4.4 integrated,
  `‖R(M)‖₂ ≤ 2Nη`, `‖S(M)‖₂ ≤ 2Uη`, in the same ray coordinate norm, for a continuous matrix field
  `M` and a continuous eigenvector field `n` on the plane.

Not here: the identification of the ray coordinate mean with `(1/π) ∫_{B₁} … dz` (E_proof 2.4).
-/

open scoped Real
open EulerLocal EulerRouteA EulerMomentTrig

namespace EulerRouteAInt

/-! ## Pointwise bounds (E_proof 4.2) -/

lemma t_sq_le {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg t]

lemma one_add_sq_le {t : ℝ} (ht : |t| ≤ 1) : (1 + t ^ 2) ^ 2 ≤ 4 := by
  have h1 := t_sq_le ht
  nlinarith [sq_nonneg t]

/-- **E_proof 4.2, proof of Lemma 4.2:** `G² ≤ 16 S(M)²` for `|t| ≤ 1`, where
`G = (1+t²)² S(M)(tu)`. Any symmetric `M`, any `u`. -/
theorem ptG_S (M : Sym3) (u0 u1 t : ℝ) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 16 * dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 := by
  have h := one_add_sq_le ht
  have h0 : 0 ≤ (1 + t ^ 2) ^ 2 := by positivity
  have e : ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      = ((1 + t ^ 2) ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 := by ring
  rw [e]
  have h4 : ((1 + t ^ 2) ^ 2) ^ 2 ≤ 16 := by nlinarith
  exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

/-- **E_proof 4.2, last line of the (4.0) paragraph and proof of Lemma 4.1:** `G² ≤ 16 |R(M)|²`
for `|t| ≤ 1` and a unit `u`. -/
theorem ptG_R (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))) ^ 2
      ≤ 16 * nsq (Rv M (mF u0 u1 t)) := by
  have h1 := ptG_S M u0 u1 t ht
  have h2 := R_decomp M u0 u1 t hu
  have h3 := sq_nonneg (dot (vF u0 u1) (mv M (mF u0 u1 t)))
  rw [h2]
  linarith

/-- **E_proof 4.2, proof of Lemma 4.1:** `K² ≤ 4 |R(M)|²` for `|t| ≤ 1` and a unit `u`, where
`K = (1+t²) vᵀM(tu)m`. -/
theorem ptK_R (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (ht : |t| ≤ 1) :
    ((1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))) ^ 2 ≤ 4 * nsq (Rv M (mF u0 u1 t)) := by
  have h := one_add_sq_le ht
  have h2 := R_decomp M u0 u1 t hu
  have hK := sq_nonneg (dot (vF u0 u1) (mv M (mF u0 u1 t)))
  have hS := sq_nonneg (dot (sF u0 u1 t) (mv M (mF u0 u1 t)))
  have e : ((1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))) ^ 2
      = (1 + t ^ 2) ^ 2 * dot (vF u0 u1) (mv M (mF u0 u1 t)) ^ 2 := by ring
  rw [e, h2]
  nlinarith [mul_le_mul_of_nonneg_right h hK]

/-! ## Continuity, componentwise -/

section Cont

variable {X : Type*} [TopologicalSpace X]

/-- Componentwise continuity of a `V3`-valued map. -/
def CV (a : X → V3) : Prop :=
  Continuous (fun x => (a x).x) ∧ Continuous (fun x => (a x).y) ∧ Continuous (fun x => (a x).z)

/-- Entrywise continuity of a `Sym3`-valued map. -/
def CS (M : X → Sym3) : Prop :=
  Continuous (fun x => (M x).a00) ∧ Continuous (fun x => (M x).a01) ∧
  Continuous (fun x => (M x).a02) ∧ Continuous (fun x => (M x).a11) ∧
  Continuous (fun x => (M x).a12) ∧ Continuous (fun x => (M x).a22)

lemma cv_dot {a b : X → V3} (ha : CV a) (hb : CV b) : Continuous (fun x => dot (a x) (b x)) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  exact ((a1.mul b1).add (a2.mul b2)).add (a3.mul b3)

lemma cv_nsq {a : X → V3} (ha : CV a) : Continuous (fun x => nsq (a x)) := cv_dot ha ha

lemma cv_mv {M : X → Sym3} {a : X → V3} (hM : CS M) (ha : CV a) : CV (fun x => mv (M x) (a x)) := by
  obtain ⟨m00, m01, m02, m11, m12, m22⟩ := hM
  obtain ⟨a1, a2, a3⟩ := ha
  exact ⟨((m00.mul a1).add (m01.mul a2)).add (m02.mul a3),
    ((m01.mul a1).add (m11.mul a2)).add (m12.mul a3),
    ((m02.mul a1).add (m12.mul a2)).add (m22.mul a3)⟩

lemma cv_vsub {a b : X → V3} (ha : CV a) (hb : CV b) : CV (fun x => vsub (a x) (b x)) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, ha.2.2.sub hb.2.2⟩

lemma cv_smul {c : X → ℝ} {a : X → V3} (hc : Continuous c) (ha : CV a) :
    CV (fun x => smul (c x) (a x)) :=
  ⟨hc.mul ha.1, hc.mul ha.2.1, hc.mul ha.2.2⟩

lemma cv_Rv {M : X → Sym3} {m : X → V3} (hM : CS M) (hm : CV m) : CV (fun x => Rv (M x) (m x)) :=
  cv_vsub (cv_mv hM hm) (cv_smul (cv_dot hm (cv_mv hM hm)) hm)

lemma cs_comp {Y : Type*} [TopologicalSpace Y] {M : Y → Sym3} (hM : CS M) {g : X → Y}
    (hg : Continuous g) : CS (fun x => M (g x)) :=
  ⟨hM.1.comp hg, hM.2.1.comp hg, hM.2.2.1.comp hg, hM.2.2.2.1.comp hg, hM.2.2.2.2.1.comp hg,
    hM.2.2.2.2.2.comp hg⟩

lemma cv_comp {Y : Type*} [TopologicalSpace Y] {a : Y → V3} (ha : CV a) {g : X → Y}
    (hg : Continuous g) : CV (fun x => a (g x)) :=
  ⟨ha.1.comp hg, ha.2.1.comp hg, ha.2.2.comp hg⟩

end Cont

/-- The ray map `(θ, t) ↦ t u_θ`. -/
lemma ray_cont : Continuous (fun p : ℝ × ℝ => (p.2 * Real.cos p.1, p.2 * Real.sin p.1)) := by
  fun_prop

lemma cs_eval_ray (P : Poly3) :
    CS (fun p : ℝ × ℝ => eval P (p.2 * Real.cos p.1) (p.2 * Real.sin p.1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [EulerLocal.eval, EulerLocal.ev] <;> fun_prop

lemma cs_eval_t (P : Poly3) (θ : ℝ) :
    CS (fun t : ℝ => eval P (t * Real.cos θ) (t * Real.sin θ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [EulerLocal.eval, EulerLocal.ev] <;> fun_prop

lemma cv_mF_t (θ : ℝ) : CV (fun t : ℝ => mF (Real.cos θ) (Real.sin θ) t) := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mF]
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd

lemma cv_sF_t (θ : ℝ) : CV (fun t : ℝ => sF (Real.cos θ) (Real.sin θ) t) := by
  have hd : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sF]
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd

lemma cv_mF : CV (fun p : ℝ × ℝ => mF (Real.cos p.1) (Real.sin p.1) p.2) := by
  have hd : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mF]
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd

lemma cv_sF : CV (fun p : ℝ × ℝ => sF (Real.cos p.1) (Real.sin p.1) p.2) := by
  have hd : ∀ p : ℝ × ℝ, 1 + p.2 ^ 2 ≠ 0 := fun p => by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [sF]
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd
  · exact Continuous.div₀ (by fun_prop) (by fun_prop) hd

/-! ## The integrands and the norms `ϱ`, `σ` -/

/-- `|R(P)(t u_θ)|²`, `R(P) = (I - m mᵀ) P m`, `m = m(t u_θ)`. -/
noncomputable def Rsq (P : Poly3) (θ t : ℝ) : ℝ :=
  nsq (Rv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t))

/-- `S(P)(t u_θ)² = (sᵀ P m)²`. -/
noncomputable def Ssq (P : Poly3) (θ t : ℝ) : ℝ :=
  dot (sF (Real.cos θ) (Real.sin θ) t)
    (mv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) ^ 2

/-- `ϱ² = ‖R(P)‖₂²` in ray coordinates. -/
noncomputable def rho2 (P : Poly3) : ℝ := rayMean (Rsq P)
/-- `σ² = ‖S(P)‖₂²` in ray coordinates. -/
noncomputable def sigma2 (P : Poly3) : ℝ := rayMean (Ssq P)
/-- `ϱ = ‖R(P)‖₂`. -/
noncomputable def rho (P : Poly3) : ℝ := Real.sqrt (rho2 P)
/-- `σ = ‖S(P)‖₂`. -/
noncomputable def sigma (P : Poly3) : ℝ := Real.sqrt (sigma2 P)

/-- The definition of `ϱ²`, displayed: the iterated integral fixed by the session lead. -/
theorem rho2_eq (P : Poly3) : rho2 P = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ∫ t in (-1 : ℝ)..1,
    nsq (Rv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) * |t| :=
  rfl

/-- The definition of `σ²`, displayed. -/
theorem sigma2_eq (P : Poly3) : sigma2 P = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
    ∫ t in (-1 : ℝ)..1, dot (sF (Real.cos θ) (Real.sin θ) t)
      (mv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) ^ 2 * |t| :=
  rfl

/-- The integrand of `ϱ²` is jointly continuous in `(θ, t)`, so `ϱ²` is a genuine integral. -/
theorem Rsq_cont (P : Poly3) : Continuous (Function.uncurry (Rsq P)) := by
  have e : Function.uncurry (Rsq P) = fun p : ℝ × ℝ => nsq (Rv (eval P (p.2 * Real.cos p.1)
      (p.2 * Real.sin p.1)) (mF (Real.cos p.1) (Real.sin p.1) p.2)) := by
    funext p
    simp only [Function.uncurry, Rsq]
  rw [e]
  exact cv_nsq (cv_Rv (cs_eval_ray P) cv_mF)

/-- The integrand of `σ²` is jointly continuous. -/
theorem Ssq_cont (P : Poly3) : Continuous (Function.uncurry (Ssq P)) := by
  have e : Function.uncurry (Ssq P) = fun p : ℝ × ℝ => dot (sF (Real.cos p.1) (Real.sin p.1) p.2)
      (mv (eval P (p.2 * Real.cos p.1) (p.2 * Real.sin p.1)) (mF (Real.cos p.1) (Real.sin p.1) p.2))
        ^ 2 := by
    funext p
    simp only [Function.uncurry, Ssq]
  rw [e]
  exact (cv_dot cv_sF (cv_mv (cs_eval_ray P) cv_mF)).pow 2

/-- `t ↦ |R(P)(t u_θ)|²` is continuous for fixed `θ`. -/
lemma Rsq_cont_t (P : Poly3) (θ : ℝ) : Continuous (fun t => Rsq P θ t) := by
  simp only [Rsq]
  exact cv_nsq (cv_Rv (cs_eval_t P θ) (cv_mF_t θ))

/-- `t ↦ S(P)(t u_θ)²` is continuous for fixed `θ`. -/
lemma Ssq_cont_t (P : Poly3) (θ : ℝ) : Continuous (fun t => Ssq P θ t) := by
  simp only [Ssq]
  exact (cv_dot (cv_sF_t θ) (cv_mv (cs_eval_t P θ) (cv_mF_t θ))).pow 2

lemma rho2_nonneg (P : Poly3) : 0 ≤ rho2 P := rayMean_nonneg (fun _ _ _ => nsq_nonneg _)

lemma sigma2_nonneg (P : Poly3) : 0 ≤ sigma2 P := rayMean_nonneg (fun _ _ _ => sq_nonneg _)

lemma rho_sq (P : Poly3) : rho2 P = rho P ^ 2 := (Real.sq_sqrt (rho2_nonneg P)).symm

lemma sigma_sq (P : Poly3) : sigma2 P = sigma P ^ 2 := (Real.sq_sqrt (sigma2_nonneg P)).symm

/-! ## `G_i(u_θ)`, `K_i(u_θ)` are trigonometric polynomials (E_proof 4.2) -/

/-- Entrywise `TP k` for a `Sym3`-valued function of `θ`. -/
def TPS (k : ℕ) (M : ℝ → Sym3) : Prop :=
  TP k (fun θ => (M θ).a00) ∧ TP k (fun θ => (M θ).a01) ∧ TP k (fun θ => (M θ).a02) ∧
  TP k (fun θ => (M θ).a11) ∧ TP k (fun θ => (M θ).a12) ∧ TP k (fun θ => (M θ).a22)

lemma tp_shape1 (α β : ℝ) : TP 1 (fun θ => Real.cos θ * α + Real.sin θ * β) := by
  have h1 : TP 1 (fun θ => Real.cos θ * α) := (TP.cos.mul (TP.const α)).mono (by norm_num)
  have h2 : TP 1 (fun θ => Real.sin θ * β) := (TP.sin.mul (TP.const β)).mono (by norm_num)
  exact h1.add h2

lemma tp_shape2 (α β γ : ℝ) :
    TP 2 (fun θ => Real.cos θ ^ 2 * α + Real.cos θ * Real.sin θ * β + Real.sin θ ^ 2 * γ) := by
  have h1 : TP 2 (fun θ => Real.cos θ ^ 2 * α) :=
    ((TP.cos.pow 2).mul (TP.const α)).mono (by norm_num)
  have h2 : TP 2 (fun θ => Real.cos θ * Real.sin θ * β) :=
    ((TP.cos.mul TP.sin).mul (TP.const β)).mono (by norm_num)
  have h3 : TP 2 (fun θ => Real.sin θ ^ 2 * γ) :=
    ((TP.sin.pow 2).mul (TP.const γ)).mono (by norm_num)
  exact (h1.add h2).add h3

lemma tp_shape3 (α β γ δ : ℝ) :
    TP 3 (fun θ => Real.cos θ ^ 3 * α + Real.cos θ ^ 2 * Real.sin θ * β
      + Real.cos θ * Real.sin θ ^ 2 * γ + Real.sin θ ^ 3 * δ) := by
  have h1 : TP 3 (fun θ => Real.cos θ ^ 3 * α) :=
    ((TP.cos.pow 3).mul (TP.const α)).mono (by norm_num)
  have h2 : TP 3 (fun θ => Real.cos θ ^ 2 * Real.sin θ * β) :=
    (((TP.cos.pow 2).mul TP.sin).mul (TP.const β)).mono (by norm_num)
  have h3 : TP 3 (fun θ => Real.cos θ * Real.sin θ ^ 2 * γ) :=
    ((TP.cos.mul (TP.sin.pow 2)).mul (TP.const γ)).mono (by norm_num)
  have h4 : TP 3 (fun θ => Real.sin θ ^ 3 * δ) :=
    ((TP.sin.pow 3).mul (TP.const δ)).mono (by norm_num)
  exact ((h1.add h2).add h3).add h4

/-- The `t^k` coefficient `P_k(u_θ)` of `t ↦ P(t u_θ)` has trigonometric entries of degree `k`. -/
lemma tps_dirS (P : Poly3) {k : ℕ} (hk : k ≤ 3) :
    TPS k (fun θ => dirS P (Real.cos θ) (Real.sin θ) k) := by
  interval_cases k
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dirS] <;> exact TP.const _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dirS, lineS] <;> exact tp_shape1 _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dirS, lineS] <;> exact tp_shape2 _ _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [dirS, lineS] <;> exact tp_shape3 _ _ _ _

lemma tp_aF {k : ℕ} {M : ℝ → Sym3} (hM : TPS k M) :
    TP (k + 2) (fun θ => aF (M θ) (Real.cos θ) (Real.sin θ)) := by
  obtain ⟨m00, m01, -, m11, -, -⟩ := hM
  have e : ∀ θ, (M θ).a00 * (Real.cos θ * Real.cos θ) + 2 * (M θ).a01 * (Real.cos θ * Real.sin θ)
      + (M θ).a11 * (Real.sin θ * Real.sin θ) = aF (M θ) (Real.cos θ) (Real.sin θ) := by
    intro θ
    simp only [aF, qf]
    ring
  refine TP.congr ?_ e
  have h1 : TP (k + 2) (fun θ => (M θ).a00 * (Real.cos θ * Real.cos θ)) :=
    (m00.mul (TP.cos.mul TP.cos)).mono (by omega)
  have h2 : TP (k + 2) (fun θ => 2 * (M θ).a01 * (Real.cos θ * Real.sin θ)) :=
    ((m01.smul 2).mul (TP.cos.mul TP.sin)).mono (by omega)
  have h3 : TP (k + 2) (fun θ => (M θ).a11 * (Real.sin θ * Real.sin θ)) :=
    (m11.mul (TP.sin.mul TP.sin)).mono (by omega)
  exact (h1.add h2).add h3

lemma tp_bF {k : ℕ} {M : ℝ → Sym3} (hM : TPS k M) :
    TP (k + 1) (fun θ => bF (M θ) (Real.cos θ) (Real.sin θ)) := by
  obtain ⟨-, -, m02, -, m12, -⟩ := hM
  exact (m02.mul TP.cos).add (m12.mul TP.sin)

lemma tp_cF {k : ℕ} {M : ℝ → Sym3} (hM : TPS k M) :
    TP (k + 2) (fun θ => cF (M θ) (Real.cos θ) (Real.sin θ)) := by
  obtain ⟨m00, m01, -, m11, -, -⟩ := hM
  have e : ∀ θ, (M θ).a01 * (Real.cos θ * Real.cos θ)
      + ((M θ).a11 - (M θ).a00) * (Real.cos θ * Real.sin θ)
      - (M θ).a01 * (Real.sin θ * Real.sin θ) = cF (M θ) (Real.cos θ) (Real.sin θ) := by
    intro θ
    simp only [cF, bil, Mv0, Mv1, Mv2]
    ring
  refine TP.congr ?_ e
  have h1 : TP (k + 2) (fun θ => (M θ).a01 * (Real.cos θ * Real.cos θ)) :=
    (m01.mul (TP.cos.mul TP.cos)).mono (by omega)
  have h2 : TP (k + 2) (fun θ => ((M θ).a11 - (M θ).a00) * (Real.cos θ * Real.sin θ)) :=
    ((m11.sub m00).mul (TP.cos.mul TP.sin)).mono (by omega)
  have h3 : TP (k + 2) (fun θ => (M θ).a01 * (Real.sin θ * Real.sin θ)) :=
    (m01.mul (TP.sin.mul TP.sin)).mono (by omega)
  exact (h1.add h2).sub h3

lemma tp_eF {k : ℕ} {M : ℝ → Sym3} (hM : TPS k M) :
    TP (k + 1) (fun θ => eF (M θ) (Real.cos θ) (Real.sin θ)) := by
  obtain ⟨-, -, m02, -, m12, -⟩ := hM
  have e : ∀ θ, (M θ).a12 * Real.cos θ - (M θ).a02 * Real.sin θ
      = eF (M θ) (Real.cos θ) (Real.sin θ) := by
    intro θ
    simp only [eF]
    ring
  exact ((m12.mul TP.cos).sub (m02.mul TP.sin)).congr e

lemma tp_ak (P : Poly3) {k : ℕ} (hk : k ≤ 3) :
    TP (k + 2) (fun θ => ak P (Real.cos θ) (Real.sin θ) k) := tp_aF (tps_dirS P hk)

lemma tp_bk (P : Poly3) {k : ℕ} (hk : k ≤ 3) :
    TP (k + 1) (fun θ => bk P (Real.cos θ) (Real.sin θ) k) := tp_bF (tps_dirS P hk)

lemma tp_ck (P : Poly3) {k : ℕ} (hk : k ≤ 3) :
    TP (k + 2) (fun θ => ck P (Real.cos θ) (Real.sin θ) k) := tp_cF (tps_dirS P hk)

lemma tp_ek (P : Poly3) {k : ℕ} (hk : k ≤ 3) :
    TP (k + 1) (fun θ => ek P (Real.cos θ) (Real.sin θ) k) := tp_eF (tps_dirS P hk)

/-- **E_proof 4.2, proof of Lemma 4.2:** for `P` of total degree `≤ 3`, `θ ↦ G_i(cos θ, sin θ)` is
a trigonometric polynomial of degree `≤ 5`, `i ≤ 7`. -/
theorem tp_Gc (P : Poly3) (i : ℕ) (hi : i ≤ 7) :
    TP 5 (fun θ => Gc P (Real.cos θ) (Real.sin θ) i) := by
  have A : ∀ k ≤ 3, TP 5 (fun θ => ak P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ak P hk).mono (by omega)
  have B : ∀ k ≤ 3, TP 5 (fun θ => bk P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_bk P hk).mono (by omega)
  interval_cases i <;> simp only [Gc] <;>
    repeat' (first
      | ((with_reducible refine A _ ?_); norm_num)
      | ((with_reducible refine B _ ?_); norm_num)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.smul)

/-- **E_proof 4.2, proof of Lemma 4.1:** for `P ∈ 𝒫₂`, `θ ↦ G_i(cos θ, sin θ)` is a trigonometric
polynomial of degree `≤ 4`. -/
theorem tp_Gc2 (P : Poly3) (hP : InP2 P) (i : ℕ) (hi : i ≤ 7) :
    TP 4 (fun θ => Gc P (Real.cos θ) (Real.sin θ) i) := by
  have A : ∀ k ≤ 2, TP 4 (fun θ => ak P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ak P (by omega : k ≤ 3)).mono (by omega)
  have B : ∀ k ≤ 2, TP 4 (fun θ => bk P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_bk P (by omega : k ≤ 3)).mono (by omega)
  have a3 : ∀ u0 u1 : ℝ, ak P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).1
  have b3 : ∀ u0 u1 : ℝ, bk P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.1
  interval_cases i <;> simp only [Gc, a3, b3, mul_zero, sub_zero, add_zero, zero_add] <;>
    repeat' (first
      | ((with_reducible refine A _ ?_); norm_num)
      | ((with_reducible refine B _ ?_); norm_num)
      | with_reducible exact (TP.const 0).mono (Nat.zero_le 4)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.smul)

/-- **E_proof 4.2, proof of Lemma 4.1:** for `P ∈ 𝒫₂`, `θ ↦ K_i(cos θ, sin θ)` is a trigonometric
polynomial of degree `≤ 4`. -/
theorem tp_Kc2 (P : Poly3) (hP : InP2 P) (i : ℕ) (hi : i ≤ 5) :
    TP 4 (fun θ => Kc P (Real.cos θ) (Real.sin θ) i) := by
  have C : ∀ k ≤ 2, TP 4 (fun θ => ck P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ck P (by omega : k ≤ 3)).mono (by omega)
  have E : ∀ k ≤ 2, TP 4 (fun θ => ek P (Real.cos θ) (Real.sin θ) k) :=
    fun k hk => (tp_ek P (by omega : k ≤ 3)).mono (by omega)
  have c3 : ∀ u0 u1 : ℝ, ck P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.2.1
  have e3 : ∀ u0 u1 : ℝ, ek P u0 u1 3 = 0 := fun u0 u1 => (dirS3_zero P hP u0 u1).2.2.2
  interval_cases i <;> simp only [Kc, c3, e3, mul_zero, sub_zero, zero_add] <;>
    repeat' (first
      | ((with_reducible refine C _ ?_); norm_num)
      | ((with_reducible refine E _ ?_); norm_num)
      | with_reducible exact (TP.const 0).mono (Nat.zero_le 4)
      | with_reducible apply TP.add
      | with_reducible apply TP.sub
      | with_reducible apply TP.neg
      | with_reducible apply TP.smul)

/-! ## From the integrals to the coefficient bounds -/

/-- Every unit vector of the plane is `u_θ` for some `θ`. -/
lemma exists_angle {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u0 ∧ Real.sin θ = u1 := by
  have hz : ‖(⟨u0, u1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    show Real.sqrt (u0 ^ 2 + u1 ^ 2) = 1
    rw [hu, Real.sqrt_one]
  have hz0 : (⟨u0, u1⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg ⟨u0, u1⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hz, div_one]
  · rw [Complex.sin_arg, hz, div_one]

/-- At every angle, (U) with `γ₆² = 6480`, the moment identity and `G² ≤ 16 |R(P)|²`:
`G_i(u_θ)² ≤ 6480 ∫_{-1}^{1} 16 |R(P)(t u_θ)|² |t| dt` (`P ∈ 𝒫₂`, `i ≤ 6`). -/
lemma G_angle (P : Poly3) (hP : InP2 P) (θ : ℝ) (i : ℕ) (hi : i ≤ 6) :
    Gc P (Real.cos θ) (Real.sin θ) i ^ 2 ≤ 6480 * ∫ t in (-1 : ℝ)..1, (16 * Rsq P θ t) * |t| := by
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hP3 : InP3 P := hP.1
  have hG7 : Gc P (Real.cos θ) (Real.sin θ) 7 = 0 := (dirS3_zero P hP _ _).2.1
  have hsum : ∀ t : ℝ, ∑ j ∈ Finset.range (6 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j
      = (1 + t ^ 2) ^ 2 * dot (sF (Real.cos θ) (Real.sin θ) t)
        (mv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) := by
    intro t
    rw [Gc_spec P hP3 (Real.cos θ) (Real.sin θ) t hu, hG7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  have hU := EulerGram.gramU6 (fun j => Gc P (Real.cos θ) (Real.sin θ) j) i hi
  rw [← integral_sq_poly] at hU
  refine hU.trans (mul_le_mul_of_nonneg_left (inner_mono
    (f := fun t => (∑ j ∈ Finset.range (6 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2)
    (g := fun t => 16 * Rsq P θ t) (by fun_prop)
    (continuous_const.mul (Rsq_cont_t P θ)) (fun t ht => ?_))
    (by norm_num))
  show (∑ j ∈ Finset.range (6 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2 ≤ 16 * Rsq P θ t
  rw [hsum t]
  unfold Rsq
  exact ptG_R (eval P (t * Real.cos θ) (t * Real.sin θ)) (Real.cos θ) (Real.sin θ) t hu ht

/-- At every angle, (U) with `γ₄² = 192` and `K² ≤ 4 |R(P)|²` (`P ∈ 𝒫₂`, `i ≤ 4`). -/
lemma K_angle (P : Poly3) (hP : InP2 P) (θ : ℝ) (i : ℕ) (hi : i ≤ 4) :
    Kc P (Real.cos θ) (Real.sin θ) i ^ 2 ≤ 192 * ∫ t in (-1 : ℝ)..1, (4 * Rsq P θ t) * |t| := by
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hP3 : InP3 P := hP.1
  have hK5 : Kc P (Real.cos θ) (Real.sin θ) 5 = 0 := (dirS3_zero P hP _ _).2.2.2
  have hsum : ∀ t : ℝ, ∑ j ∈ Finset.range (4 + 1), Kc P (Real.cos θ) (Real.sin θ) j * t ^ j
      = (1 + t ^ 2) * dot (vF (Real.cos θ) (Real.sin θ))
        (mv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) := by
    intro t
    rw [Kc_spec P hP3 (Real.cos θ) (Real.sin θ) t hu, hK5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  have hU := EulerGram.gramU4 (fun j => Kc P (Real.cos θ) (Real.sin θ) j) i hi
  rw [← integral_sq_poly] at hU
  refine hU.trans (mul_le_mul_of_nonneg_left (inner_mono
    (f := fun t => (∑ j ∈ Finset.range (4 + 1), Kc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2)
    (g := fun t => 4 * Rsq P θ t) (by fun_prop)
    (continuous_const.mul (Rsq_cont_t P θ)) (fun t ht => ?_))
    (by norm_num))
  show (∑ j ∈ Finset.range (4 + 1), Kc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2 ≤ 4 * Rsq P θ t
  rw [hsum t]
  unfold Rsq
  exact ptK_R (eval P (t * Real.cos θ) (t * Real.sin θ)) (Real.cos θ) (Real.sin θ) t hu ht

/-- At every angle, (U) with `γ₇² = 29400` and `G² ≤ 16 S(P)²` (`P ∈ 𝒫₃`, `i ≤ 7`). -/
lemma S_angle (P : Poly3) (hP : InP3 P) (θ : ℝ) (i : ℕ) (hi : i ≤ 7) :
    Gc P (Real.cos θ) (Real.sin θ) i ^ 2 ≤ 29400 * ∫ t in (-1 : ℝ)..1, (16 * Ssq P θ t) * |t| := by
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsum : ∀ t : ℝ, ∑ j ∈ Finset.range (7 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j
      = (1 + t ^ 2) ^ 2 * dot (sF (Real.cos θ) (Real.sin θ) t)
        (mv (eval P (t * Real.cos θ) (t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) := by
    intro t
    rw [Gc_spec P hP (Real.cos θ) (Real.sin θ) t hu]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have hU := EulerGram.gramU7 (fun j => Gc P (Real.cos θ) (Real.sin θ) j) i hi
  rw [← integral_sq_poly] at hU
  refine hU.trans (mul_le_mul_of_nonneg_left (inner_mono
    (f := fun t => (∑ j ∈ Finset.range (7 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2)
    (g := fun t => 16 * Ssq P θ t) (by fun_prop)
    (continuous_const.mul (Ssq_cont_t P θ)) (fun t ht => ?_))
    (by norm_num))
  show (∑ j ∈ Finset.range (7 + 1), Gc P (Real.cos θ) (Real.sin θ) j * t ^ j) ^ 2 ≤ 16 * Ssq P θ t
  rw [hsum t]
  unfold Ssq
  exact ptG_S (eval P (t * Real.cos θ) (t * Real.sin θ)) (Real.cos θ) (Real.sin θ) t ht

lemma integral_const_mul' (c : ℝ) (F : ℝ → ℝ) :
    c * ∫ t in (-1 : ℝ)..1, F t * |t| = ∫ t in (-1 : ℝ)..1, (c * F t) * |t| := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- **The hypothesis `hG` of `EulerRouteA.lemma41`, proved** with `ϱ = ‖R(P)‖₂` (ray coordinates):
`G_i(u)² ≤ 9 · 6480 · (4ϱ)²` for every unit `u` and `i ≤ 6`, `P ∈ 𝒫₂`. E_proof 4.2, proof of
Lemma 4.1: `‖G‖₂ ≤ 4ϱ`, (U) at each angle, then (T) with `2q + 1 = 9`. -/
theorem hG_of_rho (P : Poly3) (hP : InP2 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 9 * 6480 * (4 * rho P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Gc2 P hP i (by omega)
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 6480 * (16 * Rsq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Rsq_cont P)))
      (fun θ => (G_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 6480 * (16 * rho P ^ 2) := by
    rw [← rho_sq]
    exact hmean
  have h9 : (2 * ((4 : ℕ) : ℝ) + 1) = 9 := by norm_num
  rw [h9] at hT
  calc Gc P u0 u1 i ^ 2 ≤ 9 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Gc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 9 * (6480 * (16 * rho P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 9 * 6480 * (4 * rho P) ^ 2 := by ring

/-- **The hypothesis `hK` of `EulerRouteA.lemma41`, proved:** `K_i(u)² ≤ 9 · 192 · (2ϱ)²` for every
unit `u` and `i ≤ 4`, `P ∈ 𝒫₂`. -/
theorem hK_of_rho (P : Poly3) (hP : InP2 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 9 * 192 * (2 * rho P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Kc2 P hP i (by omega)
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Kc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 192 * (4 * Rsq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Rsq_cont P)))
      (fun θ => (K_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Kc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 192 * (4 * rho P ^ 2) := by
    rw [← rho_sq]
    exact hmean
  have h9 : (2 * ((4 : ℕ) : ℝ) + 1) = 9 := by norm_num
  rw [h9] at hT
  calc Kc P u0 u1 i ^ 2 ≤ 9 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Kc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 9 * (192 * (4 * rho P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 9 * 192 * (2 * rho P) ^ 2 := by ring

/-- **The hypothesis `hG` of `EulerRouteA.lemma42`, proved** with `σ = ‖S(P)‖₂`:
`G_i(u)² ≤ 11 · 29400 · (4σ)²` for every unit `u` and `i ≤ 7`, `P ∈ 𝒫₃`. E_proof 4.2, proof of
Lemma 4.2: `‖G‖₂ ≤ 4σ`, (U) with `γ₇`, (T) with `2q + 1 = 11`. -/
theorem hG_of_sigma (P : Poly3) (hP : InP3 P) :
    ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 7,
      Gc P u0 u1 i ^ 2 ≤ 11 * 29400 * (4 * sigma P) ^ 2 := by
  intro u0 u1 hu i hi
  obtain ⟨θ₀, hcos, hsin⟩ := exists_angle hu
  have hTP := tp_Gc P i hi
  have hT := hTP.sq_le θ₀
  rw [hcos, hsin] at hT
  have hmean : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ rayMean (fun θ t => 29400 * (16 * Ssq P θ t)) :=
    mean_le_rayMean (hTP.continuous.pow 2)
      (continuous_const.mul (continuous_const.mul (Ssq_cont P)))
      (fun θ => (S_angle P hP θ i hi).trans (le_of_eq (integral_const_mul' _ _)))
  rw [rayMean_const_mul, rayMean_const_mul] at hmean
  have key : (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, Gc P (Real.cos θ) (Real.sin θ) i ^ 2
      ≤ 29400 * (16 * sigma P ^ 2) := by
    rw [← sigma_sq]
    exact hmean
  have h11 : (2 * ((5 : ℕ) : ℝ) + 1) = 11 := by norm_num
  rw [h11] at hT
  calc Gc P u0 u1 i ^ 2 ≤ 11 * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π,
        Gc P (Real.cos θ) (Real.sin θ) i ^ 2) := hT
    _ ≤ 11 * (29400 * (16 * sigma P ^ 2)) := mul_le_mul_of_nonneg_left key (by norm_num)
    _ = 11 * 29400 * (4 * sigma P) ^ 2 := by ring

/-! ## Lemmas 4.1 and 4.2 end to end -/

/-- **Lemma 4.1 of E_proof, end to end.** For `P ∈ 𝒫₂`, `|t| ≤ 1`, a unit `u` and every `w`:
`|P(tu) Π_u w| ≤ 7510 ϱ |w|`, with `ϱ = ‖R(P)‖₂` the ray coordinate integral `rho P`. That is,
`𝒰(P) ≤ 7510 ‖R(P)‖₂`. No hypothesis besides `P ∈ 𝒫₂`. -/
theorem lemma41_int (P : Poly3) (hP : InP2 P) (t u0 u1 : ℝ) (ht : |t| ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7510 * rho P) ^ 2 * nsq w :=
  lemma41 P hP (rho P) (Real.sqrt_nonneg _) (hG_of_rho P hP) (hK_of_rho P hP) t u0 u1 ht hu w

/-- Lemma 4.1 with the constant of E_proof, `C₁₄ = 8000`. -/
theorem lemma41_C14_int (P : Poly3) (hP : InP2 P) (t u0 u1 : ℝ) (ht : |t| ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (8000 * rho P) ^ 2 * nsq w :=
  lemma41_C14 P hP (rho P) (Real.sqrt_nonneg _) (hG_of_rho P hP) (hK_of_rho P hP) t u0 u1 ht hu w

/-- **Lemma 4.2 of E_proof, end to end.** For `P ∈ 𝒫₃`: `‖P(0)‖ ≤ 6000 σ`, `σ = ‖S(P)‖₂` the ray
coordinate integral `sigma P`, in the forms `|wᵀP(0)w| ≤ 6000σ|w|²` and `|P(0)w| ≤ 6000σ|w|`. -/
theorem lemma42_int (P : Poly3) (hP : InP3 P) :
    (∀ w : V3, |qf (eval P 0 0) w.x w.y w.z| ≤ 6000 * sigma P * nsq w) ∧
    (∀ w : V3, nsq (mv (eval P 0 0) w) ≤ (6000 * sigma P) ^ 2 * nsq w) :=
  lemma42 P hP (sigma P) (Real.sqrt_nonneg _) (hG_of_sigma P hP)

/-! ## Lemma 4.4, integrated -/

/-- `|R(M)(t u_θ)|²` for a matrix field `M` on the plane. -/
noncomputable def RsqF (M : ℝ × ℝ → Sym3) (θ t : ℝ) : ℝ :=
  nsq (Rv (M (t * Real.cos θ, t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t))

/-- `S(M)(t u_θ)²`. -/
noncomputable def SsqF (M : ℝ × ℝ → Sym3) (θ t : ℝ) : ℝ :=
  dot (sF (Real.cos θ) (Real.sin θ) t)
    (mv (M (t * Real.cos θ, t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t)) ^ 2

/-- `|n - m|²` at `t u_θ`; `η² = rayMean (DsqF n)`. -/
noncomputable def DsqF (n : ℝ × ℝ → V3) (θ t : ℝ) : ℝ :=
  nsq (vsub (n (t * Real.cos θ, t * Real.sin θ)) (mF (Real.cos θ) (Real.sin θ) t))

lemma RsqF_cont {M : ℝ × ℝ → Sym3} (hM : CS M) : Continuous (Function.uncurry (RsqF M)) :=
  cv_nsq (cv_Rv (cs_comp hM ray_cont) cv_mF)

lemma SsqF_cont {M : ℝ × ℝ → Sym3} (hM : CS M) : Continuous (Function.uncurry (SsqF M)) :=
  (cv_dot cv_sF (cv_mv (cs_comp hM ray_cont) cv_mF)).pow 2

lemma DsqF_cont {n : ℝ × ℝ → V3} (hn : CV n) : Continuous (Function.uncurry (DsqF n)) :=
  cv_nsq (cv_vsub (cv_comp hn ray_cont) cv_mF)

lemma ray_in_disc {θ t : ℝ} (ht : |t| ≤ 1) :
    (t * Real.cos θ, t * Real.sin θ).1 ^ 2 + (t * Real.cos θ, t * Real.sin θ).2 ^ 2 ≤ 1 := by
  have hu := Real.cos_sq_add_sin_sq θ
  have e : (t * Real.cos θ, t * Real.sin θ).1 ^ 2 + (t * Real.cos θ, t * Real.sin θ).2 ^ 2
      = t ^ 2 := by
    show (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 = t ^ 2
    linear_combination t ^ 2 * hu
  rw [e]
  exact t_sq_le ht

/-- **Lemma 4.4 (i) of E_proof, integrated, squared form:** `‖R(M)‖₂² ≤ (2N)² η²`.
Hypotheses: `M` a matrix field and `n` a vector field on the plane, both continuous (entrywise);
on the closed unit disc `n` is a unit eigenvector of `M`, `M n = μ n`, and `‖M‖ ≤ N`.
In E_proof `M` is a trigonometric polynomial and `n` is smooth by (M2), so the continuity
hypotheses hold there. -/
theorem lemma44_i_int (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (N : ℝ)
    (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hN : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → ∀ w : V3, nsq (mv (M z) w) ≤ N ^ 2 * nsq w) :
    rayMean (RsqF M) ≤ (2 * N) ^ 2 * rayMean (DsqF n) := by
  rw [← rayMean_const_mul]
  refine rayMean_mono (RsqF_cont hM) (continuous_const.mul (DsqF_cont hn)) (fun θ t ht => ?_)
  have hz := ray_in_disc (θ := θ) ht
  exact lemma44_i _ (Real.cos θ) (Real.sin θ) t (Real.cos_sq_add_sin_sq θ) _ _ N
    (hnn _ hz) (heig _ hz) (hN _ hz)

/-- **Lemma 4.4 (i), integrated:** `‖R(M)‖₂ ≤ 2Nη` with `‖·‖₂`, `η` the ray coordinate norms. -/
theorem lemma44_i_int_sqrt (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (N : ℝ)
    (hN0 : 0 ≤ N) (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hN : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → ∀ w : V3, nsq (mv (M z) w) ≤ N ^ 2 * nsq w) :
    Real.sqrt (rayMean (RsqF M)) ≤ 2 * N * Real.sqrt (rayMean (DsqF n)) := by
  have h := lemma44_i_int M n μ N hM hn hnn heig hN
  calc Real.sqrt (rayMean (RsqF M)) ≤ Real.sqrt ((2 * N) ^ 2 * rayMean (DsqF n)) :=
        Real.sqrt_le_sqrt h
    _ = 2 * N * Real.sqrt (rayMean (DsqF n)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **Lemma 4.4 (ii) of E_proof, integrated, squared form:** `‖S(M)‖₂² ≤ (2U)² η²`, where
`U` bounds `𝒰(M)`: `|M(tu) Π_u w| ≤ U |w|` for `|t| ≤ 1`, unit `u`, all `w`. -/
theorem lemma44_ii_int (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (U : ℝ)
    (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hU : ∀ t u0 u1 : ℝ, |t| ≤ 1 → u0 ^ 2 + u1 ^ 2 = 1 → ∀ w : V3,
      nsq (mv (M (t * u0, t * u1)) (piU u0 u1 w)) ≤ U ^ 2 * nsq w) :
    rayMean (SsqF M) ≤ (2 * U) ^ 2 * rayMean (DsqF n) := by
  rw [← rayMean_const_mul]
  refine rayMean_mono (SsqF_cont hM) (continuous_const.mul (DsqF_cont hn)) (fun θ t ht => ?_)
  have hz := ray_in_disc (θ := θ) ht
  have hu := Real.cos_sq_add_sin_sq θ
  exact lemma44_ii _ (Real.cos θ) (Real.sin θ) t hu _ _ U (hnn _ hz) (heig _ hz)
    (hU t _ _ ht hu)

/-- **Lemma 4.4 (ii), integrated:** `‖S(M)‖₂ ≤ 2Uη`. -/
theorem lemma44_ii_int_sqrt (M : ℝ × ℝ → Sym3) (n : ℝ × ℝ → V3) (μ : ℝ × ℝ → ℝ) (U : ℝ)
    (hU0 : 0 ≤ U) (hM : CS M) (hn : CV n)
    (hnn : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → nsq (n z) = 1)
    (heig : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → mv (M z) (n z) = smul (μ z) (n z))
    (hU : ∀ t u0 u1 : ℝ, |t| ≤ 1 → u0 ^ 2 + u1 ^ 2 = 1 → ∀ w : V3,
      nsq (mv (M (t * u0, t * u1)) (piU u0 u1 w)) ≤ U ^ 2 * nsq w) :
    Real.sqrt (rayMean (SsqF M)) ≤ 2 * U * Real.sqrt (rayMean (DsqF n)) := by
  have h := lemma44_ii_int M n μ U hM hn hnn heig hU
  calc Real.sqrt (rayMean (SsqF M)) ≤ Real.sqrt ((2 * U) ^ 2 * rayMean (DsqF n)) :=
        Real.sqrt_le_sqrt h
    _ = 2 * U * Real.sqrt (rayMean (DsqF n)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end EulerRouteAInt

#print axioms EulerRouteAInt.ptG_S
#print axioms EulerRouteAInt.ptG_R
#print axioms EulerRouteAInt.ptK_R
#print axioms EulerRouteAInt.Rsq_cont
#print axioms EulerRouteAInt.Ssq_cont
#print axioms EulerRouteAInt.tp_Gc
#print axioms EulerRouteAInt.tp_Gc2
#print axioms EulerRouteAInt.tp_Kc2
#print axioms EulerRouteAInt.hG_of_rho
#print axioms EulerRouteAInt.hK_of_rho
#print axioms EulerRouteAInt.hG_of_sigma
#print axioms EulerRouteAInt.lemma41_int
#print axioms EulerRouteAInt.lemma41_C14_int
#print axioms EulerRouteAInt.lemma42_int
#print axioms EulerRouteAInt.lemma44_i_int
#print axioms EulerRouteAInt.lemma44_i_int_sqrt
#print axioms EulerRouteAInt.lemma44_ii_int
#print axioms EulerRouteAInt.lemma44_ii_int_sqrt
