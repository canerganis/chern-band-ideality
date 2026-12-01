import Qgeo.SymBasic

/-!
# The symmetry average (proof of Lemma `appK:sym`)

* `J_σ2`, `J_σ3`: `J(σ q, p) = J(q, p)` when `p` is invariant (measure preserving maps of the
  square; no periodicity is needed because `[-π, π]²` is mapped onto itself).
* `J_avg_le`: `J((q + q')/2, p) ≤ J(q, p)` if `J(q', p) = J(q, p)`, from the pointwise bound
  `|(a + b)/2|² ≤ (|a|² + |b|²)/2`. No finiteness is needed, `J` takes values in `[0, ∞]`.
* `exists_qb_le`: averaging over `σ₁ = σ₂²`, then `σ₂`, then `σ₃` sends every `q̃ ∈ 𝒬` to some
  `q_b`, and does not increase `J(·, p_A)`. This holds for every real `A`, including `A = 0`.
  If moreover `∇q̃(π, π) = 0`, then `b = 1/2`.

This replaces the existence of a minimiser and the description of `𝒬_fin` by Lemma `appK:L2`
in the paper's proof by convexity; the symmetry computation is the same.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory
open scoped ComplexConjugate ENNReal

/-! ## Measure preserving maps of the square -/

/-- `𝓡(k_x, k_y) = (-k_y, k_x)`. -/
def R (k : ℝ × ℝ) : ℝ × ℝ := (-k.2, k.1)

/-- `(k_x, k_y) ↦ (k_x, -k_y)`. -/
def Tr (k : ℝ × ℝ) : ℝ × ℝ := (k.1, -k.2)

theorem mp_R : MeasurePreserving R volume volume := by
  have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving (Prod.map (Neg.neg : ℝ → ℝ) (id : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  exact h2.comp h1

theorem mp_Tr : MeasurePreserving Tr volume volume := by
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact h2

/-- `𝓡` as a measurable equivalence. -/
def Req : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := R
  invFun k := (k.2, -k.1)
  left_inv k := by simp [R]
  right_inv k := by simp [R]
  measurable_toFun := measurable_snd.neg.prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk measurable_fst.neg

/-- The reflection as a measurable equivalence. -/
def Treq : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := Tr
  invFun := Tr
  left_inv k := by simp [Tr]
  right_inv k := by simp [Tr]
  measurable_toFun := measurable_fst.prodMk measurable_snd.neg
  measurable_invFun := measurable_fst.prodMk measurable_snd.neg

theorem me_R : MeasurableEmbedding R := Req.measurableEmbedding

theorem me_Tr : MeasurableEmbedding Tr := Treq.measurableEmbedding

theorem mem_square_neg {a b : ℝ} : (a, b) ∈ square ↔ (-a, b) ∈ square ∧ (a, -b) ∈ square := by
  simp only [square, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨by linarith, by linarith⟩, h3, h4⟩, ⟨h1, h2⟩, by linarith,
      by linarith⟩
  · rintro ⟨⟨_, h3, h4⟩, ⟨h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem preimage_R (p : ℝ → ℝ → ℝ) (hp : ∀ x y, p (-y) x = p x y) :
    R ⁻¹' (square ∩ {k | 0 < p k.1 k.2}) = square ∩ {k | 0 < p k.1 k.2} := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, R, hp]
  simp only [square, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨⟨h3, h4⟩, by linarith, by linarith⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨⟨by linarith, by linarith⟩, h1, h2⟩, h5⟩

theorem preimage_Tr (p : ℝ → ℝ → ℝ) (hp : ∀ x y, p x (-y) = p x y) :
    Tr ⁻¹' (square ∩ {k | 0 < p k.1 k.2}) = square ∩ {k | 0 < p k.1 k.2} := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Tr, hp]
  simp only [square, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨⟨h1, h2⟩, by linarith, by linarith⟩, h5⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨⟨h1, h2⟩, by linarith, by linarith⟩, h5⟩

/-! ## Invariance of `J` -/

theorem J_σ2 (f : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ) (hp : ∀ x y, p (-y) x = p x y) :
    J (σ2 f) p = J f p := by
  unfold J
  have hfun : (fun x y => σ2 f x y / (p x y : ℂ)) = σ2 (fun x y => f x y / (p x y : ℂ)) := by
    funext x y; simp only [σ2]; rw [hp]; ring
  rw [hfun]
  simp_rw [dz_σ2]
  have h := mp_R.setLIntegral_comp_preimage_emb me_R
    (fun k => ENNReal.ofReal (‖dz (fun x y => f x y / (p x y : ℂ)) k.1 k.2‖ ^ 2))
    (square ∩ {k | 0 < p k.1 k.2})
  rw [preimage_R p hp] at h
  exact h

theorem J_σ3 (f : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ) (hp : ∀ x y, p x (-y) = p x y) :
    J (σ3 f) p = J f p := by
  unfold J
  have hfun : (fun x y => σ3 f x y / (p x y : ℂ)) = σ3 (fun x y => f x y / (p x y : ℂ)) := by
    funext x y; simp only [σ3, map_div₀, Complex.conj_ofReal]; rw [hp]
  rw [hfun]
  simp_rw [dz_σ3, Complex.norm_conj]
  have h := mp_Tr.setLIntegral_comp_preimage_emb me_Tr
    (fun k => ENNReal.ofReal (‖dz (fun x y => f x y / (p x y : ℂ)) k.1 k.2‖ ^ 2))
    (square ∩ {k | 0 < p k.1 k.2})
  rw [preimage_Tr p hp] at h
  exact h

/-! ## Averaging does not increase `J` -/

/-- The average of two coefficient vectors. -/
def avgc (a e : Fin 9 → ℂ) : Fin 9 → ℂ := fun i => (a i + e i) / 2

/-- The set `{p > 0}` in the square. -/
def Spos (A s₁ s₂ : ℝ) : Set (ℝ × ℝ) := square ∩ {k | 0 < pN A s₁ s₂ k.1 k.2}

theorem measurableSet_Spos (A s₁ s₂ : ℝ) : MeasurableSet (Spos A s₁ s₂) :=
  (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_const (continuous_pN A s₁ s₂).measurable)

/-- `J(T9 d, p)` with the explicit integrand. -/
theorem J_T9 (d : Fin 9 → ℂ) (A s₁ s₂ : ℝ) :
    J (T9 d) (pN A s₁ s₂)
      = ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) := by
  unfold J
  refine setLIntegral_congr_fun (measurableSet_Spos A s₁ s₂) fun k hk => ?_
  rw [dz_div_T9 d A s₁ s₂ k.1 k.2 (ne_of_gt hk.2)]

theorem dzq_avg (a e : Fin 9 → ℂ) (A s₁ s₂ x y : ℝ) :
    dzq (avgc a e) A s₁ s₂ x y = (dzq a A s₁ s₂ x y + dzq e A s₁ s₂ x y) / 2 := by
  simp only [dzq, T9, dX, dY, avgc, Matrix.cons_val]
  ring

theorem norm_avg_sq (u v : ℂ) :
    ENNReal.ofReal (‖(u + v) / 2‖ ^ 2)
      ≤ ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (1 / 2)
        + ENNReal.ofReal (‖v‖ ^ 2) * ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  rw [norm_div, Complex.norm_two]
  have : (‖u + v‖ / 2) ^ 2 ≤ ((‖u‖ + ‖v‖) / 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem J_avg_le (A s₁ s₂ : ℝ) (a e : Fin 9 → ℂ)
    (h : J (T9 e) (pN A s₁ s₂) = J (T9 a) (pN A s₁ s₂)) :
    J (T9 (avgc a e)) (pN A s₁ s₂) ≤ J (T9 a) (pN A s₁ s₂) := by
  simp only [J_T9] at h ⊢
  simp_rw [dzq_avg]
  have hma : Measurable fun k : ℝ × ℝ =>
      ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2) * ENNReal.ofReal (1 / 2) :=
    ((((measurable_dzq a A s₁ s₂).norm.pow_const 2).ennreal_ofReal).mul_const _)
  calc ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖(dzq a A s₁ s₂ k.1 k.2 + dzq e A s₁ s₂ k.1 k.2) / 2‖ ^ 2)
      ≤ ∫⁻ k in Spos A s₁ s₂, (ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2) * ENNReal.ofReal (1 / 2)
          + ENNReal.ofReal (‖dzq e A s₁ s₂ k.1 k.2‖ ^ 2) * ENNReal.ofReal (1 / 2)) :=
        lintegral_mono fun k => norm_avg_sq _ _
    _ = (∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2)) * ENNReal.ofReal (1 / 2)
          + (∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq e A s₁ s₂ k.1 k.2‖ ^ 2))
            * ENNReal.ofReal (1 / 2) := by
        rw [lintegral_add_left' hma.aemeasurable, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq a A s₁ s₂ k.1 k.2‖ ^ 2) := by
        rw [h, ← mul_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-! ## The coefficients of the symmetric images -/

/-- `σ₁ = σ₂²`, `σ₁ q(k) = -q(-k)`. -/
def s1c (d : Fin 9 → ℂ) : Fin 9 → ℂ := ![-d 0, -d 1, -d 2, -d 3, d 4, d 5, d 6, d 7, -d 8]

def s2c (d : Fin 9 → ℂ) : Fin 9 → ℂ :=
  ![-Complex.I * d 0, -Complex.I * d 2, -Complex.I * d 1, -Complex.I * d 3, -Complex.I * d 5,
    Complex.I * d 4, -Complex.I * d 7, Complex.I * d 6, Complex.I * d 8]

def s3c (d : Fin 9 → ℂ) : Fin 9 → ℂ :=
  ![conj (d 0), conj (d 1), conj (d 2), conj (d 3), conj (d 4), -conj (d 5), conj (d 6),
    -conj (d 7), -conj (d 8)]

theorem σ2_σ2 (f : ℝ → ℝ → ℂ) : σ2 (σ2 f) = fun x y => -f (-x) (-y) := by
  funext x y
  simp only [σ2]
  linear_combination (f (-x) (-y)) * Complex.I_sq

theorem T9_s1c (d : Fin 9 → ℂ) : T9 (s1c d) = σ2 (σ2 (T9 d)) := by
  rw [σ2_σ2]; funext x y
  simp only [T9, s1c, Matrix.cons_val, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem T9_s2c (d : Fin 9 → ℂ) : T9 (s2c d) = σ2 (T9 d) := by
  funext x y
  simp only [T9, s2c, σ2, Matrix.cons_val, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem T9_s3c (d : Fin 9 → ℂ) : T9 (s3c d) = σ3 (T9 d) := by
  funext x y
  simp only [T9, s3c, σ3, Matrix.cons_val, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring

theorem pN00_R (A x y : ℝ) : pN A 0 0 (-y) x = pN A 0 0 x y := by
  simp only [pN, pA, Real.cos_neg]; ring

theorem pN00_Tr (A x y : ℝ) : pN A 0 0 x (-y) = pN A 0 0 x y := by
  simp only [pN, pA, Real.cos_neg, Real.sin_neg]; ring

theorem J_s1c (A : ℝ) (d : Fin 9 → ℂ) : J (T9 (s1c d)) (pN A 0 0) = J (T9 d) (pN A 0 0) := by
  rw [T9_s1c, J_σ2 _ _ (pN00_R A), J_σ2 _ _ (pN00_R A)]

theorem J_s2c (A : ℝ) (d : Fin 9 → ℂ) : J (T9 (s2c d)) (pN A 0 0) = J (T9 d) (pN A 0 0) := by
  rw [T9_s2c, J_σ2 _ _ (pN00_R A)]

theorem J_s3c (A : ℝ) (d : Fin 9 → ℂ) : J (T9 (s3c d)) (pN A 0 0) = J (T9 d) (pN A 0 0) := by
  rw [T9_s3c, J_σ3 _ _ (pN00_Tr A)]

/-- Coefficients of `q_b`. -/
def qbc (b : ℝ) : Fin 9 → ℂ :=
  ![0, 0, 0, 0, ((1 - b : ℝ) : ℂ), Complex.I * ((1 - b : ℝ) : ℂ), (b : ℂ), Complex.I * (b : ℂ), 0]

theorem qb_eq_T9 (b : ℝ) : qb b = T9 (qbc b) := by
  funext x y
  simp only [qb, T9, qbc, Matrix.cons_val]
  push_cast
  ring

/-- The three averages. -/
def avg3 (d : Fin 9 → ℂ) : Fin 9 → ℂ :=
  let d1 := avgc d (s1c d)
  let d2 := avgc d1 (s2c d1)
  avgc d2 (s3c d2)

theorem J_avg3_le (A : ℝ) (d : Fin 9 → ℂ) :
    J (T9 (avg3 d)) (pN A 0 0) ≤ J (T9 d) (pN A 0 0) := by
  unfold avg3
  simp only
  calc J (T9 (avgc (avgc (avgc d (s1c d)) (s2c (avgc d (s1c d))))
          (s3c (avgc (avgc d (s1c d)) (s2c (avgc d (s1c d))))))) (pN A 0 0)
      ≤ J (T9 (avgc (avgc d (s1c d)) (s2c (avgc d (s1c d))))) (pN A 0 0) :=
        J_avg_le A 0 0 _ _ (J_s3c A _)
    _ ≤ J (T9 (avgc d (s1c d))) (pN A 0 0) := J_avg_le A 0 0 _ _ (J_s2c A _)
    _ ≤ J (T9 d) (pN A 0 0) := J_avg_le A 0 0 _ _ (J_s1c A _)

/-- The average is `q_b` with `b = Re((d₆ - i d₇)/2)`, given `∂_z q̃(0) = 1`. -/
theorem avg3_eq (d : Fin 9 → ℂ) (hz : (d 4 + d 6 - Complex.I * (d 5 + d 7)) / 2 = 1) :
    avg3 d = qbc ((d 6 - Complex.I * d 7) / 2).re := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp at hre him
  funext i
  fin_cases i <;>
    simp [avg3, avgc, s1c, s2c, s3c, qbc, Complex.ext_iff, map_div₀, map_ofNat,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
    (try constructor) <;> linarith

/-! ## Lemma `appK:sym`, core -/

theorem dz_T9 (d : Fin 9 → ℂ) (x y : ℝ) :
    dz (T9 d) x y = (T9 (dX d) x y - Complex.I * T9 (dY d) x y) / 2 := by
  unfold dz; rw [(hasDerivAt_T9_x d x y).deriv, (hasDerivAt_T9_y d x y).deriv]

theorem dzb_T9 (d : Fin 9 → ℂ) (x y : ℝ) :
    dzb (T9 d) x y = (T9 (dX d) x y + Complex.I * T9 (dY d) x y) / 2 := by
  unfold dzb; rw [(hasDerivAt_T9_x d x y).deriv, (hasDerivAt_T9_y d x y).deriv]

theorem T9_dX_zero (d : Fin 9 → ℂ) : T9 (dX d) 0 0 = d 4 + d 6 := by
  simp [T9, dX]

theorem T9_dY_zero (d : Fin 9 → ℂ) : T9 (dY d) 0 0 = d 5 + d 7 := by
  simp [T9, dY]

theorem T9_dX_pi (d : Fin 9 → ℂ) : T9 (dX d) Real.pi Real.pi = d 6 - d 4 := by
  simp [T9, dX]; ring

theorem T9_dY_pi (d : Fin 9 → ℂ) : T9 (dY d) Real.pi Real.pi = d 7 - d 5 := by
  simp [T9, dY]; ring

/-- **Core of Lemma `appK:sym`** (for every real `A`): every `q̃ ∈ 𝒬` has some `b` with
`J(q_b, p_A) ≤ J(q̃, p_A)`; if `∇q̃(π, π) = 0`, then `b = 1/2`. -/
theorem exists_qb_le (A : ℝ) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    ∃ b : ℝ, J (qb b) (pA A) ≤ J q (pA A) ∧
      (deriv (fun s => q s Real.pi) Real.pi = 0 → deriv (fun s => q Real.pi s) Real.pi = 0 →
        b = 1 / 2) := by
  obtain ⟨hR, -, h1, -⟩ := hq
  obtain ⟨d, rfl⟩ := (rangeOne_iff q).1 hR
  rw [dz_T9, T9_dX_zero, T9_dY_zero] at h1
  refine ⟨((d 6 - Complex.I * d 7) / 2).re, ?_, ?_⟩
  · rw [← pN_zero, qb_eq_T9, ← avg3_eq d h1]
    exact J_avg3_le A d
  · intro hx hy
    rw [(hasDerivAt_T9_x d _ _).deriv, T9_dX_pi] at hx
    rw [(hasDerivAt_T9_y d _ _).deriv, T9_dY_pi] at hy
    have e6 : d 6 = d 4 := by linear_combination hx
    have e7 : d 7 = d 5 := by linear_combination hy
    have h2 : (d 6 - Complex.I * d 7) / 2 = 1 / 2 := by
      rw [e6, e7] at h1 ⊢; linear_combination h1 / 2
    rw [h2]; norm_num

end Qgeo.Sym
