import Qgeo.SymDefs

/-!
# Range one profiles in the real basis, derivatives, the three symmetries

* `T9 d`: the nine products `{1, cos, sin}(k_x) × {1, cos, sin}(k_y)` with complex coefficients.
  `rangeOne_iff`: a function is of range one (exponential form of `SymDefs`) iff it is some `T9 d`.
* Slice derivatives of `T9 d` and of the normal form `pN`, and `∂_z(q/p)` where `p ≠ 0`.
* `σ₂ q(k) = -i q(𝓡k)`, `𝓡(k_x, k_y) = (-k_y, k_x)`, and `σ₃ q(k) = conj q(k_x, -k_y)`
  (proof of Lemma `appK:sym`); `∂_z(σ₂ f) = (∂_z f) ∘ 𝓡`, `∂_z(σ₃ f)(k) = conj (∂_z f)(k_x, -k_y)`,
  with no differentiability assumption.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory
open scoped ComplexConjugate ENNReal

/-! ## The real basis -/

/-- `d₀ + d₁ cos x + d₂ cos y + d₃ cos x cos y + d₄ sin x + d₅ sin y + d₆ sin x cos y
+ d₇ cos x sin y + d₈ sin x sin y`. -/
def T9 (d : Fin 9 → ℂ) (x y : ℝ) : ℂ :=
  d 0 + d 1 * (Real.cos x : ℂ) + d 2 * (Real.cos y : ℂ) + d 3 * ((Real.cos x : ℂ) * (Real.cos y : ℂ))
    + d 4 * (Real.sin x : ℂ) + d 5 * (Real.sin y : ℂ) + d 6 * ((Real.sin x : ℂ) * (Real.cos y : ℂ))
    + d 7 * ((Real.cos x : ℂ) * (Real.sin y : ℂ)) + d 8 * ((Real.sin x : ℂ) * (Real.sin y : ℂ))

/-- Coefficients of `∂_x T9 d`. -/
def dX (d : Fin 9 → ℂ) : Fin 9 → ℂ := ![0, d 4, 0, d 6, -d 1, 0, -d 3, d 8, -d 7]

/-- Coefficients of `∂_y T9 d`. -/
def dY (d : Fin 9 → ℂ) : Fin 9 → ℂ := ![0, 0, d 5, d 7, 0, -d 2, d 8, -d 3, -d 6]

theorem hasDerivAt_T9_x (d : Fin 9 → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => T9 d s y) (T9 (dX d) x y) x := by
  have hc := (Real.hasDerivAt_cos x).ofReal_comp
  have hs := (Real.hasDerivAt_sin x).ofReal_comp
  have h := ((((((((hasDerivAt_const x (d 0)).add (hc.const_mul (d 1))).add
    (hasDerivAt_const x (d 2 * (Real.cos y : ℂ)))).add
    ((hc.mul_const (Real.cos y : ℂ)).const_mul (d 3))).add (hs.const_mul (d 4))).add
    (hasDerivAt_const x (d 5 * (Real.sin y : ℂ)))).add
    ((hs.mul_const (Real.cos y : ℂ)).const_mul (d 6))).add
    ((hc.mul_const (Real.sin y : ℂ)).const_mul (d 7))).add
    ((hs.mul_const (Real.sin y : ℂ)).const_mul (d 8))
  convert h using 1
  · funext s; simp only [T9, Pi.add_apply]
  · simp only [T9, dX, Matrix.cons_val]; push_cast; ring

theorem hasDerivAt_T9_y (d : Fin 9 → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => T9 d x s) (T9 (dY d) x y) y := by
  have hc := (Real.hasDerivAt_cos y).ofReal_comp
  have hs := (Real.hasDerivAt_sin y).ofReal_comp
  have h := ((((((((hasDerivAt_const y (d 0)).add
    (hasDerivAt_const y (d 1 * (Real.cos x : ℂ)))).add (hc.const_mul (d 2))).add
    ((hc.const_mul (Real.cos x : ℂ)).const_mul (d 3))).add
    (hasDerivAt_const y (d 4 * (Real.sin x : ℂ)))).add (hs.const_mul (d 5))).add
    ((hc.const_mul (Real.sin x : ℂ)).const_mul (d 6))).add
    ((hs.const_mul (Real.cos x : ℂ)).const_mul (d 7))).add
    ((hs.const_mul (Real.sin x : ℂ)).const_mul (d 8))
  convert h using 1
  · funext s; simp only [T9, Pi.add_apply]
  · simp only [T9, dY, Matrix.cons_val]; push_cast; ring

theorem continuous_T9 (d : Fin 9 → ℂ) : Continuous fun k : ℝ × ℝ => T9 d k.1 k.2 := by
  unfold T9; fun_prop

/-! ## Exponential form ↔ real basis -/

theorem sum3 (f : ℤ → ℂ) : ∑ m ∈ ({-1, 0, 1} : Finset ℤ), f m = f (-1) + f 0 + f 1 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem expI (t : ℝ) : Complex.exp (Complex.I * t) = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

theorem expmn (m n : ℤ) (x y : ℝ) :
    Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))
      = ((Real.cos (m * x) : ℂ) + Complex.I * (Real.sin (m * x) : ℂ))
        * ((Real.cos (n * y) : ℂ) + Complex.I * (Real.sin (n * y) : ℂ)) := by
  rw [← expI, ← expI, ← Complex.exp_add]; congr 1; push_cast; ring

/-- The exponential sum in terms of the real basis. -/
def ofExp (c : ℤ → ℤ → ℂ) : Fin 9 → ℂ :=
  ![c 0 0, c 1 0 + c (-1) 0, c 0 1 + c 0 (-1),
    c 1 1 + c 1 (-1) + c (-1) 1 + c (-1) (-1),
    Complex.I * (c 1 0 - c (-1) 0), Complex.I * (c 0 1 - c 0 (-1)),
    Complex.I * (c 1 1 + c 1 (-1) - c (-1) 1 - c (-1) (-1)),
    Complex.I * (c 1 1 - c 1 (-1) + c (-1) 1 - c (-1) (-1)),
    -(c 1 1 - c 1 (-1) - c (-1) 1 + c (-1) (-1))]

theorem expSum_eq (c : ℤ → ℤ → ℂ) (x y : ℝ) :
    ∑ m ∈ ({-1, 0, 1} : Finset ℤ), ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))
      = T9 (ofExp c) x y := by
  simp only [sum3, expmn]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul,
    Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero]
  simp only [T9, ofExp, Matrix.cons_val, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination (c 1 1 - c 1 (-1) - c (-1) 1 + c (-1) (-1))
    * ((Real.sin x : ℂ) * (Real.sin y : ℂ)) * Complex.I_sq

/-- Exponential coefficients of `T9 d`. -/
def toExp (d : Fin 9 → ℂ) (m n : ℤ) : ℂ :=
  if m = 0 ∧ n = 0 then d 0
  else if n = 0 then (d 1 - m * Complex.I * d 4) / 2
  else if m = 0 then (d 2 - n * Complex.I * d 5) / 2
  else (d 3 - m * Complex.I * d 6 - n * Complex.I * d 7 - m * n * d 8) / 4

theorem ofExp_toExp (d : Fin 9 → ℂ) : ofExp (toExp d) = d := by
  funext i
  fin_cases i <;> simp [ofExp, toExp] <;> ring_nf <;> simp [Complex.I_sq]

theorem rangeOne_iff (q : ℝ → ℝ → ℂ) : RangeOne q ↔ ∃ d, q = T9 d := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨ofExp c, funext fun x => funext fun y => by rw [hc, expSum_eq]⟩
  · rintro ⟨d, rfl⟩
    exact ⟨toExp d, fun x y => by rw [expSum_eq, ofExp_toExp]⟩

/-! ## The normal form `p` and `∂_z(q/p)` -/

/-- `∂_x p`. -/
def pNx (A s₁ s₂ x y : ℝ) : ℝ :=
  A * Real.sin x + (1 - A) * Real.sin x * Real.cos y + s₁ * Real.cos x * (1 - Real.cos y)
    + s₂ * Real.sin y * Real.sin x

/-- `∂_y p`. -/
def pNy (A s₁ s₂ x y : ℝ) : ℝ :=
  A * Real.sin y + (1 - A) * Real.cos x * Real.sin y + s₁ * Real.sin x * Real.sin y
    + s₂ * Real.cos y * (1 - Real.cos x)

theorem hasDerivAt_pN_x (A s₁ s₂ x y : ℝ) :
    HasDerivAt (fun s => pN A s₁ s₂ s y) (pNx A s₁ s₂ x y) x := by
  have hc := Real.hasDerivAt_cos x
  have hs := Real.hasDerivAt_sin x
  have h := (((((hasDerivAt_const x (A + 1)).sub ((hc.add_const (Real.cos y)).const_mul A)).sub
    ((hc.mul_const (Real.cos y)).const_mul (1 - A))).add
    ((hs.mul_const (1 - Real.cos y)).const_mul s₁)).add
    (((hc.const_sub 1).const_mul (Real.sin y)).const_mul s₂))
  convert h using 1
  · funext s; simp only [pN, pA, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [pNx]; ring

theorem hasDerivAt_pN_y (A s₁ s₂ x y : ℝ) :
    HasDerivAt (fun s => pN A s₁ s₂ x s) (pNy A s₁ s₂ x y) y := by
  have hc := Real.hasDerivAt_cos y
  have hs := Real.hasDerivAt_sin y
  have h := (((((hasDerivAt_const y (A + 1)).sub ((hc.const_add (Real.cos x)).const_mul A)).sub
    ((hc.const_mul (Real.cos x)).const_mul (1 - A))).add
    (((hc.const_sub 1).const_mul (Real.sin x)).const_mul s₁)).add
    ((hs.mul_const (1 - Real.cos x)).const_mul s₂))
  convert h using 1
  · funext s; simp only [pN, pA, Pi.add_apply, Pi.sub_apply]; ring
  · simp only [pNy]; ring

theorem continuous_pN (A s₁ s₂ : ℝ) : Continuous fun k : ℝ × ℝ => pN A s₁ s₂ k.1 k.2 := by
  unfold pN pA; fun_prop

theorem continuous_pNx (A s₁ s₂ : ℝ) : Continuous fun k : ℝ × ℝ => pNx A s₁ s₂ k.1 k.2 := by
  unfold pNx; fun_prop

theorem continuous_pNy (A s₁ s₂ : ℝ) : Continuous fun k : ℝ × ℝ => pNy A s₁ s₂ k.1 k.2 := by
  unfold pNy; fun_prop

theorem pN_zero (A : ℝ) : pN A 0 0 = pA A := by
  funext x y; simp [pN]

theorem hasDerivAt_div {f : ℝ → ℂ} {p : ℝ → ℝ} {f' : ℂ} {p' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hp : HasDerivAt p p' x) (h0 : p x ≠ 0) :
    HasDerivAt (fun s => f s / (p s : ℂ)) ((f' * (p x : ℂ) - f x * (p' : ℂ)) / (p x : ℂ) ^ 2) x :=
  hf.div hp.ofReal_comp (by exact_mod_cast h0)

/-- The explicit value of `∂_z(T9 d / p)` where `p ≠ 0`. -/
def dzq (d : Fin 9 → ℂ) (A s₁ s₂ x y : ℝ) : ℂ :=
  ((T9 (dX d) x y - Complex.I * T9 (dY d) x y) * (pN A s₁ s₂ x y : ℂ)
      - T9 d x y * ((pNx A s₁ s₂ x y : ℂ) - Complex.I * (pNy A s₁ s₂ x y : ℂ)))
    / (2 * (pN A s₁ s₂ x y : ℂ) ^ 2)

theorem dz_div_T9 (d : Fin 9 → ℂ) (A s₁ s₂ x y : ℝ) (h0 : pN A s₁ s₂ x y ≠ 0) :
    dz (fun x y => T9 d x y / (pN A s₁ s₂ x y : ℂ)) x y = dzq d A s₁ s₂ x y := by
  unfold dz
  rw [(hasDerivAt_div (hasDerivAt_T9_x d x y) (hasDerivAt_pN_x A s₁ s₂ x y) h0).deriv,
    (hasDerivAt_div (hasDerivAt_T9_y d x y) (hasDerivAt_pN_y A s₁ s₂ x y) h0).deriv]
  have h0' : (pN A s₁ s₂ x y : ℂ) ≠ 0 := by exact_mod_cast h0
  unfold dzq
  field_simp
  ring

theorem measurable_dzq (d : Fin 9 → ℂ) (A s₁ s₂ : ℝ) :
    Measurable fun k : ℝ × ℝ => dzq d A s₁ s₂ k.1 k.2 := by
  have h1 := continuous_T9 (dX d)
  have h2 := continuous_T9 (dY d)
  have h3 := continuous_T9 d
  have hp := Complex.continuous_ofReal.comp (continuous_pN A s₁ s₂)
  have hx := Complex.continuous_ofReal.comp (continuous_pNx A s₁ s₂)
  have hy := Complex.continuous_ofReal.comp (continuous_pNy A s₁ s₂)
  have hnum : Continuous fun k : ℝ × ℝ =>
      ((T9 (dX d) k.1 k.2 - Complex.I * T9 (dY d) k.1 k.2) * (pN A s₁ s₂ k.1 k.2 : ℂ)
        - T9 d k.1 k.2 * ((pNx A s₁ s₂ k.1 k.2 : ℂ) - Complex.I * (pNy A s₁ s₂ k.1 k.2 : ℂ))) :=
    ((h1.sub (continuous_const.mul h2)).mul hp).sub (h3.mul (hx.sub (continuous_const.mul hy)))
  have hden : Continuous fun k : ℝ × ℝ => 2 * (pN A s₁ s₂ k.1 k.2 : ℂ) ^ 2 :=
    continuous_const.mul (hp.pow 2)
  exact hnum.measurable.div hden.measurable

/-! ## The symmetries -/

/-- `σ₂ f(k) = -i f(𝓡k)`, `𝓡(k_x, k_y) = (-k_y, k_x)`. -/
def σ2 (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -Complex.I * f (-y) x

/-- `σ₃ f(k) = conj f(k_x, -k_y)`. -/
def σ3 (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := conj (f x (-y))

theorem dz_σ2 (f : ℝ → ℝ → ℂ) (x y : ℝ) : dz (σ2 f) x y = dz f (-y) x := by
  unfold dz σ2
  rw [deriv_const_mul_field, deriv_const_mul_field]
  rw [deriv_comp_neg (fun s => f s x) y]
  linear_combination (-(deriv (fun s => f s x) (-y)) / 2) * Complex.I_sq

theorem dz_σ3 (f : ℝ → ℝ → ℂ) (x y : ℝ) : dz (σ3 f) x y = conj (dz f x (-y)) := by
  unfold dz σ3
  have h1 : deriv (fun s => conj (f s (-y))) x = conj (deriv (fun s => f s (-y)) x) := by
    simp only [starRingEnd_apply]
    exact deriv.star
  have h2 : deriv (fun s => conj (f x (-s))) y = conj (deriv (fun s => f x (-s)) y) := by
    simp only [starRingEnd_apply]
    exact deriv.star
  rw [h1, h2, deriv_comp_neg (fun s => f x s) y]
  simp only [map_div₀, map_sub, map_mul, map_neg, Complex.conj_I, map_ofNat]
  ring

end Qgeo.Sym
