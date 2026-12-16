import Qgeo.SymMain

/-!
# Range one: the normal form, the scaling of `J`, and display (appK:31) in the original variables

Paper: `qgeo/paper/app_kappa1.tex`, Section `appK:sec:normal`, lines 97 to 113 and 146 to 158.
Definitions: `Qgeo/SymDefs.lean` only (`RangeOne`, `Q`, `J`, `pA`, `pN`, `dz`, `dzb`, `pbar`).
Partial derivatives are Mathlib's `deriv` of the one variable slices; the mixed derivative
`∂ₓ∂ᵧ f(0,0)` is taken as `deriv (fun x => deriv (fun y => f x y) 0) 0` (first in `y`, then in `x`).

* `normal_form_iff` (lines 101 to 105): a real range one `f` satisfies the six conditions
  `f(0) = 0`, `∇f(0) = 0`, `Hess f(0) = I` iff `f = pN A s₁ s₂` for some real `A, s₁, s₂`.
* `J_smul`, `J_scale`, `pbar_smul` (line 109): `J(c q, a p) = (|c|²/a²) J(q, p)` and
  `max (a p) = a max p`. No boundedness hypothesis is needed for `pbar` (Mathlib's
  `Real.sSup_smul_of_nonneg` holds for every set), and `c ≠ 0` is not needed for `J`.
* `reduced_bound_original` (display (appK:31) at lines 109 to 112, the consequences at lines 146 to
  158, and `Qgeo.Sym.reduced_bound_normal`): for `f ≥ 0` of range one with
  `f(0) = 0`, `∇f(0) = 0`, `Hess f(0) = a I`, `a > 0`, and `q` of range one with `q(0) = 0`,
  `∂_z̄ q(0) = 0`, `ℓ = |∂_z q(0)| > 0`:
  `(a p̄_f/(π ℓ²)) J(q, f) ≥ 31/48`, where `p̄_f = max f`. With `max f = 1` this is
  `a J(q,f)/(π ℓ²) ≥ 31/48`.

What stays on paper: Proposition `appK:R` (that the limit pair `(q, f)` of a band sequence has
these properties and `𝓛 ≥ a J(q,f)/(π ℓ²)`), the translation `k₀ = 0`, and Steps 1 and 2 of
Lemma `appK:A0`, whose conclusion `∇q(π, π) = 0` is the hypothesis `h0` in the degenerate case
`f = a p⁽⁰⁾` (exactly the case `A = 0`, `(s₁, s₂) = 0` of `reduced_bound_normal`).
-/

noncomputable section

namespace Qgeo.Sym

open Real MeasureTheory
open scoped ENNReal Pointwise

/-! ## Real nine term sums -/

/-- The real version of `T9`. -/
def R9 (e : Fin 9 → ℝ) (x y : ℝ) : ℝ :=
  e 0 + e 1 * Real.cos x + e 2 * Real.cos y + e 3 * (Real.cos x * Real.cos y)
    + e 4 * Real.sin x + e 5 * Real.sin y + e 6 * (Real.sin x * Real.cos y)
    + e 7 * (Real.cos x * Real.sin y) + e 8 * (Real.sin x * Real.sin y)

/-- Coefficients of `∂_x R9 e`. -/
def rX (e : Fin 9 → ℝ) : Fin 9 → ℝ := ![0, e 4, 0, e 6, -e 1, 0, -e 3, e 8, -e 7]

/-- Coefficients of `∂_y R9 e`. -/
def rY (e : Fin 9 → ℝ) : Fin 9 → ℝ := ![0, 0, e 5, e 7, 0, -e 2, e 8, -e 3, -e 6]

theorem hasDerivAt_R9_x (e : Fin 9 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s => R9 e s y) (R9 (rX e) x y) x := by
  have hc := Real.hasDerivAt_cos x
  have hs := Real.hasDerivAt_sin x
  have h := ((((((((hasDerivAt_const x (e 0)).add (hc.const_mul (e 1))).add
    (hasDerivAt_const x (e 2 * Real.cos y))).add
    ((hc.mul_const (Real.cos y)).const_mul (e 3))).add (hs.const_mul (e 4))).add
    (hasDerivAt_const x (e 5 * Real.sin y))).add
    ((hs.mul_const (Real.cos y)).const_mul (e 6))).add
    ((hc.mul_const (Real.sin y)).const_mul (e 7))).add
    ((hs.mul_const (Real.sin y)).const_mul (e 8))
  convert h using 1
  · funext s; simp only [R9, Pi.add_apply]
  · simp only [R9, rX, Matrix.cons_val]; ring

theorem hasDerivAt_R9_y (e : Fin 9 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s => R9 e x s) (R9 (rY e) x y) y := by
  have hc := Real.hasDerivAt_cos y
  have hs := Real.hasDerivAt_sin y
  have h := ((((((((hasDerivAt_const y (e 0)).add
    (hasDerivAt_const y (e 1 * Real.cos x))).add (hc.const_mul (e 2))).add
    ((hc.const_mul (Real.cos x)).const_mul (e 3))).add
    (hasDerivAt_const y (e 4 * Real.sin x))).add (hs.const_mul (e 5))).add
    ((hc.const_mul (Real.sin x)).const_mul (e 6))).add
    ((hs.const_mul (Real.cos x)).const_mul (e 7))).add
    ((hs.const_mul (Real.sin x)).const_mul (e 8))
  convert h using 1
  · funext s; simp only [R9, Pi.add_apply]
  · simp only [R9, rY, Matrix.cons_val]; ring

theorem deriv_R9_x (e : Fin 9 → ℝ) (y : ℝ) :
    deriv (fun s => R9 e s y) = fun x => R9 (rX e) x y :=
  funext fun x => (hasDerivAt_R9_x e x y).deriv

theorem deriv_R9_y (e : Fin 9 → ℝ) (x : ℝ) :
    deriv (fun s => R9 e x s) = fun y => R9 (rY e) x y :=
  funext fun y => (hasDerivAt_R9_y e x y).deriv

theorem R9_zero (e : Fin 9 → ℝ) : R9 e 0 0 = e 0 + e 1 + e 2 + e 3 := by
  simp only [R9, Real.cos_zero, Real.sin_zero]; ring

/-- The six quantities at the origin, for a real nine term sum. -/
theorem R9_conds (e : Fin 9 → ℝ) :
    R9 e 0 0 = e 0 + e 1 + e 2 + e 3 ∧
    deriv (fun x => R9 e x 0) 0 = e 4 + e 6 ∧
    deriv (fun y => R9 e 0 y) 0 = e 5 + e 7 ∧
    deriv (fun x => deriv (fun t => R9 e t 0) x) 0 = -(e 1 + e 3) ∧
    deriv (fun y => deriv (fun t => R9 e 0 t) y) 0 = -(e 2 + e 3) ∧
    deriv (fun x => deriv (fun y => R9 e x y) 0) 0 = e 8 := by
  refine ⟨R9_zero e, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [deriv_R9_x, deriv_R9_y, R9_zero, rX, rY, Matrix.cons_val] <;> ring

theorem re_T9 (d : Fin 9 → ℂ) (x y : ℝ) : (T9 d x y).re = R9 (fun i => (d i).re) x y := by
  simp only [T9, R9, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem ofReal_R9 (e : Fin 9 → ℝ) (x y : ℝ) :
    ((R9 e x y : ℝ) : ℂ) = T9 (fun i => (e i : ℂ)) x y := by
  simp only [R9, T9]; push_cast; ring

theorem rangeOne_R9 (e : Fin 9 → ℝ) : RangeOne (fun x y => ((R9 e x y : ℝ) : ℂ)) :=
  (rangeOne_iff _).2 ⟨fun i => (e i : ℂ), funext fun x => funext fun y => ofReal_R9 e x y⟩

/-- Coefficients of the normal form. -/
def eN (A s₁ s₂ : ℝ) : Fin 9 → ℝ := ![A + 1, -A, -A, A - 1, s₁, s₂, -s₁, -s₂, 0]

theorem pN_eq_R9 (A s₁ s₂ x y : ℝ) : pN A s₁ s₂ x y = R9 (eN A s₁ s₂) x y := by
  simp only [pN, pA, R9, eN, Matrix.cons_val]; ring

theorem rangeOne_pN (A s₁ s₂ : ℝ) : RangeOne (fun x y => ((pN A s₁ s₂ x y : ℝ) : ℂ)) := by
  simpa only [pN_eq_R9] using rangeOne_R9 (eN A s₁ s₂)

theorem rangeOne_const_mul (K : ℂ) {g : ℝ → ℝ → ℂ} (hg : RangeOne g) :
    RangeOne (fun x y => K * g x y) := by
  obtain ⟨d, rfl⟩ := (rangeOne_iff g).1 hg
  refine (rangeOne_iff _).2 ⟨fun i => K * d i, funext fun x => funext fun y => ?_⟩
  simp only [T9]; ring

/-! ## Item 1: the normal form -/

/-- **Normal form** (`app_kappa1.tex`, lines 101 to 105). A real range one function `f` satisfies
`f(0,0) = 0`, `∂ₓf(0,0) = ∂ᵧf(0,0) = 0`, `∂ₓ²f(0,0) = ∂ᵧ²f(0,0) = 1`, `∂ₓ∂ᵧf(0,0) = 0` iff it is
the normal form `pN A s₁ s₂` for some real `A, s₁, s₂`. The paper's "nine coefficients, six linear
conditions" is the proof; nothing stays on paper. -/
theorem normal_form_iff {f : ℝ → ℝ → ℝ} (hf : RangeOne (fun x y => (f x y : ℂ))) :
    (f 0 0 = 0 ∧ deriv (fun x => f x 0) 0 = 0 ∧ deriv (fun y => f 0 y) 0 = 0 ∧
      deriv (fun x => deriv (fun t => f t 0) x) 0 = 1 ∧
      deriv (fun y => deriv (fun t => f 0 t) y) 0 = 1 ∧
      deriv (fun x => deriv (fun y => f x y) 0) 0 = 0) ↔
    ∃ A s₁ s₂ : ℝ, ∀ x y, f x y = pN A s₁ s₂ x y := by
  constructor
  · obtain ⟨d, hd⟩ := (rangeOne_iff _).1 hf
    obtain ⟨e, rfl⟩ : ∃ e, f = R9 e := by
      refine ⟨fun i => (d i).re, funext fun x => funext fun y => ?_⟩
      have h1 : ((f x y : ℝ) : ℂ) = T9 d x y := congrFun (congrFun hd x) y
      rw [← re_T9, ← h1, Complex.ofReal_re]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := R9_conds e
    rw [h0, h1, h2, h3, h4, h5]
    rintro ⟨c0, c1, c2, c3, c4, c5⟩
    refine ⟨-e 1, e 4, e 5, fun x y => ?_⟩
    simp only [R9, pN, pA]
    linear_combination c0 + c4 + (c3 - c4) * Real.cos y - c3 * (Real.cos x * Real.cos y)
      + c1 * (Real.sin x * Real.cos y) + c2 * (Real.cos x * Real.sin y)
      + c5 * (Real.sin x * Real.sin y)
  · rintro ⟨A, s₁, s₂, h⟩
    obtain rfl : f = R9 (eN A s₁ s₂) :=
      funext fun x => funext fun y => (h x y).trans (pN_eq_R9 A s₁ s₂ x y)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := R9_conds (eN A s₁ s₂)
    rw [h0, h1, h2, h3, h4, h5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [eN, Matrix.cons_val] <;> ring

/-- Non-vacuity of `normal_form_iff`: every normal form is real, of range one, and satisfies the
six conditions. -/
theorem normal_form_pN (A s₁ s₂ : ℝ) :
    pN A s₁ s₂ 0 0 = 0 ∧ deriv (fun x => pN A s₁ s₂ x 0) 0 = 0 ∧
      deriv (fun y => pN A s₁ s₂ 0 y) 0 = 0 ∧
      deriv (fun x => deriv (fun t => pN A s₁ s₂ t 0) x) 0 = 1 ∧
      deriv (fun y => deriv (fun t => pN A s₁ s₂ 0 t) y) 0 = 1 ∧
      deriv (fun x => deriv (fun y => pN A s₁ s₂ x y) 0) 0 = 0 :=
  (normal_form_iff (rangeOne_pN A s₁ s₂)).2 ⟨A, s₁, s₂, fun _ _ => rfl⟩

/-! ## Item 2: scaling -/

theorem dz_const_mul (K : ℂ) (g : ℝ → ℝ → ℂ) (x y : ℝ) :
    dz (fun x y => K * g x y) x y = K * dz g x y := by
  simp only [dz, deriv_const_mul_field]; ring

theorem dzb_const_mul (K : ℂ) (g : ℝ → ℝ → ℂ) (x y : ℝ) :
    dzb (fun x y => K * g x y) x y = K * dzb g x y := by
  simp only [dzb, deriv_const_mul_field]; ring

/-- `J(c q, a p) = (|c|²/a²) J(q, p)` for `a > 0` and every complex `c` (`app_kappa1.tex`,
line 109). -/
theorem J_smul {a : ℝ} (ha : 0 < a) (c : ℂ) (q : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ) :
    J (fun x y => c * q x y) (fun x y => a * p x y)
      = ENNReal.ofReal (‖c‖ ^ 2 / a ^ 2) * J q p := by
  have hset : {k : ℝ × ℝ | 0 < a * p k.1 k.2} = {k | 0 < p k.1 k.2} := by
    ext k; exact mul_pos_iff_of_pos_left ha
  have hfun : (fun x y => c * q x y / ((a * p x y : ℝ) : ℂ))
      = fun x y => (c / (a : ℂ)) * (q x y / (p x y : ℂ)) := by
    funext x y; push_cast; rw [mul_div_mul_comm]
  have key : ∀ x y, dz (fun x y => c * q x y / ((a * p x y : ℝ) : ℂ)) x y
      = (c / (a : ℂ)) * dz (fun x y => q x y / (p x y : ℂ)) x y := by
    intro x y; rw [hfun, dz_const_mul]
  have hc : ‖c / (a : ℂ)‖ ^ 2 = ‖c‖ ^ 2 / a ^ 2 := by
    rw [norm_div, Complex.norm_of_nonneg ha.le, div_pow]
  simp only [J]
  rw [hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun k => ?_
  rw [key, norm_mul, mul_pow, hc, ENNReal.ofReal_mul (p := ‖c‖ ^ 2 / a ^ 2) (by positivity)]

/-- The scaling as briefed, `J(q, f) = (ℓ²/a²) J(q̃, p)` of `app_kappa1.tex` line 109 read
backwards (`c ≠ 0` is not used). -/
theorem J_scale {a : ℝ} (ha : 0 < a) {c : ℂ} (_hc : c ≠ 0) (q : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ) :
    J (fun x y => c * q x y) (fun x y => a * p x y)
      = ENNReal.ofReal (‖c‖ ^ 2 / a ^ 2) * J q p :=
  J_smul ha c q p

/-- `max (a p) = a max p` for `a ≥ 0`; no boundedness hypothesis. This is `p̄ = 1/a` of
`app_kappa1.tex` line 101 (with `max f = 1`, `p = f/a`). -/
theorem pbar_smul {a : ℝ} (ha : 0 ≤ a) (p : ℝ → ℝ → ℝ) :
    pbar (fun x y => a * p x y) = a * pbar p := by
  simp only [pbar]
  have h : ((fun k : ℝ × ℝ => a * p k.1 k.2) '' square)
      = a • ((fun k : ℝ × ℝ => p k.1 k.2) '' square) := by
    rw [← Set.image_smul, Set.image_image]; rfl
  rw [h, Real.sSup_smul_of_nonneg ha, smul_eq_mul]

/-- Non-vacuity of `J_scale`: its hypotheses hold for `a = 1`, `c = 1`. -/
example : (0 : ℝ) < 1 ∧ (1 : ℂ) ≠ 0 := ⟨one_pos, one_ne_zero⟩

/-! ## Item 3: the reduced inequality in the original variables -/

/-- **Display (appK:31) with `reduced_bound_normal`, in the original variables.**
(`app_kappa1.tex`, lines 99 to 112 and 146 to 158.) Let `f` be real of range one, `f ≥ 0`,
`f(0) = 0`, `∇f(0) = 0`, `Hess f(0) = a I` with `a > 0`; let `q` be of range one with `q(0) = 0`,
`∂_z̄ q(0) = 0`, `∂_z q(0) ≠ 0`, `ℓ = |∂_z q(0)|`. Then `(a p̄_f/(π ℓ²)) J(q, f) ≥ 31/48`,
`p̄_f = max f`.

The proof is the paper's: `p = f/a` is a normal form `pN A s₁ s₂` (`normal_form_iff`),
`q̃ = q/∂_z q(0) ∈ 𝒬`, `J(q, f) = (ℓ²/a²) J(q̃, p)` and `p̄ = p̄_f/a` (`J_smul`, `pbar_smul`), then
`reduced_bound_normal`. Its clause `h0 : A = 0 → (s₁, s₂) = 0 → ∇q̃(π, π) = 0` becomes `h0`
below: `A = 0` and `(s₁, s₂) = 0` say exactly `p = p⁽⁰⁾ = pA 0`, i.e. `f = a p⁽⁰⁾`, and
`∇q̃(π, π) = 0` iff `∇q(π, π) = 0`. On paper this is the conclusion of Steps 1 and 2 of
Lemma `appK:A0`. -/
theorem reduced_bound_original {f : ℝ → ℝ → ℝ} (hf : RangeOne (fun x y => (f x y : ℂ)))
    (hfpos : ∀ x y, 0 ≤ f x y) (hf00 : f 0 0 = 0)
    (hfx : deriv (fun x => f x 0) 0 = 0) (hfy : deriv (fun y => f 0 y) 0 = 0)
    {a : ℝ} (ha : 0 < a)
    (hfxx : deriv (fun x => deriv (fun t => f t 0) x) 0 = a)
    (hfyy : deriv (fun y => deriv (fun t => f 0 t) y) 0 = a)
    (hfxy : deriv (fun x => deriv (fun y => f x y) 0) 0 = 0)
    {q : ℝ → ℝ → ℂ} (hq : RangeOne q) (hq0 : q 0 0 = 0) (hqb : dzb q 0 0 = 0)
    (hqz : dz q 0 0 ≠ 0)
    (h0 : (∀ x y, f x y = a * pA 0 x y) →
      deriv (fun s => q s π) π = 0 ∧ deriv (fun s => q π s) π = 0) :
    ENNReal.ofReal (31 / 48)
      ≤ ENNReal.ofReal (a * pbar f / (π * ‖dz q 0 0‖ ^ 2)) * J q f := by
  have ha0 : a ≠ 0 := ha.ne'
  -- `p = f / a` is a normal form
  have hpR : RangeOne (fun x y => ((a⁻¹ * f x y : ℝ) : ℂ)) := by
    have := rangeOne_const_mul ((a⁻¹ : ℝ) : ℂ) hf
    simpa only [Complex.ofReal_mul] using this
  obtain ⟨A, s₁, s₂, hp⟩ := (normal_form_iff (f := fun x y => a⁻¹ * f x y) hpR).1 (by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [deriv_const_mul_field, hf00, hfx, hfy, hfxx, hfyy, hfxy, mul_zero,
        inv_mul_cancel₀ ha0])
  obtain rfl : f = fun x y => a * pN A s₁ s₂ x y := by
    funext x y
    have h : a⁻¹ * f x y = pN A s₁ s₂ x y := hp x y
    rw [← h, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  -- `q̃ = q / ∂_z q(0)` is in `𝒬`
  obtain ⟨c, hc⟩ : ∃ c, dz q 0 0 = c := ⟨_, rfl⟩
  rw [hc] at hqz ⊢
  have hqt : (fun x y => c⁻¹ * q x y) ∈ Q := by
    refine ⟨rangeOne_const_mul _ hq, by simp only [hq0, mul_zero], ?_, ?_⟩
    · rw [dz_const_mul, hc, inv_mul_cancel₀ hqz]
    · rw [dzb_const_mul, hqb, mul_zero]
  have hJ : J q (fun x y => a * pN A s₁ s₂ x y)
      = ENNReal.ofReal (‖c‖ ^ 2 / a ^ 2) * J (fun x y => c⁻¹ * q x y) (pN A s₁ s₂) := by
    rw [← J_smul ha c]
    congr 1
    funext x y
    rw [← mul_assoc, mul_inv_cancel₀ hqz, one_mul]
  have hnn : ∀ x y, 0 ≤ pN A s₁ s₂ x y := fun x y => by
    have h : 0 ≤ a * pN A s₁ s₂ x y := hfpos x y
    exact nonneg_of_mul_nonneg_right h ha
  have hb := reduced_bound_normal hnn hqt (fun hA hs => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    subst hA
    obtain ⟨hx, hy⟩ := h0 fun x y => by simp only [pN_zero]
    refine ⟨?_, ?_⟩ <;> simp only [deriv_const_mul_field, hx, hy, mul_zero])
  rw [pbar_smul ha.le, hJ, ← mul_assoc,
    ← ENNReal.ofReal_mul' (q := ‖c‖ ^ 2 / a ^ 2) (by positivity)]
  have hl : 0 < ‖c‖ := norm_pos_iff.mpr hqz
  have heq : a * (a * pbar (pN A s₁ s₂)) / (π * ‖c‖ ^ 2) * (‖c‖ ^ 2 / a ^ 2)
      = pbar (pN A s₁ s₂) / π := by
    rw [div_mul_div_comm, div_eq_div_iff
      (mul_pos (mul_pos pi_pos (pow_pos hl 2)) (pow_pos ha 2)).ne' pi_pos.ne']
    ring
  rw [heq]
  exact hb

/-- In the instance below the premise of the degenerate clause holds. -/
theorem instance_clause_premise : ∀ x y, pN 0 0 0 x y = 1 * pA 0 x y := fun x y => by
  rw [pN_zero, one_mul]

/-- Non-vacuity of `reduced_bound_original`: `f = p⁽⁰⁾ = pN 0 0 0`, `a = 1`, `q = q_{1/2}`
satisfy every hypothesis together, including the premise and the conclusion of the
degenerate clause `h0` (`∇q_{1/2}(π, π) = 0`; the premise is `instance_clause_premise`). -/
theorem reduced_bound_original_instance :
    ENNReal.ofReal (31 / 48)
      ≤ ENNReal.ofReal (1 * pbar (pN 0 0 0) / (π * ‖dz (qb (1 / 2)) 0 0‖ ^ 2))
        * J (qb (1 / 2)) (pN 0 0 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := normal_form_pN 0 0 0
  obtain ⟨hR, hq0, hdz, hdzb⟩ := qb_mem_Q (1 / 2)
  refine reduced_bound_original (rangeOne_pN 0 0 0)
    (fun x y => by rw [pN_zero]; exact pA0_nonneg x y) h0 h1 h2 one_pos h3 h4 h5 hR hq0 hdzb
    (by rw [hdz]; exact one_ne_zero) (fun _ => ⟨?_, ?_⟩)
  · rw [qb_eq_T9, (hasDerivAt_T9_x _ π π).deriv]
    simp only [T9, dX, qbc, Matrix.cons_val, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  · rw [qb_eq_T9, (hasDerivAt_T9_y _ π π).deriv]
    simp only [T9, dY, qbc, Matrix.cons_val, Real.cos_pi, Real.sin_pi]
    push_cast; ring

end Qgeo.Sym

#print axioms Qgeo.Sym.normal_form_iff
#print axioms Qgeo.Sym.normal_form_pN
#print axioms Qgeo.Sym.J_smul
#print axioms Qgeo.Sym.J_scale
#print axioms Qgeo.Sym.pbar_smul
#print axioms Qgeo.Sym.reduced_bound_original
#print axioms Qgeo.Sym.reduced_bound_original_instance
