import Qgeo.Bernstein
import Qgeo.BernsteinMatrix
import Qgeo.BernsteinFirst

/-!
# Lemma `lem:bernsteinmatrix` for every multi-index

Paper: `qgeo/paper/main.tex`, Lemma `lem:bernsteinmatrix` (lines 685 to 690): for every
multi-index `α ≠ 0` and every `k`, `‖∂^α H(k)‖ ≤ d^{|α|} W/2` (operator norm).

Partial derivatives are Mathlib's `iteratedDeriv`: `∂ₓ^i ∂ᵧ^j f (x, y)` is
`iteratedDeriv i (fun s => iteratedDeriv j (fun t => f s t) y) x` (first `j` derivatives in the
second variable, then `i` in the first). For the box polynomials here the other order gives the
same value (both equal the box polynomial with coefficients `(im)^i (in)^j c m n`), but that
equality is not stated.

## Results

* `bernstein_box_all` (scalar, all orders, mixed included): a real box trigonometric polynomial
  `q(x, y) = ∑_{|m|,|n| ≤ d} Re(c m n e^{i(mx + ny)})` with `lo ≤ q ≤ hi` on `ℝ²` has
  `|∂ₓ^i ∂ᵧ^j q| ≤ d^{i+j} (hi − lo)/2` at every point, for all `(i, j) ≠ (0, 0)`.
* `gform_pd_abs_le` (matrix, quadratic form): for `boxE d C` with numerical range of every `H(k)` in
  one fixed interval `[a, a + W]`: `|⟨u, ∂ₓ^i ∂ᵧ^j H(k) u⟩| ≤ d^{i+j} W/2 ‖u‖²`.
* `opNorm_pd_le` (matrix, operator norm, the paper's statement): if moreover every `H(k)` is
  Hermitian and `0 ≤ W`, then `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2`.
* Corollaries in the shapes of the existing files: `opNorm_dxdy_le` (`∂ₓ∂ᵧ` with plain `deriv`,
  `d² W/2`), `opNorm_d2x_le`, `opNorm_d2y_le` (pure second partials, `BernsteinMatrix.d2x/d2y`),
  `gform_dxdy_abs_le`.
* Sharpness: `mixed_sharp`: `q = cos(d x + d y)` (`lo = −1`, `hi = 1`) satisfies all hypotheses of
  `bernstein_box_all` and `|∂ₓ∂ᵧ q(0,0)| = d² = d^{1+1}(hi − lo)/2`, for every `d`.
  `Ccos_d2x_opNorm_sharp`: `H = cos x` attains `‖∂ₓ²H(0)‖ = d² W/2 = 1`.
  Non-vacuity of the matrix theorems: `matrix_nonvacuous` (`H = cos x`).

## Proof (how the paper's "one variable at a time, `|α|` times" goes)

Derivatives of box polynomials are box polynomials of the same range (`sx`, `sy` on the
coefficients). Step 1 (`step_fst`, `step_snd`): first order Bernstein in range form
(`BernsteinFirst.deriv_abs_le_of_trig_range`) along each line gives `|∂ₓ g| ≤ d (hi − lo)/2` on all
of `ℝ²`. Every further step is fed the sup bound of the previous derivative on the whole plane, as
the symmetric interval `[−d^k R, d^k R]`, `R = (hi − lo)/2`, and returns `d · d^k R` (`iter_fst`,
`iter_snd`). Only the first step uses the original range. Mathematically, a pure partial `∂ₓ^i`
at `k` needs the original bound only on the `x` line through `k` (all its iterates are one variable
trigonometric polynomials on that line). A mixed partial `∂ₓ^i ∂ᵧ^j` at `k` needs the bound of
`∂ᵧ^j` at every point of the `x` line through `k`, hence the original bound on every `y` line
through that line, i.e. on the whole plane. The Lean proof uses the whole plane bound throughout.

## Stays on paper / differences

* The model is the box `|m|, |n| ≤ d` of `BernsteinMatrix.boxE`; "range `d`" in the paper is read
  as frequencies at most `d` in each variable.
* The operator norm form takes `0 ≤ W` (needed only for `N = 0`, as in `BernsteinFirst`).
* The width hypothesis `hW` is a bound on the numerical range `Re⟨u, H(k)u⟩` for all `k`, `u`. For
  Hermitian `H(k)` this is equivalent to the paper's "spectrum in one fixed interval of length `W`";
  that equivalence (spectral theorem) is not formalised here.
* Only one order of partials is stated (`y` derivatives inside, `x` outside); the paper's `∂^α` is
  order free. Hermiticity of `∂^α H(k)`, asserted in the paper's proof, is proved here.
* Sharpness is shown for `∂ₓ∂ᵧ` (scalar, every `d`) and `∂ₓ²` (matrix, `d = 1`); not claimed for
  other orders in Lean (on paper `cos(d(x + y))` gives equality for every even `i + j` at `0`).
-/

namespace Qgeo.BernsteinAll

open Finset Matrix Qgeo.Bernstein Qgeo.BernsteinMatrix Qgeo.BernsteinFirst
open scoped InnerProductSpace

noncomputable section

/-! ## 1. Scalar box polynomials and their derivatives -/

/-- Real box trigonometric polynomial `∑_{|m|,|n| ≤ d} Re(c m n e^{i(mx + ny)})` (same text as the
hypothesis `hf` of `Bernstein.box_second_partials_le` and the right side of `qL_boxE`). -/
def boxR (d : ℕ) (c : ℤ → ℤ → ℂ) (x y : ℝ) : ℝ :=
  ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
    (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re

/-- Coefficients of `∂ₓ`. -/
def sx (c : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ := fun m n => Complex.I * (m : ℂ) * c m n

/-- Coefficients of `∂ᵧ`. -/
def sy (c : ℤ → ℤ → ℂ) : ℤ → ℤ → ℂ := fun m n => Complex.I * (n : ℂ) * c m n

/-- `∂ₓ^i ∂ᵧ^j f (x, y)` with Mathlib's `iteratedDeriv`. -/
def pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i j : ℕ) (f : ℝ → ℝ → E)
    (x y : ℝ) : E :=
  iteratedDeriv i (fun s => iteratedDeriv j (fun t => f s t) y) x

theorem hasDerivAt_boxR_fst (d : ℕ) (c : ℤ → ℤ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t => boxR d c t y) (boxR d (sx c) x y) x := by
  unfold boxR
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  have h := (hasDerivAt_mode_fst m n y x).const_mul (c m n)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have e : sx c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))
      = c m n * (Complex.I * (m : ℂ) *
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))) := by
    simp only [sx]; ring
  have h3 : HasDerivAt
      (fun t : ℝ => (c m n * Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ) + (n : ℂ) * (y : ℂ)))).re)
      ((sx c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re) x := by
    rw [e]
    exact h2
  exact h3

theorem hasDerivAt_boxR_snd (d : ℕ) (c : ℤ → ℤ → ℂ) (x y : ℝ) :
    HasDerivAt (fun t => boxR d c x t) (boxR d (sy c) x y) y := by
  unfold boxR
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  have h := (hasDerivAt_mode_snd m n x y).const_mul (c m n)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h
  have e : sy c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))
      = c m n * (Complex.I * (n : ℂ) *
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))) := by
    simp only [sy]; ring
  have h3 : HasDerivAt
      (fun t : ℝ => (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (t : ℂ)))).re)
      ((sy c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re) y := by
    rw [e]
    exact h2
  exact h3

theorem deriv_boxR_fst (d : ℕ) (c : ℤ → ℤ → ℂ) (y : ℝ) :
    deriv (fun t => boxR d c t y) = fun x => boxR d (sx c) x y :=
  funext fun x => (hasDerivAt_boxR_fst d c x y).deriv

theorem deriv_boxR_snd (d : ℕ) (c : ℤ → ℤ → ℂ) (x : ℝ) :
    deriv (fun t => boxR d c x t) = fun y => boxR d (sy c) x y :=
  funext fun y => (hasDerivAt_boxR_snd d c x y).deriv

theorem iteratedDeriv_boxR_fst (d : ℕ) (y : ℝ) : ∀ (k : ℕ) (c : ℤ → ℤ → ℂ),
    iteratedDeriv k (fun t => boxR d c t y) = fun x => boxR d (sx^[k] c) x y := by
  intro k
  induction k with
  | zero => intro c; simp
  | succ k ih =>
    intro c
    rw [iteratedDeriv_succ', deriv_boxR_fst, ih (sx c), Function.iterate_succ_apply]

theorem iteratedDeriv_boxR_snd (d : ℕ) (x : ℝ) : ∀ (k : ℕ) (c : ℤ → ℤ → ℂ),
    iteratedDeriv k (fun t => boxR d c x t) = fun y => boxR d (sy^[k] c) x y := by
  intro k
  induction k with
  | zero => intro c; simp
  | succ k ih =>
    intro c
    rw [iteratedDeriv_succ', deriv_boxR_snd, ih (sy c), Function.iterate_succ_apply]

theorem pd_boxR (d : ℕ) (c : ℤ → ℤ → ℂ) (i j : ℕ) (x y : ℝ) :
    pd i j (boxR d c) x y = boxR d (sx^[i] (sy^[j] c)) x y := by
  unfold pd
  have h : (fun s => iteratedDeriv j (fun t => boxR d c s t) y)
      = fun s => boxR d (sy^[j] c) s y := by
    funext s
    rw [iteratedDeriv_boxR_snd]
  rw [h, iteratedDeriv_boxR_fst]

/-! ## 2. One step of Bernstein, and its iteration -/

/-- First step, range form, `x` direction: a bound `lo ≤ g ≤ hi` on all of `ℝ²` gives
`|∂ₓ g| ≤ d (hi − lo)/2` on all of `ℝ²`. -/
theorem step_fst (d : ℕ) (c : ℤ → ℤ → ℂ) (lo hi : ℝ)
    (h : ∀ x y : ℝ, lo ≤ boxR d c x y ∧ boxR d c x y ≤ hi) (x y : ℝ) :
    |boxR d (sx c) x y| ≤ (d : ℝ) * (hi - lo) / 2 := by
  obtain ⟨A, B, hAB⟩ := box_slice_fst d c y
  have hb := deriv_abs_le_of_trig_range (Icc (-(d : ℤ)) (d : ℤ) ×ˢ Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.1) A B (box_freq_fst d) (fun t => boxR d c t y) (fun t => hAB t) lo hi
    (fun t => (h t y).1) (fun t => (h t y).2) x
  rwa [(hasDerivAt_boxR_fst d c x y).deriv] at hb

/-- First step, range form, `y` direction. -/
theorem step_snd (d : ℕ) (c : ℤ → ℤ → ℂ) (lo hi : ℝ)
    (h : ∀ x y : ℝ, lo ≤ boxR d c x y ∧ boxR d c x y ≤ hi) (x y : ℝ) :
    |boxR d (sy c) x y| ≤ (d : ℝ) * (hi - lo) / 2 := by
  obtain ⟨A, B, hAB⟩ := box_slice_snd d c x
  have hb := deriv_abs_le_of_trig_range (Icc (-(d : ℤ)) (d : ℤ) ×ˢ Icc (-(d : ℤ)) (d : ℤ))
    (fun p : ℤ × ℤ => p.2) A B (box_freq_snd d) (fun t => boxR d c x t) (fun t => hAB t) lo hi
    (fun t => (h x t).1) (fun t => (h x t).2) y
  rwa [(hasDerivAt_boxR_snd d c x y).deriv] at hb

/-- Further steps, `x` direction: a sup bound `|g| ≤ B` on `ℝ²` gives `|∂ₓ^k g| ≤ d^k B`. Each
step feeds the previous sup bound as the interval `[−d^k B, d^k B]`. -/
theorem iter_fst (d : ℕ) (B : ℝ) : ∀ (k : ℕ) (c : ℤ → ℤ → ℂ), (∀ x y : ℝ, |boxR d c x y| ≤ B) →
    ∀ x y : ℝ, |boxR d (sx^[k] c) x y| ≤ (d : ℝ) ^ k * B := by
  intro k
  induction k with
  | zero => intro c h x y; simpa using h x y
  | succ k ih =>
    intro c h x y
    rw [Function.iterate_succ_apply']
    have hk := ih c h
    have hs := step_fst d (sx^[k] c) (-((d : ℝ) ^ k * B)) ((d : ℝ) ^ k * B)
      (fun x y => abs_le.mp (hk x y)) x y
    calc |boxR d (sx (sx^[k] c)) x y| ≤ _ := hs
      _ = (d : ℝ) ^ (k + 1) * B := by ring

/-- Further steps, `y` direction. -/
theorem iter_snd (d : ℕ) (B : ℝ) : ∀ (k : ℕ) (c : ℤ → ℤ → ℂ), (∀ x y : ℝ, |boxR d c x y| ≤ B) →
    ∀ x y : ℝ, |boxR d (sy^[k] c) x y| ≤ (d : ℝ) ^ k * B := by
  intro k
  induction k with
  | zero => intro c h x y; simpa using h x y
  | succ k ih =>
    intro c h x y
    rw [Function.iterate_succ_apply']
    have hk := ih c h
    have hs := step_snd d (sy^[k] c) (-((d : ℝ) ^ k * B)) ((d : ℝ) ^ k * B)
      (fun x y => abs_le.mp (hk x y)) x y
    calc |boxR d (sy (sy^[k] c)) x y| ≤ _ := hs
      _ = (d : ℝ) ^ (k + 1) * B := by ring

/-- Coefficient form of the scalar result. -/
theorem coeff_bound (d : ℕ) (c : ℤ → ℤ → ℂ) (lo hi : ℝ)
    (h : ∀ x y : ℝ, lo ≤ boxR d c x y ∧ boxR d c x y ≤ hi) (i j : ℕ) (hij : i + j ≠ 0)
    (x y : ℝ) :
    |boxR d (sx^[i] (sy^[j] c)) x y| ≤ (d : ℝ) ^ (i + j) * (hi - lo) / 2 := by
  cases j with
  | zero =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_zero_apply, Function.iterate_succ_apply]
    have h1 := iter_fst d ((d : ℝ) * (hi - lo) / 2) i' (sx c) (step_fst d c lo hi h) x y
    calc _ ≤ _ := h1
      _ = (d : ℝ) ^ (i' + 1 + 0) * (hi - lo) / 2 := by ring
  | succ j' =>
    rw [Function.iterate_succ_apply]
    have h1 := iter_snd d ((d : ℝ) * (hi - lo) / 2) j' (sy c) (step_snd d c lo hi h)
    have h2 := iter_fst d ((d : ℝ) ^ j' * ((d : ℝ) * (hi - lo) / 2)) i (sy^[j'] (sy c)) h1 x y
    calc _ ≤ _ := h2
      _ = (d : ℝ) ^ (i + (j' + 1)) * (hi - lo) / 2 := by ring

/-! ## 3. Scalar theorem, all orders -/

/-- **Bernstein's inequality for all partials of a two variable trigonometric polynomial**
(scalar core of Lemma `lem:bernsteinmatrix`, main.tex lines 685 to 690). A real trigonometric
polynomial `q` of degree at most `d` in each variable with `lo ≤ q ≤ hi` on `ℝ²` has
`|∂ₓ^i ∂ᵧ^j q (x, y)| ≤ d^{i+j} (hi − lo)/2` for every `(i, j) ≠ (0, 0)` and every point, the
partials being Mathlib's `iteratedDeriv`. -/
theorem bernstein_box_all (d : ℕ) (c : ℤ → ℤ → ℂ) (q : ℝ → ℝ → ℝ)
    (hq : ∀ x y : ℝ, q x y
      = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (lo hi : ℝ) (hlo : ∀ x y : ℝ, lo ≤ q x y) (hhi : ∀ x y : ℝ, q x y ≤ hi)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    |iteratedDeriv i (fun s => iteratedDeriv j (fun t => q s t) y) x|
      ≤ (d : ℝ) ^ (i + j) * (hi - lo) / 2 := by
  have hqe : q = boxR d c := funext fun x => funext fun y => hq x y
  subst hqe
  have hij' : i + j ≠ 0 := by
    intro h0
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hij rfl
  show |pd i j (boxR d c) x y| ≤ _
  rw [pd_boxR]
  exact coeff_bound d c lo hi (fun x y => ⟨hlo x y, hhi x y⟩) i j hij' x y

/-! ## 4. Sharpness of the scalar theorem for `∂ₓ∂ᵧ`: `q = cos(d x + d y)` -/

/-- Coefficients with one nonzero entry `w` at `(d, d)`. -/
def oneMode (d : ℕ) (w : ℂ) : ℤ → ℤ → ℂ := fun m n => if m = (d : ℤ) ∧ n = (d : ℤ) then w else 0

theorem boxR_of_single (d : ℕ) (c : ℤ → ℤ → ℂ)
    (hc : ∀ m n : ℤ, ¬(m = (d : ℤ) ∧ n = (d : ℤ)) → c m n = 0) (x y : ℝ) :
    boxR d c x y = (c d d * Complex.exp (Complex.I * (((d : ℤ) : ℂ) * (x : ℂ)
      + ((d : ℤ) : ℂ) * (y : ℂ)))).re := by
  unfold boxR
  have hd : (d : ℤ) ∈ Icc (-(d : ℤ)) (d : ℤ) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [Finset.sum_eq_single_of_mem (d : ℤ) hd]
  · rw [Finset.sum_eq_single_of_mem (d : ℤ) hd]
    intro n _ hn
    rw [hc d n (fun h' => hn h'.2), zero_mul, Complex.zero_re]
  · intro m _ hm
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hc m n (fun h' => hm h'.1), zero_mul, Complex.zero_re]

theorem single_vanish (d : ℕ) (w : ℂ) (m n : ℤ) (h : ¬(m = (d : ℤ) ∧ n = (d : ℤ))) :
    oneMode d w m n = 0 := by
  simp [oneMode, h]

theorem boxR_single (d : ℕ) (x y : ℝ) :
    boxR d (oneMode d 1) x y = Real.cos ((d : ℝ) * x + (d : ℝ) * y) := by
  rw [boxR_of_single d _ (single_vanish d 1)]
  have e1 : oneMode d 1 d d = 1 := by simp [oneMode]
  have e2 : Complex.I * (((d : ℤ) : ℂ) * (x : ℂ) + ((d : ℤ) : ℂ) * (y : ℂ))
      = (((d : ℝ) * x + (d : ℝ) * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, one_mul, e2, Complex.exp_ofReal_mul_I_re]

theorem mixed_value (d : ℕ) :
    boxR d (sx (sy (oneMode d 1))) 0 0 = -(d : ℝ) ^ 2 := by
  have hc : ∀ m n : ℤ, ¬(m = (d : ℤ) ∧ n = (d : ℤ)) → sx (sy (oneMode d 1)) m n = 0 := by
    intro m n h
    simp only [sx, sy, single_vanish d 1 m n h, mul_zero]
  rw [boxR_of_single d _ hc]
  have e1 : sx (sy (oneMode d 1)) d d = Complex.I * ((d : ℤ) : ℂ) * (Complex.I * ((d : ℤ) : ℂ) * 1) := by
    simp [sx, sy, oneMode]
  have e2 : Complex.I * ((d : ℤ) : ℂ) * (Complex.I * ((d : ℤ) : ℂ) * 1)
      * Complex.exp (Complex.I * (((d : ℤ) : ℂ) * ((0 : ℝ) : ℂ) + ((d : ℤ) : ℂ) * ((0 : ℝ) : ℂ)))
      = ((-(d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero, mul_zero, Complex.exp_zero]
    push_cast
    linear_combination ((d : ℂ) ^ 2) * Complex.I_sq
  rw [e1, e2, Complex.ofReal_re]

/-- **Sharpness and non-vacuity of `bernstein_box_all` for `∂ₓ∂ᵧ`** (main.tex line 686), every `d`:
`q(x, y) = cos(d x + d y)` (coefficient `1` at `(d, d)`, `lo = −1`, `hi = 1`) satisfies every
hypothesis, and `|∂ₓ∂ᵧ q (0, 0)| = d² = d^{1+1} (hi − lo)/2`. -/
theorem mixed_sharp (d : ℕ) :
    (∀ x y : ℝ, Real.cos ((d : ℝ) * x + (d : ℝ) * y)
      = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
        (oneMode d 1 m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re) ∧
    (∀ x y : ℝ, -1 ≤ Real.cos ((d : ℝ) * x + (d : ℝ) * y)) ∧
    (∀ x y : ℝ, Real.cos ((d : ℝ) * x + (d : ℝ) * y) ≤ 1) ∧
    ((1 : ℕ), (1 : ℕ)) ≠ (0, 0) ∧
    |iteratedDeriv 1 (fun s => iteratedDeriv 1
        (fun t => Real.cos ((d : ℝ) * s + (d : ℝ) * t)) 0) 0|
      = (d : ℝ) ^ (1 + 1) * (1 - -1) / 2 := by
  have hq : (fun x y : ℝ => Real.cos ((d : ℝ) * x + (d : ℝ) * y)) = boxR d (oneMode d 1) :=
    funext fun x => funext fun y => (boxR_single d x y).symm
  refine ⟨fun x y => (boxR_single d x y).symm, fun x y => Real.neg_one_le_cos _,
    fun x y => Real.cos_le_one _, by decide, ?_⟩
  show |pd 1 1 (fun x y : ℝ => Real.cos ((d : ℝ) * x + (d : ℝ) * y)) 0 0| = _
  rw [hq, pd_boxR, Function.iterate_one, Function.iterate_one, mixed_value, abs_neg,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg d) 2)]
  ring

/-! ## 5. Matrix form, quadratic form version -/

variable {N : ℕ}

theorem iteratedDeriv_boxE_fst (d : ℕ) (y : ℝ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    iteratedDeriv k (fun t => boxE d C t y) = fun x => boxE d (cx^[k] C) x y := by
  intro k
  induction k with
  | zero => intro C; simp
  | succ k ih =>
    intro C
    rw [iteratedDeriv_succ', deriv_boxE_fst, ih (cx C), Function.iterate_succ_apply]

theorem iteratedDeriv_boxE_snd (d : ℕ) (x : ℝ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    iteratedDeriv k (fun t => boxE d C x t) = fun y => boxE d (cy^[k] C) x y := by
  intro k
  induction k with
  | zero => intro C; simp
  | succ k ih =>
    intro C
    rw [iteratedDeriv_succ', deriv_boxE_snd, ih (cy C), Function.iterate_succ_apply]

theorem pd_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (i j : ℕ) (x y : ℝ) :
    iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x
      = boxE d (cx^[i] (cy^[j] C)) x y := by
  have h : (fun s => iteratedDeriv j (fun t => boxE d C s t) y)
      = fun s => boxE d (cy^[j] C) s y := by
    funext s
    rw [iteratedDeriv_boxE_snd]
  rw [h, iteratedDeriv_boxE_fst]

theorem qc_cx (u : Fin N → ℂ) (C : ℤ → ℤ → Ent N) :
    (fun m n => qc u (cx C m n)) = sx (fun m n => qc u (C m n)) := by
  funext m n
  simp only [cx, sx, map_smul, smul_eq_mul]

theorem qc_cy (u : Fin N → ℂ) (C : ℤ → ℤ → Ent N) :
    (fun m n => qc u (cy C m n)) = sy (fun m n => qc u (C m n)) := by
  funext m n
  simp only [cy, sy, map_smul, smul_eq_mul]

theorem qc_cx_iter (u : Fin N → ℂ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    (fun m n => qc u ((cx^[k] C) m n)) = sx^[k] (fun m n => qc u (C m n)) := by
  intro k
  induction k with
  | zero => intro C; rfl
  | succ k ih =>
    intro C
    rw [Function.iterate_succ_apply, ih (cx C), qc_cx u C, Function.iterate_succ_apply]

theorem qc_cy_iter (u : Fin N → ℂ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    (fun m n => qc u ((cy^[k] C) m n)) = sy^[k] (fun m n => qc u (C m n)) := by
  intro k
  induction k with
  | zero => intro C; rfl
  | succ k ih =>
    intro C
    rw [Function.iterate_succ_apply, ih (cy C), qc_cy u C, Function.iterate_succ_apply]

/-- Quadratic form bound for the coefficient form `boxE d (cx^[i] (cy^[j] C))`. -/
theorem gform_iter_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (i j : ℕ) (hij : i + j ≠ 0) (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (boxE d (cx^[i] (cy^[j] C)) x y)) u| ≤ (d : ℝ) ^ (i + j) * W / 2 * nsq u := by
  rw [gform_of, qL_boxE]
  change |boxR d (fun m n => qc u ((cx^[i] (cy^[j] C)) m n)) x y| ≤ _
  rw [qc_cx_iter u i (cy^[j] C), qc_cy_iter u j C]
  have hb := coeff_bound d (fun m n => qc u (C m n)) (a * nsq u) ((a + W) * nsq u)
    (fun x y => by
      have h := hW x y u
      rw [gform_of, qL_boxE] at h
      exact h) i j hij x y
  calc _ ≤ _ := hb
    _ = (d : ℝ) ^ (i + j) * W / 2 * nsq u := by ring

/-- **Lemma `lem:bernsteinmatrix`, quadratic form version, every `α = (i, j) ≠ 0`** (main.tex
lines 685 to 690): if the numerical range of every `H(k)` lies in one fixed interval
`[a, a + W]`, then `|⟨u, ∂ₓ^i ∂ᵧ^j H(k) u⟩| ≤ d^{i+j} W/2 ‖u‖²`. -/
theorem gform_pd_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x)) u|
      ≤ (d : ℝ) ^ (i + j) * W / 2 * nsq u := by
  have hij' : i + j ≠ 0 := by
    intro h0
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hij rfl
  rw [pd_boxE]
  exact gform_iter_abs_le d C a W hW i j hij' x y u

/-! ## 6. Operator norm form -/

theorem herm_cx (d : ℕ) (C : ℤ → ℤ → Ent N)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    (Matrix.of (boxE d (cx C) x y)).IsHermitian := by
  have h := isHermitian_dx d C hH x y
  unfold dx at h
  rwa [(hasDerivAt_boxE_fst d C x y).deriv] at h

theorem herm_cy (d : ℕ) (C : ℤ → ℤ → Ent N)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    (Matrix.of (boxE d (cy C) x y)).IsHermitian := by
  have h := isHermitian_dy d C hH x y
  unfold dy at h
  rwa [(hasDerivAt_boxE_snd d C x y).deriv] at h

theorem herm_cx_iter (d : ℕ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    (∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) →
    ∀ x y : ℝ, (Matrix.of (boxE d (cx^[k] C) x y)).IsHermitian := by
  intro k
  induction k with
  | zero => intro C hH; exact hH
  | succ k ih =>
    intro C hH
    rw [Function.iterate_succ_apply]
    exact ih (cx C) (herm_cx d C hH)

theorem herm_cy_iter (d : ℕ) : ∀ (k : ℕ) (C : ℤ → ℤ → Ent N),
    (∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) →
    ∀ x y : ℝ, (Matrix.of (boxE d (cy^[k] C) x y)).IsHermitian := by
  intro k
  induction k with
  | zero => intro C hH; exact hH
  | succ k ih =>
    intro C hH
    rw [Function.iterate_succ_apply]
    exact ih (cy C) (herm_cy d C hH)

/-- Operator norm bound for the coefficient form. -/
theorem opNorm_iter_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (i j : ℕ) (hij : i + j ≠ 0) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (boxE d (cx^[i] (cy^[j] C)) x y))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 := by
  refine opNorm_le_of_symm _ ?_ _
    (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) hW0) two_pos.le) ?_
  · exact Matrix.isSymmetric_toEuclideanLin_iff.2
      (herm_cx_iter d i (cy^[j] C) (herm_cy_iter d j C hH) x y)
  · intro v
    rw [re_inner_toEuclideanCLM, ← nsq_ofLp]
    exact gform_iter_abs_le d C a W hW i j hij x y _

/-- **Lemma `lem:bernsteinmatrix`** (main.tex lines 685 to 690), as printed, for every multi-index
`α = (i, j) ≠ 0`: for Hermitian `H(k)` whose numerical range (for Hermitian `H(k)`: spectrum) lies in one fixed
interval `[a, a + W]`,
`‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2` (operator norm on `EuclideanSpace ℂ (Fin N)`). `0 ≤ W` is needed
only for `N = 0`. -/
theorem opNorm_pd_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 := by
  have hij' : i + j ≠ 0 := by
    intro h0
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact hij rfl
  rw [pd_boxE]
  exact opNorm_iter_le d C a W hW0 hW hH i j hij' x y

/-! ## 7. The briefed minimum, in the shapes of the existing files -/

/-- **`α = (1, 1)`, quadratic form** (main.tex line 686), with plain `deriv`: `|⟨u, ∂ₓ∂ᵧH(k) u⟩| ≤ d² W/2 ‖u‖²`. -/
theorem gform_dxdy_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (deriv (fun s => deriv (fun t => boxE d C s t) y) x)) u|
      ≤ (d : ℝ) ^ 2 * W / 2 * nsq u := by
  have h := gform_pd_abs_le d C a W hW 1 1 (by decide) x y u
  simp only [iteratedDeriv_one] at h
  exact h

/-- **`α = (1, 1)`, operator norm** (main.tex line 686), with plain `deriv`: `‖∂ₓ∂ᵧH(k)‖ ≤ d² W/2`. -/
theorem opNorm_dxdy_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (deriv (fun s => deriv (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ 2 * W / 2 := by
  have h := opNorm_pd_le d C a W hW0 hW hH 1 1 (by decide) x y
  simp only [iteratedDeriv_one] at h
  exact h

/-- **`α = (2, 0)`, operator norm** (main.tex line 686; `BernsteinMatrix.d2x`): `‖∂ₓ²H(k)‖ ≤ d² W/2`. -/
theorem opNorm_d2x_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (d2x (boxE d C) x y))‖
      ≤ (d : ℝ) ^ 2 * W / 2 := by
  rw [d2x_boxE]
  exact opNorm_iter_le d C a W hW0 hW hH 2 0 (by decide) x y

/-- **`α = (0, 2)`, operator norm** (main.tex line 686; `BernsteinMatrix.d2y`): `‖∂ᵧ²H(k)‖ ≤ d² W/2`. -/
theorem opNorm_d2y_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (d2y (boxE d C) x y))‖
      ≤ (d : ℝ) ^ 2 * W / 2 := by
  rw [d2y_boxE]
  exact opNorm_iter_le d C a W hW0 hW hH 0 2 (by decide) x y

/-! ## 8. Non-vacuity and sharpness of the matrix forms -/

/-- **Non-vacuity** of every matrix theorem of this file: `H = cos x` (`N = 1`, `d = 1`,
`a = −1`, `W = 2`, `(i, j) = (1, 1)`) satisfies `0 ≤ W`, the width hypothesis, Hermiticity and
`(i, j) ≠ (0, 0)`. -/
theorem matrix_nonvacuous :
    ((1 : ℕ), (1 : ℕ)) ≠ (0, 0) ∧ (0 : ℝ) ≤ 2 ∧
    (∀ x y : ℝ, ∀ u : Fin 1 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (-1 + 2) * nsq u) ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 Ccos x y)).IsHermitian) :=
  ⟨by decide, by norm_num, Ccos_width, Ccos_hermitian⟩

/-- **Sharpness** of `opNorm_d2x_le`: for `H = cos x`, `‖∂ₓ²H(0)‖ = 1 = d² W/2`. -/
theorem Ccos_d2x_opNorm_sharp :
    ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) (Matrix.of (d2x (boxE 1 Ccos) 0 0))‖
      = ((1 : ℕ) : ℝ) ^ 2 * 2 / 2 := by
  refine le_antisymm ?_ ?_
  · exact opNorm_d2x_le 1 Ccos (-1) 2 (by norm_num) Ccos_width Ccos_hermitian 0 0
  · obtain ⟨v, hv0⟩ : ∃ v : EuclideanSpace ℂ (Fin 1), WithLp.ofLp v = fun _ => (1 : ℂ) :=
      ⟨WithLp.toLp 2 (fun _ => (1 : ℂ)), rfl⟩
    have hr := (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
      (Matrix.of (d2x (boxE 1 Ccos) 0 0))).rayleighQuotient_le_norm v
    have hv : ‖v‖ ^ 2 = 1 := by
      rw [← nsq_ofLp, hv0, nsq_one]
      simp
    have hq : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
        (Matrix.of (d2x (boxE 1 Ccos) 0 0))).rayleighQuotient v = -1 := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        re_inner_toEuclideanCLM, hv, div_one, gform_d2x_Ccos, nsq_ofLp, hv]
    rw [hq] at hr
    have e : ((1 : ℕ) : ℝ) ^ 2 * 2 / 2 = |(-1 : ℝ)| := by norm_num
    rw [e]
    exact hr

end

end Qgeo.BernsteinAll

#print axioms Qgeo.BernsteinAll.bernstein_box_all
#print axioms Qgeo.BernsteinAll.mixed_sharp
#print axioms Qgeo.BernsteinAll.gform_pd_abs_le
#print axioms Qgeo.BernsteinAll.opNorm_pd_le
#print axioms Qgeo.BernsteinAll.gform_dxdy_abs_le
#print axioms Qgeo.BernsteinAll.opNorm_dxdy_le
#print axioms Qgeo.BernsteinAll.opNorm_d2x_le
#print axioms Qgeo.BernsteinAll.opNorm_d2y_le
#print axioms Qgeo.BernsteinAll.matrix_nonvacuous
#print axioms Qgeo.BernsteinAll.Ccos_d2x_opNorm_sharp
