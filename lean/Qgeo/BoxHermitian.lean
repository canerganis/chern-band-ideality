import Qgeo.BernsteinMatrix
import Qgeo.BernsteinFirst
import Qgeo.BernsteinAll

/-!
# Hermiticity from the hopping coefficients, and the order of mixed partials

Paper: `qgeo/paper/main.tex`, the model display `H(k) = ∑_{|R_x|,|R_y| ≤ d} c_R e^{ik·R}`,
`c_{−R} = c_R^†` (line 100), and Lemma `lem:bernsteinmatrix` (lines 685 to 690).

The model is `BernsteinMatrix.boxE d C`, `H(x, y) = ∑_{|m|,|n| ≤ d} e^{i(mx+ny)} C m n`.

## Results

1. Hermiticity from the coefficients.
   * `star_boxE` (no hypothesis): `conj (H(x,y)_{ji}) = ∑ e^{i(mx+ny)} conj (C (−m) (−n) j i)`,
     i.e. `H(x,y)ᴴ` is the box polynomial with coefficients `adjC C m n = C(−m,−n)ᴴ`.
   * `isHermitian_of_hermCoeff`: `C(−m,−n) = C(m,n)ᴴ` for `(m, n)` in the box (`HermCoeff`)
     implies `H(x, y)` Hermitian for every `(x, y)`. `HermCoeffAll` is the paper's display
     (all `R`); it implies `HermCoeff` (`hermCoeff_of_all`).
   * `hermCoeff_of_isHermitian` (converse) and `isHermitian_iff_hermCoeff`: Hermitian for all
     `(x, y)` iff `HermCoeff d C`. Coefficients outside the box play no role. Proof: Fourier
     uniqueness, one variable at a time, by integrating against `e^{−ikx}` over `[0, 2π]`
     (`integral_exp_int`, `trig_coeff_zero`, `box_coeff_zero`).
   * Restated bounds with the coefficient condition in place of `hH`: `opNorm_pd_le_coeff`,
     `opNorm_pd_le_hop` (paper's `c_{−R} = c_R^†`), `opNorm_dx_le_coeff`, `opNorm_dy_le_coeff`.
2. Order of the partials.
   * `pd_swap_boxE`: `∂ₓ^i ∂ᵧ^j H = ∂ᵧ^j ∂ₓ^i H` for `boxE` (both are the box polynomial with
     coefficients `(im)^i (in)^j C m n`; `cx` and `cy` commute, `cx_cy_iter`).
   * `gform_pd_swap_abs_le`, `opNorm_pd_swap_le`, `opNorm_pd_swap_le_coeff`: the bounds of
     `BernsteinAll` for the other order.
   * Any order at all: `dword w` applies one `deriv` per letter of a word `w : List Bool`
     (`true` = `∂ₓ`, `false` = `∂ᵧ`), in any interleaving. `dword_boxE`: the result only depends
     on the counts. `gform_dword_abs_le`, `opNorm_dword_le`, `opNorm_dword_le_coeff`:
     `‖∂^w H(k)‖ ≤ d^{|w|} W/2` for every nonempty word. So the paper's `∂^α` needs no convention.
3. Non-vacuity: `model_nonvacuous`. The two band model `H(x, y) = cos x σ_y + cos y σ_z`
   (`N = 2`, `d = 1`, `a = −2`, `W = 4`) satisfies all hypotheses of every theorem above together;
   its coefficients `C(±1, 0) = σ_y/2` are genuinely complex and off diagonal
   (`Cmod 1 0 0 1 = −i/2`). `model_mixed_le` applies `opNorm_pd_le_hop` to it.

## Stays on paper / differences
* The width hypothesis `hW` (numerical range in `[a, a + W]` for all `k`) is unchanged from
  `BernsteinMatrix`; its equivalence with "spectrum in `[a, a + W]`" for Hermitian `H(k)` is not
  formalised here. `0 ≤ W` stays (needed only for `N = 0`).
* The model is the box `|m|, |n| ≤ d`, as in `BernsteinMatrix`.
* The non-vacuity model does not claim sharpness of `W = 4` (the true width is `2√2`).
-/

namespace Qgeo.BoxHermitian

open Finset Matrix Qgeo.BernsteinMatrix Qgeo.BernsteinFirst Qgeo.BernsteinAll
open scoped InnerProductSpace

noncomputable section

variable {N : ℕ}

/-! ## 1. Entries, negation of the index, the adjoint coefficients -/

theorem boxE_entry (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) (i j : Fin N) :
    boxE d C x y i j = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * C m n i j := by
  unfold boxE
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem sum_box_neg {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℤ → M) :
    ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), f (-m) = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), f m := by
  refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _
    exact neg_neg m
  · intro m _
    exact neg_neg m
  · intro m _
    rfl

theorem star_mode (m n : ℤ) (x y : ℝ) :
    star (Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))))
      = Complex.exp (Complex.I * (((-m : ℤ) : ℂ) * (x : ℂ) + ((-n : ℤ) : ℂ) * (y : ℂ))) := by
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  ring

/-- Coefficients of `H(x, y)ᴴ`: `adjC C m n = C(−m, −n)ᴴ`. -/
def adjC (C : ℤ → ℤ → Ent N) : ℤ → ℤ → Ent N := fun m n i j => star (C (-m) (-n) j i)

/-- `H(x, y)ᴴ` is the box polynomial with coefficients `C(−m, −n)ᴴ` (no hypothesis). -/
theorem star_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) (i j : Fin N) :
    star (boxE d C x y j i) = boxE d (adjC C) x y i j := by
  rw [boxE_entry, boxE_entry]
  simp only [star_sum, star_mul']
  conv_lhs => rw [← sum_box_neg d]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_lhs => rw [← sum_box_neg d]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [star_mode]
  simp only [adjC, neg_neg]

/-! ## 2. The coefficient condition and the forward direction -/

/-- The paper's display `c_{−R} = c_R^†` (main.tex line 100), restricted to the box. -/
def HermCoeff (d : ℕ) (C : ℤ → ℤ → Ent N) : Prop :=
  ∀ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∀ n ∈ Icc (-(d : ℤ)) (d : ℤ),
    Matrix.of (C (-m) (-n)) = (Matrix.of (C m n))ᴴ

/-- The paper's display `c_{−R} = c_R^†` (main.tex line 100), for all `R`. -/
def HermCoeffAll (C : ℤ → ℤ → Ent N) : Prop :=
  ∀ m n : ℤ, Matrix.of (C (-m) (-n)) = (Matrix.of (C m n))ᴴ

theorem hermCoeff_of_all (d : ℕ) (C : ℤ → ℤ → Ent N) (h : HermCoeffAll C) : HermCoeff d C :=
  fun m _ n _ => h m n

theorem hermCoeff_apply {d : ℕ} {C : ℤ → ℤ → Ent N} (hC : HermCoeff d C) {m n : ℤ}
    (hm : m ∈ Icc (-(d : ℤ)) (d : ℤ)) (hn : n ∈ Icc (-(d : ℤ)) (d : ℤ)) (i j : Fin N) :
    C (-m) (-n) i j = star (C m n j i) := by
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) (hC m hm n hn)
  simpa only [Matrix.of_apply, Matrix.conjTranspose_apply] using h

/-- **Hermiticity from the coefficients** (main.tex line 100): if `C(−m, −n) = C(m, n)ᴴ` for every
`(m, n)` in the box, then `H(x, y)` is Hermitian for every `(x, y)`. -/
theorem isHermitian_of_hermCoeff (d : ℕ) (C : ℤ → ℤ → Ent N) (hC : HermCoeff d C) (x y : ℝ) :
    (Matrix.of (boxE d C x y)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Matrix.of_apply]
  rw [star_boxE, boxE_entry, boxE_entry]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  simp only [adjC]
  rw [hermCoeff_apply hC hm hn j i, star_star]

/-- The same with the paper's display for all `R`. -/
theorem isHermitian_of_hermCoeffAll (d : ℕ) (C : ℤ → ℤ → Ent N) (hC : HermCoeffAll C)
    (x y : ℝ) : (Matrix.of (boxE d C x y)).IsHermitian :=
  isHermitian_of_hermCoeff d C (hermCoeff_of_all d C hC) x y

/-! ## 3. The converse: Fourier uniqueness -/

theorem integral_exp_int (j : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (j : ℂ) * (x : ℂ))
      = if j = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hj
  · subst hj
    simp
  · have hc : Complex.I * (j : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hj)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.I * (j : ℂ) * ((2 * Real.pi : ℝ) : ℂ)
        = (j : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- One variable Fourier uniqueness: a trigonometric sum vanishing on `ℝ` has zero coefficients. -/
theorem trig_coeff_zero (s : Finset ℤ) (a : ℤ → ℂ)
    (h : ∀ x : ℝ, ∑ m ∈ s, a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) = 0)
    (k : ℤ) (hk : k ∈ s) : a k = 0 := by
  have hpt : ∀ x : ℝ, ∑ m ∈ s, a m * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ))
      = Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) *
        ∑ m ∈ s, a m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e : Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ))
        = Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))
          * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  have hzero : (fun x : ℝ => ∑ m ∈ s, a m * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ)))
      = fun _ => 0 := by
    funext x
    rw [hpt x, h x, mul_zero]
  have hcalc : (0 : ℂ) = a k * ((2 * Real.pi : ℝ) : ℂ) := by
    calc (0 : ℂ) = ∫ x in (0 : ℝ)..(2 * Real.pi),
          ∑ m ∈ s, a m * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ)) := by
            rw [hzero]
            simp
      _ = ∑ m ∈ s, ∫ x in (0 : ℝ)..(2 * Real.pi),
            a m * Complex.exp (Complex.I * ((m - k : ℤ) : ℂ) * (x : ℂ)) :=
          intervalIntegral.integral_finsetSum fun m _ => by
            apply Continuous.intervalIntegrable
            fun_prop
      _ = ∑ m ∈ s, a m * (if m - k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_exp_int]
      _ = a k * ((2 * Real.pi : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single_of_mem k hk, if_pos (sub_self k)]
          intro m _ hmk
          rw [if_neg (sub_ne_zero.mpr hmk), mul_zero]
  have h2 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp hcalc.symm).resolve_right h2

/-- Two variable Fourier uniqueness on the box. -/
theorem box_coeff_zero (d : ℕ) (b : ℤ → ℤ → ℂ)
    (h : ∀ x y : ℝ, ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * b m n = 0)
    (m : ℤ) (hm : m ∈ Icc (-(d : ℤ)) (d : ℤ)) (n : ℤ) (hn : n ∈ Icc (-(d : ℤ)) (d : ℤ)) :
    b m n = 0 := by
  have hrow : ∀ y : ℝ, ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
      b m n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) = 0 := by
    intro y
    have hx : ∀ x : ℝ, ∑ m' ∈ Icc (-(d : ℤ)) (d : ℤ),
        (∑ n' ∈ Icc (-(d : ℤ)) (d : ℤ), b m' n' * Complex.exp (Complex.I * (n' : ℂ) * (y : ℂ)))
          * Complex.exp (Complex.I * (m' : ℂ) * (x : ℂ)) = 0 := by
      intro x
      refine Eq.trans ?_ (h x y)
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n' _ => ?_
      have e : Complex.exp (Complex.I * ((m' : ℂ) * (x : ℂ) + (n' : ℂ) * (y : ℂ)))
          = Complex.exp (Complex.I * (m' : ℂ) * (x : ℂ))
            * Complex.exp (Complex.I * (n' : ℂ) * (y : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [e]
      ring
    exact trig_coeff_zero _
      (fun m' => ∑ n' ∈ Icc (-(d : ℤ)) (d : ℤ),
        b m' n' * Complex.exp (Complex.I * (n' : ℂ) * (y : ℂ))) hx m hm
  exact trig_coeff_zero _ (b m) hrow n hn

/-- **Converse** (main.tex line 100): if `H(x, y)` is Hermitian for every `(x, y)`, then
`C(−m, −n) = C(m, n)ᴴ` for every `(m, n)` in the box. -/
theorem hermCoeff_of_isHermitian (d : ℕ) (C : ℤ → ℤ → Ent N)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) : HermCoeff d C := by
  have hD : ∀ i j : Fin N, ∀ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∀ n ∈ Icc (-(d : ℤ)) (d : ℤ),
      C m n i j - adjC C m n i j = 0 := by
    intro i j m hm n hn
    have hz : ∀ x y : ℝ, ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
        Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))
          * (C m n i j - adjC C m n i j) = 0 := by
      intro x y
      have e : boxE d C x y i j = boxE d (adjC C) x y i j := by
        rw [← star_boxE]
        have := (hH x y).apply i j
        simp only [Matrix.of_apply] at this
        exact this.symm
      rw [boxE_entry, boxE_entry] at e
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr e
    exact box_coeff_zero d (fun m n => C m n i j - adjC C m n i j) hz m hm n hn
  intro m hm n hn
  ext i j
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply]
  have hm' : -m ∈ Icc (-(d : ℤ)) (d : ℤ) := by
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hn' : -n ∈ Icc (-(d : ℤ)) (d : ℤ) := by
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  have := hD i j (-m) hm' (-n) hn'
  simpa only [adjC, neg_neg, sub_eq_zero] using this

/-- **`H(k)` Hermitian for all `k` iff `c_{−R} = c_R^†` on the box** (main.tex line 100). -/
theorem isHermitian_iff_hermCoeff (d : ℕ) (C : ℤ → ℤ → Ent N) :
    (∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian) ↔ HermCoeff d C :=
  ⟨hermCoeff_of_isHermitian d C, fun h => isHermitian_of_hermCoeff d C h⟩

/-! ## 4. The bounds with the coefficient condition in place of `hH` -/

/-- **Lemma `lem:bernsteinmatrix`** (main.tex lines 685 to 690) with Hermiticity replaced by the
coefficient condition `c_{−R} = c_R^†` on the box: `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2`. -/
theorem opNorm_pd_le_coeff (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeff d C)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 :=
  opNorm_pd_le d C a W hW0 hW (isHermitian_of_hermCoeff d C hC) i j hij x y

/-- **Lemma `lem:bernsteinmatrix`** with the paper's display `c_{−R} = c_R^†` (line 100). -/
theorem opNorm_pd_le_hop (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeffAll C)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 :=
  opNorm_pd_le_coeff d C a W hW0 hW (hermCoeff_of_all d C hC) i j hij x y

/-- `BernsteinFirst.opNorm_dx_le` (Lemma `lem:bernsteinmatrix`, main.tex lines 685 to 690) with the
coefficient condition `c_{−R} = c_R^†` (line 100) in place of Hermiticity. -/
theorem opNorm_dx_le_coeff (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeff d C) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dx (boxE d C) x y))‖
      ≤ (d : ℝ) * W / 2 :=
  opNorm_dx_le d C a W hW0 hW (isHermitian_of_hermCoeff d C hC) x y

/-- `BernsteinFirst.opNorm_dy_le` (Lemma `lem:bernsteinmatrix`, main.tex lines 685 to 690) with the
coefficient condition `c_{−R} = c_R^†` (line 100) in place of Hermiticity. -/
theorem opNorm_dy_le_coeff (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeff d C) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dy (boxE d C) x y))‖
      ≤ (d : ℝ) * W / 2 :=
  opNorm_dy_le d C a W hW0 hW (isHermitian_of_hermCoeff d C hC) x y

/-! ## 5. Order of the partials -/

theorem cx_cy_comm : Function.Commute (cx (N := N)) (cy (N := N)) := by
  intro C
  funext m n
  simp only [cx, cy, smul_smul]
  congr 1
  ring

theorem cx_cy_iter (i j : ℕ) (C : ℤ → ℤ → Ent N) : cx^[i] (cy^[j] C) = cy^[j] (cx^[i] C) :=
  (cx_cy_comm.iterate_iterate i j) C

theorem cx_cy_iter_one (i : ℕ) (C : ℤ → ℤ → Ent N) : cx^[i] (cy C) = cy (cx^[i] C) :=
  (cx_cy_comm.iterate_left i) C

/-- The other order: `i` derivatives in `x` inside, then `j` in `y`. -/
theorem pdYX_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (i j : ℕ) (x y : ℝ) :
    iteratedDeriv j (fun t => iteratedDeriv i (fun s => boxE d C s t) x) y
      = boxE d (cy^[j] (cx^[i] C)) x y := by
  have h : (fun t => iteratedDeriv i (fun s => boxE d C s t) x)
      = fun t => boxE d (cx^[i] C) x t := by
    funext t
    rw [iteratedDeriv_boxE_fst]
  rw [h, iteratedDeriv_boxE_snd]

/-- **The two orders of mixed partials agree** for `boxE`: `∂ₓ^i ∂ᵧ^j H = ∂ᵧ^j ∂ₓ^i H`, so the
`∂^α` of Lemma `lem:bernsteinmatrix` (main.tex lines 685 to 690) needs no order convention. -/
theorem pd_swap_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (i j : ℕ) (x y : ℝ) :
    iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x
      = iteratedDeriv j (fun t => iteratedDeriv i (fun s => boxE d C s t) x) y := by
  rw [pd_boxE, pdYX_boxE, cx_cy_iter]

/-- **Lemma `lem:bernsteinmatrix`, quadratic form, other order** (main.tex lines 685 to 690). -/
theorem gform_pd_swap_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (iteratedDeriv j (fun t => iteratedDeriv i (fun s => boxE d C s t) x) y)) u|
      ≤ (d : ℝ) ^ (i + j) * W / 2 * nsq u := by
  rw [← pd_swap_boxE]
  exact gform_pd_abs_le d C a W hW i j hij x y u

/-- **Lemma `lem:bernsteinmatrix`, operator norm, other order** (main.tex lines 685 to 690). -/
theorem opNorm_pd_swap_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv j (fun t => iteratedDeriv i (fun s => boxE d C s t) x) y))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 := by
  rw [← pd_swap_boxE]
  exact opNorm_pd_le d C a W hW0 hW hH i j hij x y

/-- The other order (main.tex lines 685 to 690) with the coefficient condition (line 100). -/
theorem opNorm_pd_swap_le_coeff (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeff d C)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv j (fun t => iteratedDeriv i (fun s => boxE d C s t) x) y))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 :=
  opNorm_pd_swap_le d C a W hW0 hW (isHermitian_of_hermCoeff d C hC) i j hij x y

/-! ### Any interleaving -/

/-- One partial derivative: `true` = `∂ₓ`, `false` = `∂ᵧ` (Mathlib's `deriv`). -/
def dstep : Bool → (ℝ → ℝ → Ent N) → ℝ → ℝ → Ent N
  | true, f => fun x y => deriv (fun s => f s y) x
  | false, f => fun x y => deriv (fun t => f x t) y

/-- `∂^w f` for a word `w`: the last letter of `w` is applied first. -/
def dword : List Bool → (ℝ → ℝ → Ent N) → ℝ → ℝ → Ent N
  | [], f => f
  | b :: w, f => dstep b (dword w f)

/-- For `boxE`, `∂^w H` only depends on how many `x` and `y` letters `w` has. -/
theorem dword_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (w : List Bool) :
    dword w (boxE d C) = boxE d (cx^[w.count true] (cy^[w.count false] C)) := by
  induction w with
  | nil => simp [dword]
  | cons b w ih =>
    funext x y
    cases b with
    | true =>
      have e1 : (true :: w).count true = w.count true + 1 := by simp
      have e2 : (true :: w).count false = w.count false := by simp
      show deriv (fun s => dword w (boxE d C) s y) x = _
      rw [ih, (hasDerivAt_boxE_fst d _ x y).deriv, e1, e2, Function.iterate_succ_apply']
    | false =>
      have e1 : (false :: w).count true = w.count true := by simp
      have e2 : (false :: w).count false = w.count false + 1 := by simp
      show deriv (fun t => dword w (boxE d C) x t) y = _
      rw [ih, (hasDerivAt_boxE_snd d _ x y).deriv, e1, e2, Function.iterate_succ_apply',
        cx_cy_iter_one]

theorem count_ne_zero_of_ne_nil (w : List Bool) (hw : w ≠ []) :
    w.count true + w.count false ≠ 0 := by
  rw [List.count_true_add_count_false]
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => simp

/-- **Lemma `lem:bernsteinmatrix`, quadratic form, any order of partials** (main.tex lines 685 to
690): for every nonempty
word `w`, `|⟨u, ∂^w H(k) u⟩| ≤ d^{|w|} W/2 ‖u‖²`. -/
theorem gform_dword_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (w : List Bool) (hw : w ≠ []) (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (dword w (boxE d C) x y)) u| ≤ (d : ℝ) ^ w.length * W / 2 * nsq u := by
  have hlen := count_ne_zero_of_ne_nil w hw
  rw [dword_boxE, ← List.count_true_add_count_false w]
  exact gform_iter_abs_le d C a W hW _ _ hlen x y u

/-- **Lemma `lem:bernsteinmatrix`, operator norm, any order of partials** (main.tex lines 685 to
690): `‖∂^w H(k)‖ ≤ d^{|w|} W/2` for every nonempty word `w`. -/
theorem opNorm_dword_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (w : List Bool) (hw : w ≠ []) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dword w (boxE d C) x y))‖
      ≤ (d : ℝ) ^ w.length * W / 2 := by
  have hlen := count_ne_zero_of_ne_nil w hw
  rw [dword_boxE, ← List.count_true_add_count_false w]
  exact opNorm_iter_le d C a W hW0 hW hH _ _ hlen x y

/-- Any order of partials (main.tex lines 685 to 690), with the coefficient condition
`c_{−R} = c_R^†` on the box (line 100). -/
theorem opNorm_dword_le_coeff (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hC : HermCoeff d C)
    (w : List Bool) (hw : w ≠ []) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dword w (boxE d C) x y))‖
      ≤ (d : ℝ) ^ w.length * W / 2 :=
  opNorm_dword_le d C a W hW0 hW (isHermitian_of_hermCoeff d C hC) w hw x y

/-! ## 6. Non-vacuity: `H(x, y) = cos x σ_y + cos y σ_z` -/

/-- `σ_y`. -/
def sy2 : Ent 2 := ![![0, -Complex.I], ![Complex.I, 0]]

/-- `σ_z`. -/
def sz2 : Ent 2 := ![![1, 0], ![0, -1]]

/-- Scalar coefficients of `cos x`. -/
def cosX : ℤ → ℤ → ℂ := fun m n => Ccos m n 0 0

/-- Scalar coefficients of `cos y`. -/
def cosY : ℤ → ℤ → ℂ := fun m n => Ccos n m 0 0

/-- Coefficients of `cos x σ_y + cos y σ_z`: `C(±1, 0) = σ_y/2`, `C(0, ±1) = σ_z/2`. -/
def Cmod : ℤ → ℤ → Ent 2 := fun m n => cosX m n • sy2 + cosY m n • sz2

theorem boxE_two (d : ℕ) (c1 c2 : ℤ → ℤ → ℂ) (S1 S2 : Ent N) (x y : ℝ) :
    boxE d (fun m n => c1 m n • S1 + c2 m n • S2) x y
      = (∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * c1 m n) • S1
        + (∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * c2 m n) • S2 := by
  unfold boxE
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]

theorem sum_cosX (x y : ℝ) :
    ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * cosX m n
      = ((Real.cos x : ℝ) : ℂ) := by
  have h := congrArg (fun A : Ent 1 => A 0 0) (boxE_Ccos x y)
  rw [boxE_entry] at h
  exact h

theorem sum_cosY (x y : ℝ) :
    ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * cosY m n
      = ((Real.cos y : ℝ) : ℂ) := by
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_)
    (sum_cosX y x)
  simp only [cosX, cosY]
  rw [add_comm ((m : ℂ) * (x : ℂ))]

theorem boxE_Cmod (x y : ℝ) :
    boxE 1 Cmod x y = ((Real.cos x : ℝ) : ℂ) • sy2 + ((Real.cos y : ℝ) : ℂ) • sz2 := by
  unfold Cmod
  rw [boxE_two, sum_cosX, sum_cosY]

theorem gform_Cmod (x y : ℝ) (u : Fin 2 → ℂ) :
    gform (Matrix.of (boxE 1 Cmod x y)) u
      = Real.cos x * (qc u sy2).re + Real.cos y * (qc u sz2).re := by
  rw [gform_of, qL_apply, boxE_Cmod, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem star_eq_conj (z : ℂ) : star z = (starRingEnd ℂ) z := rfl

theorem qc_sy2_re (u : Fin 2 → ℂ) :
    (qc u sy2).re = 2 * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) := by
  show (∑ i, ∑ j, star (u i) * sy2 i j * u j).re = _
  simp [sy2, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, star_eq_conj]
  ring

theorem qc_sz2_re (u : Fin 2 → ℂ) :
    (qc u sz2).re = (u 0).re ^ 2 + (u 0).im ^ 2 - (u 1).re ^ 2 - (u 1).im ^ 2 := by
  show (∑ i, ∑ j, star (u i) * sz2 i j * u j).re = _
  simp [sz2, Fin.sum_univ_two, Complex.mul_re, star_eq_conj]
  ring

theorem nsq_two (u : Fin 2 → ℂ) :
    nsq u = (u 0).re ^ 2 + (u 0).im ^ 2 + (u 1).re ^ 2 + (u 1).im ^ 2 := by
  unfold nsq
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_re, star_eq_conj]
  ring

theorem abs_qc_sy2_le (u : Fin 2 → ℂ) : |(qc u sy2).re| ≤ nsq u := by
  rw [qc_sy2_re, nsq_two, abs_le]
  constructor <;> nlinarith [sq_nonneg ((u 0).re - (u 1).im), sq_nonneg ((u 0).re + (u 1).im),
    sq_nonneg ((u 0).im - (u 1).re), sq_nonneg ((u 0).im + (u 1).re)]

theorem abs_qc_sz2_le (u : Fin 2 → ℂ) : |(qc u sz2).re| ≤ nsq u := by
  rw [qc_sz2_re, nsq_two, abs_le]
  constructor <;> nlinarith [sq_nonneg (u 0).re, sq_nonneg (u 0).im, sq_nonneg (u 1).re,
    sq_nonneg (u 1).im]

/-- The width hypothesis for the model, `a = −2`, `W = 4`. -/
theorem model_width (x y : ℝ) (u : Fin 2 → ℂ) :
    -2 * nsq u ≤ gform (Matrix.of (boxE 1 Cmod x y)) u ∧
      gform (Matrix.of (boxE 1 Cmod x y)) u ≤ (-2 + 4) * nsq u := by
  rw [gform_Cmod]
  have h1 : |Real.cos x * (qc u sy2).re| ≤ nsq u := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans (abs_qc_sy2_le u)
  have h2 : |Real.cos y * (qc u sz2).re| ≤ nsq u := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one y)).trans (abs_qc_sz2_le u)
  have g1 := abs_le.mp h1
  have g2 := abs_le.mp h2
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

theorem Ccos_neg (m n : ℤ) : Ccos (-m) (-n) = Ccos m n := by
  unfold Ccos
  by_cases h : n = 0 ∧ (m = 1 ∨ m = -1)
  · have h' : -n = 0 ∧ (-m = 1 ∨ -m = -1) := by omega
    rw [if_pos h, if_pos h']
  · have h' : ¬(-n = 0 ∧ (-m = 1 ∨ -m = -1)) := by omega
    rw [if_neg h, if_neg h']

theorem star_Ccos (m n : ℤ) : star (Ccos m n 0 0) = Ccos m n 0 0 := by
  unfold Ccos
  split_ifs <;> simp

theorem hermAll_Cmod : HermCoeffAll Cmod := by
  intro m n
  ext i j
  simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Cmod, cosX, cosY, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, star_add, star_mul', Ccos_neg, star_Ccos]
  fin_cases i <;> fin_cases j <;> simp [sy2, sz2]

/-- **Non-vacuity** of every theorem of this file (model of main.tex line 100, Lemma
`lem:bernsteinmatrix` lines 685 to 690): the two band model
`H(x, y) = cos x σ_y + cos y σ_z` (`N = 2`, `d = 1`, `a = −2`, `W = 4`) satisfies `0 ≤ W`, the
width hypothesis, the paper's `c_{−R} = c_R^†` (all `R`, hence on the box), Hermiticity of every
`H(k)` (here derived from the coefficients), `(1, 1) ≠ (0, 0)` and `[x, y] ≠ []`; its coefficient
`C(1, 0) = σ_y/2` has the off diagonal entry `−i/2`, and `C(0, 1) = σ_z/2`. -/
theorem model_nonvacuous :
    (0 : ℝ) ≤ 4 ∧
    (∀ x y : ℝ, ∀ u : Fin 2 → ℂ, -2 * nsq u ≤ gform (Matrix.of (boxE 1 Cmod x y)) u ∧
      gform (Matrix.of (boxE 1 Cmod x y)) u ≤ (-2 + 4) * nsq u) ∧
    HermCoeffAll Cmod ∧ HermCoeff 1 Cmod ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 Cmod x y)).IsHermitian) ∧
    ((1 : ℕ), (1 : ℕ)) ≠ (0, 0) ∧ [true, false] ≠ [] ∧
    Cmod 1 0 0 1 = -Complex.I / 2 ∧ Cmod 1 0 1 0 = Complex.I / 2 ∧ Cmod 0 1 0 0 = 1 / 2 := by
  refine ⟨by norm_num, model_width, hermAll_Cmod, hermCoeff_of_all 1 Cmod hermAll_Cmod,
    isHermitian_of_hermCoeffAll 1 Cmod hermAll_Cmod, by decide, by simp, ?_, ?_, ?_⟩
  · simp [Cmod, cosX, cosY, Ccos, sy2, sz2] <;> ring
  · simp [Cmod, cosX, cosY, Ccos, sy2, sz2] <;> ring
  · simp [Cmod, cosX, cosY, Ccos, sy2, sz2]

/-- The restated Lemma `lem:bernsteinmatrix` (main.tex lines 685 to 690, with line 100) applied to
the model: `‖∂ₓ∂ᵧH(k)‖ ≤ 1² · 4/2`. -/
theorem model_mixed_le (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv 1 (fun s => iteratedDeriv 1 (fun t => boxE 1 Cmod s t) y) x))‖
      ≤ ((1 : ℕ) : ℝ) ^ (1 + 1) * 4 / 2 :=
  opNorm_pd_le_hop 1 Cmod (-2) 4 (by norm_num) model_width hermAll_Cmod 1 1 (by decide) x y

end

end Qgeo.BoxHermitian

#print axioms Qgeo.BoxHermitian.star_boxE
#print axioms Qgeo.BoxHermitian.isHermitian_of_hermCoeff
#print axioms Qgeo.BoxHermitian.isHermitian_of_hermCoeffAll
#print axioms Qgeo.BoxHermitian.trig_coeff_zero
#print axioms Qgeo.BoxHermitian.hermCoeff_of_isHermitian
#print axioms Qgeo.BoxHermitian.isHermitian_iff_hermCoeff
#print axioms Qgeo.BoxHermitian.opNorm_pd_le_coeff
#print axioms Qgeo.BoxHermitian.opNorm_pd_le_hop
#print axioms Qgeo.BoxHermitian.opNorm_dx_le_coeff
#print axioms Qgeo.BoxHermitian.opNorm_dy_le_coeff
#print axioms Qgeo.BoxHermitian.pd_swap_boxE
#print axioms Qgeo.BoxHermitian.gform_pd_swap_abs_le
#print axioms Qgeo.BoxHermitian.opNorm_pd_swap_le
#print axioms Qgeo.BoxHermitian.opNorm_pd_swap_le_coeff
#print axioms Qgeo.BoxHermitian.dword_boxE
#print axioms Qgeo.BoxHermitian.gform_dword_abs_le
#print axioms Qgeo.BoxHermitian.opNorm_dword_le
#print axioms Qgeo.BoxHermitian.opNorm_dword_le_coeff
#print axioms Qgeo.BoxHermitian.model_nonvacuous
#print axioms Qgeo.BoxHermitian.model_mixed_le
