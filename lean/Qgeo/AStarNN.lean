import Mathlib

/-!
# The isotropic curvature number `a*(S)` for three small hopping sets

`qgeo/paper/app_unconditional.tex` (remark after the proof of Theorem `thm:Uprime`, items (1)
and (3)) defines `a*(S)` as the largest `a` such that some real `f` with Fourier support in `S`
and `0 ≤ f ≤ 1` has a zero at which its Hessian is `a I`. It claims

* `a* = 1/4` for nearest neighbour hopping on the square lattice,
* `a* = 1/3` for nearest neighbour hopping on the triangular lattice (unit lattice constant),
* `a = 0` is the only isotropic value for `S = {0, ±(1,0), ±(1,1)}`.

This file proves the three claims for the general admissible class: arbitrary complex
coefficients (so sine terms are present), the zero at an arbitrary point `(x₀, y₀)`, and second
derivatives taken with Mathlib's `deriv`.

Method. For `f = ∑_R Re(c_R e^{i R·k})` put `V_R = Re(c_R e^{i R·k₀})`. Then
`f(k₀) = ∑ V_R`, `∂_i ∂_j f(k₀) = -∑ R_i R_j V_R`, and
`f(k₀ + K) + f(k₀ - K) = ∑ 2 cos(R·K) V_R`. The upper bounds use only `f(k₀) = 0`, the trace
of the Hessian (all nonzero `R` have `|R| = 1`) and one such pair of values `≤ 2`
(`K = (π, π)` on the square lattice, `K = (4π/3, 0)` on the triangular lattice). The skew set
uses the mixed derivative. The extremal functions are those of the paper.
-/

noncomputable section

namespace Qgeo.AStarNN

open Real

/-- `f` has Fourier support in `S` (frequencies `R ∈ S` and, through the real part, `-R`) and values in `[0, 1]`. -/
def IsAdmissible (S : Finset (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  (∃ c : ℝ × ℝ → ℂ, ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re) ∧
  (∀ x y : ℝ, 0 ≤ f x y) ∧ (∀ x y : ℝ, f x y ≤ 1)

/-- Values `a` such that some admissible `f` has a zero with Hessian `a • 1` there. -/
def isoCurvatures (S : Finset (ℝ × ℝ)) : Set ℝ :=
  {a | ∃ (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ), IsAdmissible S f ∧ f x₀ y₀ = 0 ∧
      deriv (deriv (fun x : ℝ => f x y₀)) x₀ = a ∧
      deriv (deriv (fun y : ℝ => f x₀ y)) y₀ = a ∧
      deriv (fun y : ℝ => deriv (fun x : ℝ => f x y) x₀) y₀ = 0 ∧
      deriv (fun x : ℝ => deriv (fun y : ℝ => f x y) y₀) x₀ = 0}

def squareNN : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
noncomputable def triNN : Finset (ℝ × ℝ) :=
  {(0, 0), (1, 0), (1 / 2, Real.sqrt 3 / 2), (1 / 2, -(Real.sqrt 3 / 2))}
def skewSet : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (1, 1)}

/-! ## Generic layer: one Fourier term -/

/-- One Fourier term as a function of its first variable. -/
def Ex (w : ℂ) (α : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (w * Complex.exp (Complex.I * ((α : ℂ) * (t : ℂ) + z))).re

/-- One Fourier term as a function of its second variable. -/
def Ey (w : ℂ) (z : ℂ) (α : ℝ) (t : ℝ) : ℝ :=
  (w * Complex.exp (Complex.I * (z + (α : ℂ) * (t : ℂ)))).re

/-- The value at the base point `(x₀, y₀)` of the term with frequency `R`. -/
def V (c : ℝ × ℝ → ℂ) (x₀ y₀ : ℝ) (R : ℝ × ℝ) : ℝ :=
  (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x₀ : ℂ) + (R.2 : ℂ) * (y₀ : ℂ)))).re

theorem hasDerivAt_Ex (w : ℂ) (α : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (Ex w α z) (Ex (w * (Complex.I * (α : ℂ))) α z t) t := by
  have h1 : HasDerivAt (fun u : ℂ => Complex.I * ((α : ℂ) * u + z)) (Complex.I * (α : ℂ))
      (t : ℂ) := by
    simpa using (((hasDerivAt_id' (t : ℂ)).const_mul (α : ℂ)).add_const z).const_mul Complex.I
  have h := (h1.cexp).const_mul w
  exact h.real_of_complex.congr_deriv (by unfold Ex; congr 1; ring)

theorem hasDerivAt_Ey (w : ℂ) (z : ℂ) (α : ℝ) (t : ℝ) :
    HasDerivAt (Ey w z α) (Ey (w * (Complex.I * (α : ℂ))) z α t) t := by
  have h1 : HasDerivAt (fun u : ℂ => Complex.I * (z + (α : ℂ) * u)) (Complex.I * (α : ℂ))
      (t : ℂ) := by
    simpa using (((hasDerivAt_id' (t : ℂ)).const_mul (α : ℂ)).const_add z).const_mul Complex.I
  have h := (h1.cexp).const_mul w
  exact h.real_of_complex.congr_deriv (by unfold Ey; congr 1; ring)

theorem deriv_sum_Ex (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (α : ℝ × ℝ → ℝ) (z : ℝ × ℝ → ℂ) :
    deriv (fun t => ∑ R ∈ S, Ex (w R) (α R) (z R) t)
      = fun t => ∑ R ∈ S, Ex (w R * (Complex.I * (α R : ℂ))) (α R) (z R) t := by
  funext t
  exact (HasDerivAt.fun_sum (u := S) (fun R _ => hasDerivAt_Ex (w R) (α R) (z R) t)).deriv

theorem deriv_sum_Ey (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ → ℂ) (α : ℝ × ℝ → ℝ) :
    deriv (fun t => ∑ R ∈ S, Ey (w R) (z R) (α R) t)
      = fun t => ∑ R ∈ S, Ey (w R * (Complex.I * (α R : ℂ))) (z R) (α R) t := by
  funext t
  exact (HasDerivAt.fun_sum (u := S) (fun R _ => hasDerivAt_Ey (w R) (z R) (α R) t)).deriv

theorem re_scale (w e : ℂ) (α β : ℝ) :
    (w * (Complex.I * (α : ℂ)) * (Complex.I * (β : ℂ)) * e).re = -(α * β) * (w * e).re := by
  have h : w * (Complex.I * (α : ℂ)) * (Complex.I * (β : ℂ)) * e
      = ((-(α * β) : ℝ) : ℂ) * (w * e) := by
    push_cast
    linear_combination ((α : ℂ) * (β : ℂ) * w * e) * Complex.I_mul_I
  rw [h, Complex.re_ofReal_mul]

theorem sym_term (w θ : ℂ) (s : ℝ) :
    (w * Complex.exp (θ + (s : ℂ) * Complex.I)).re
      + (w * Complex.exp (θ + (-(s : ℂ)) * Complex.I)).re
      = 2 * Real.cos s * (w * Complex.exp θ).re := by
  rw [← Complex.add_re, ← Complex.re_ofReal_mul]
  congr 1
  rw [Complex.exp_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_ofNat, Complex.two_cos]
  ring

/-- Real coefficient: the term is `r cos(p x + q y)`. -/
theorem term_real (r p q x y : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * ((p : ℂ) * (x : ℂ) + (q : ℂ) * (y : ℂ)))).re
      = r * Real.cos (p * x + q * y) := by
  have h : Complex.I * ((p : ℂ) * (x : ℂ) + (q : ℂ) * (y : ℂ))
      = ((p * x + q * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-! ## Generic layer: value, Hessian and symmetric pair of an admissible function -/

section General

variable {S : Finset (ℝ × ℝ)} {c : ℝ × ℝ → ℂ} {f : ℝ → ℝ → ℝ}

theorem val_eq (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ : ℝ) : f x₀ y₀ = ∑ R ∈ S, V c x₀ y₀ R :=
  hf x₀ y₀

theorem hess_xx (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ : ℝ) :
    deriv (deriv (fun x : ℝ => f x y₀)) x₀ = ∑ R ∈ S, -(R.1 * R.1) * V c x₀ y₀ R := by
  have e0 : (fun x : ℝ => f x y₀) = fun x => ∑ R ∈ S, Ex (c R) R.1 ((R.2 : ℂ) * (y₀ : ℂ)) x :=
    funext fun x => hf x y₀
  rw [e0, deriv_sum_Ex, deriv_sum_Ex]
  beta_reduce
  exact Finset.sum_congr rfl fun R _ => re_scale (c R) _ R.1 R.1

theorem hess_yy (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ : ℝ) :
    deriv (deriv (fun y : ℝ => f x₀ y)) y₀ = ∑ R ∈ S, -(R.2 * R.2) * V c x₀ y₀ R := by
  have e0 : (fun y : ℝ => f x₀ y) = fun y => ∑ R ∈ S, Ey (c R) ((R.1 : ℂ) * (x₀ : ℂ)) R.2 y :=
    funext fun y => hf x₀ y
  rw [e0, deriv_sum_Ey, deriv_sum_Ey]
  beta_reduce
  exact Finset.sum_congr rfl fun R _ => re_scale (c R) _ R.2 R.2

theorem hess_yx (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ : ℝ) :
    deriv (fun y : ℝ => deriv (fun x : ℝ => f x y) x₀) y₀
      = ∑ R ∈ S, -(R.1 * R.2) * V c x₀ y₀ R := by
  have e1 : (fun y : ℝ => deriv (fun x : ℝ => f x y) x₀)
      = fun y => ∑ R ∈ S, Ey (c R * (Complex.I * (R.1 : ℂ))) ((R.1 : ℂ) * (x₀ : ℂ)) R.2 y := by
    funext y
    have e0 : (fun x : ℝ => f x y) = fun x => ∑ R ∈ S, Ex (c R) R.1 ((R.2 : ℂ) * (y : ℂ)) x :=
      funext fun x => hf x y
    rw [e0, deriv_sum_Ex]
    rfl
  rw [e1, deriv_sum_Ey]
  beta_reduce
  exact Finset.sum_congr rfl fun R _ => re_scale (c R) _ R.1 R.2

theorem hess_xy (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ : ℝ) :
    deriv (fun x : ℝ => deriv (fun y : ℝ => f x y) y₀) x₀
      = ∑ R ∈ S, -(R.2 * R.1) * V c x₀ y₀ R := by
  have e1 : (fun x : ℝ => deriv (fun y : ℝ => f x y) y₀)
      = fun x => ∑ R ∈ S, Ex (c R * (Complex.I * (R.2 : ℂ))) R.1 ((R.2 : ℂ) * (y₀ : ℂ)) x := by
    funext x
    have e0 : (fun y : ℝ => f x y) = fun y => ∑ R ∈ S, Ey (c R) ((R.1 : ℂ) * (x : ℂ)) R.2 y :=
      funext fun y => hf x y
    rw [e0, deriv_sum_Ey]
    rfl
  rw [e1, deriv_sum_Ex]
  beta_reduce
  exact Finset.sum_congr rfl fun R _ => re_scale (c R) _ R.2 R.1

/-- `f(k₀ + K) + f(k₀ - K) = ∑ 2 cos(R·K) V_R`. -/
theorem sym_eq (hf : ∀ x y : ℝ, f x y
      = ∑ R ∈ S, (c R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re)
    (x₀ y₀ u v : ℝ) :
    f (x₀ + u) (y₀ + v) + f (x₀ - u) (y₀ - v)
      = ∑ R ∈ S, 2 * Real.cos (R.1 * u + R.2 * v) * V c x₀ y₀ R := by
  rw [hf, hf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hA : Complex.I * ((R.1 : ℂ) * ((x₀ + u : ℝ) : ℂ) + (R.2 : ℂ) * ((y₀ + v : ℝ) : ℂ))
      = Complex.I * ((R.1 : ℂ) * (x₀ : ℂ) + (R.2 : ℂ) * (y₀ : ℂ))
        + ((R.1 * u + R.2 * v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hB : Complex.I * ((R.1 : ℂ) * ((x₀ - u : ℝ) : ℂ) + (R.2 : ℂ) * ((y₀ - v : ℝ) : ℂ))
      = Complex.I * ((R.1 : ℂ) * (x₀ : ℂ) + (R.2 : ℂ) * (y₀ : ℂ))
        + (-((R.1 * u + R.2 * v : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hA, hB]
  exact sym_term _ _ _

end General

/-! ## Expansion of the sums over the three sets -/

theorem sum_squareNN (g : ℝ × ℝ → ℝ) :
    ∑ R ∈ squareNN, g R = g (0, 0) + g (1, 0) + g (0, 1) := by
  have h1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(1, 0), (0, 1)} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> norm_num [Prod.ext_iff] at h
  have h2 : ((1 : ℝ), (0 : ℝ)) ∉ ({(0, 1)} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_singleton]
    intro h
    norm_num [Prod.ext_iff] at h
  unfold squareNN
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

theorem sum_skewSet (g : ℝ × ℝ → ℝ) :
    ∑ R ∈ skewSet, g R = g (0, 0) + g (1, 0) + g (1, 1) := by
  have h1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(1, 0), (1, 1)} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> norm_num [Prod.ext_iff] at h
  have h2 : ((1 : ℝ), (0 : ℝ)) ∉ ({(1, 1)} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_singleton]
    intro h
    norm_num [Prod.ext_iff] at h
  unfold skewSet
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

theorem sum_triNN (g : ℝ × ℝ → ℝ) :
    ∑ R ∈ triNN, g R = g (0, 0) + g (1, 0) + g (1 / 2, Real.sqrt 3 / 2)
      + g (1 / 2, -(Real.sqrt 3 / 2)) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : ((0 : ℝ), (0 : ℝ)) ∉ ({(1, 0), (1 / 2, Real.sqrt 3 / 2),
      (1 / 2, -(Real.sqrt 3 / 2))} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> have := (Prod.ext_iff.mp h).1 <;> norm_num at this
  have h2 : ((1 : ℝ), (0 : ℝ)) ∉ ({(1 / 2, Real.sqrt 3 / 2),
      (1 / 2, -(Real.sqrt 3 / 2))} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have := (Prod.ext_iff.mp h).1 <;> norm_num at this
  have h3 : ((1 / 2 : ℝ), Real.sqrt 3 / 2) ∉ ({(1 / 2, -(Real.sqrt 3 / 2))} : Finset (ℝ × ℝ)) := by
    rw [Finset.mem_singleton]
    intro h
    have := (Prod.ext_iff.mp h).2
    dsimp only at this
    linarith
  unfold triNN
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

theorem sqrt3_sq : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt3_sq' : -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) = 3 / 4 := by
  rw [neg_mul_neg]
  exact sqrt3_sq

/-! ## Upper bounds -/

theorem squareNN_le {a : ℝ} (ha : a ∈ isoCurvatures squareNN) : a ≤ 1 / 4 := by
  obtain ⟨f, x₀, y₀, ⟨⟨c, hf⟩, -, h1⟩, hz, hxx, hyy, -, -⟩ := ha
  have E0 := val_eq hf x₀ y₀
  have E1 := hess_xx hf x₀ y₀
  have E2 := hess_yy hf x₀ y₀
  have E3 := sym_eq hf x₀ y₀ π π
  have hb := h1 (x₀ + π) (y₀ + π)
  have hb' := h1 (x₀ - π) (y₀ - π)
  rw [sum_squareNN] at E0 E1 E2 E3
  dsimp only at E0 E1 E2 E3
  simp only [zero_mul, one_mul, add_zero, zero_add, Real.cos_zero, Real.cos_pi] at E3
  linarith

theorem cos_four_pi_div_three : Real.cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]

theorem cos_two_pi_div_three' : Real.cos (1 / 2 * (4 * π / 3)) = -(1 / 2) := by
  rw [show 1 / 2 * (4 * π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

theorem triNN_le {a : ℝ} (ha : a ∈ isoCurvatures triNN) : a ≤ 1 / 3 := by
  obtain ⟨f, x₀, y₀, ⟨⟨c, hf⟩, -, h1⟩, hz, hxx, hyy, -, -⟩ := ha
  have E0 := val_eq hf x₀ y₀
  have E1 := hess_xx hf x₀ y₀
  have E2 := hess_yy hf x₀ y₀
  have E3 := sym_eq hf x₀ y₀ (4 * π / 3) 0
  have hb := h1 (x₀ + 4 * π / 3) y₀
  have hb' := h1 (x₀ - 4 * π / 3) y₀
  rw [sum_triNN] at E0 E1 E2 E3
  dsimp only at E0 E1 E2 E3
  simp only [sqrt3_sq, sqrt3_sq'] at E2
  simp only [zero_mul, mul_zero, one_mul, add_zero, sub_zero, Real.cos_zero,
    cos_four_pi_div_three, cos_two_pi_div_three'] at E3
  linarith

theorem skewSet_eq_zero {a : ℝ} (ha : a ∈ isoCurvatures skewSet) : a = 0 := by
  obtain ⟨f, x₀, y₀, ⟨⟨c, hf⟩, -, -⟩, -, -, hyy, hyx, -⟩ := ha
  have E2 := hess_yy hf x₀ y₀
  have E4 := hess_yx hf x₀ y₀
  rw [sum_skewSet] at E2 E4
  dsimp only at E2 E4
  linarith

/-! ## Extremal functions -/

/-- Real value of a real coefficient at the base point `0`. -/
theorem V_ofReal_zero (r : ℝ × ℝ → ℝ) (c : ℝ × ℝ → ℂ) (hc : ∀ R, c R = (r R : ℂ))
    (R : ℝ × ℝ) : V c 0 0 R = r R := by
  unfold V
  rw [hc, term_real]
  simp

/-- Coefficient of the square lattice witness: `1/2` at `0`, `-1/4` at `(1,0)` and `(0,1)`. -/
def rSq (R : ℝ × ℝ) : ℝ := 1 / 2 - 3 / 4 * (R.1 + R.2)

def cSq (R : ℝ × ℝ) : ℂ := (rSq R : ℂ)

/-- `fSq = (2 - cos x - cos y) / 4`. -/
def fSq (x y : ℝ) : ℝ :=
  ∑ R ∈ squareNN, (cSq R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re

theorem fSq_eq (x y : ℝ) : fSq x y
    = ∑ R ∈ squareNN, (cSq R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re :=
  rfl

theorem fSq_closed (x y : ℝ) : fSq x y = 1 / 2 - Real.cos x / 4 - Real.cos y / 4 := by
  unfold fSq
  simp only [cSq, term_real]
  rw [sum_squareNN]
  dsimp only [rSq]
  simp only [zero_mul, one_mul, add_zero, zero_add, Real.cos_zero]
  ring

theorem V_cSq (R : ℝ × ℝ) : V cSq 0 0 R = rSq R := V_ofReal_zero rSq cSq (fun _ => rfl) R

theorem half_mem_squareNN : (1 / 4 : ℝ) ∈ isoCurvatures squareNN := by
  refine ⟨fSq, 0, 0, ⟨⟨cSq, fSq_eq⟩, fun x y => ?_, fun x y => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fSq_closed]
    linarith [Real.cos_le_one x, Real.cos_le_one y]
  · rw [fSq_closed]
    linarith [Real.neg_one_le_cos x, Real.neg_one_le_cos y]
  · rw [val_eq fSq_eq, sum_squareNN]
    simp only [V_cSq, rSq]
    norm_num
  · rw [hess_xx fSq_eq, sum_squareNN]
    simp only [V_cSq, rSq]
    norm_num
  · rw [hess_yy fSq_eq, sum_squareNN]
    simp only [V_cSq, rSq]
    norm_num
  · rw [hess_yx fSq_eq, sum_squareNN]
    simp only [V_cSq, rSq]
    norm_num
  · rw [hess_xy fSq_eq, sum_squareNN]
    simp only [V_cSq, rSq]
    norm_num

/-- Coefficient of the triangular lattice witness, a polynomial in `R.1` that takes the
value `2/3` at `0` and `-2/9` at the three nonzero vectors of `triNN`. -/
def rTri (R : ℝ × ℝ) : ℝ := 2 / 3 - 8 / 3 * R.1 + 16 / 9 * R.1 ^ 2

def cTri (R : ℝ × ℝ) : ℂ := (rTri R : ℂ)

/-- `fTri = (2/9) (3 - cos u - cos v - cos (u - v))`, `u = k·R₁`, `v = k·R₂`. -/
def fTri (x y : ℝ) : ℝ :=
  ∑ R ∈ triNN, (cTri R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re

theorem fTri_eq (x y : ℝ) : fTri x y
    = ∑ R ∈ triNN, (cTri R * Complex.exp (Complex.I * ((R.1 : ℂ) * (x : ℂ) + (R.2 : ℂ) * (y : ℂ)))).re :=
  rfl

theorem fTri_closed (x y : ℝ) : fTri x y = 2 / 3 - 2 / 9 * (Real.cos x
    + Real.cos (1 / 2 * x + Real.sqrt 3 / 2 * y) + Real.cos (1 / 2 * x + -(Real.sqrt 3 / 2) * y)) := by
  unfold fTri
  simp only [cTri, term_real]
  rw [sum_triNN]
  dsimp only [rTri]
  simp only [zero_mul, one_mul, add_zero, Real.cos_zero]
  ring

/-- `3 + 2 (cos v + cos w + cos (v + w)) = (1 + cos v + cos w)² + (sin v - sin w)² ≥ 0`. -/
theorem tri_ineq (v w : ℝ) : -(3 / 2) ≤ Real.cos (v + w) + Real.cos v + Real.cos w := by
  rw [Real.cos_add]
  nlinarith [sq_nonneg (1 + Real.cos v + Real.cos w), sq_nonneg (Real.sin v - Real.sin w),
    Real.sin_sq_add_cos_sq v, Real.sin_sq_add_cos_sq w]

theorem V_cTri (R : ℝ × ℝ) : V cTri 0 0 R = rTri R := V_ofReal_zero rTri cTri (fun _ => rfl) R

theorem third_mem_triNN : (1 / 3 : ℝ) ∈ isoCurvatures triNN := by
  refine ⟨fTri, 0, 0, ⟨⟨cTri, fTri_eq⟩, fun x y => ?_, fun x y => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fTri_closed]
    linarith [Real.cos_le_one x, Real.cos_le_one (1 / 2 * x + Real.sqrt 3 / 2 * y),
      Real.cos_le_one (1 / 2 * x + -(Real.sqrt 3 / 2) * y)]
  · rw [fTri_closed]
    have h := tri_ineq (1 / 2 * x + Real.sqrt 3 / 2 * y) (1 / 2 * x + -(Real.sqrt 3 / 2) * y)
    rw [show 1 / 2 * x + Real.sqrt 3 / 2 * y + (1 / 2 * x + -(Real.sqrt 3 / 2) * y) = x by ring]
      at h
    linarith
  · rw [val_eq fTri_eq, sum_triNN]
    simp only [V_cTri, rTri]
    norm_num
  · rw [hess_xx fTri_eq, sum_triNN]
    simp only [V_cTri, rTri]
    norm_num
  · rw [hess_yy fTri_eq, sum_triNN]
    simp only [V_cTri, rTri, sqrt3_sq, sqrt3_sq']
    norm_num
  · rw [hess_yx fTri_eq, sum_triNN]
    simp only [V_cTri, rTri]
    ring
  · rw [hess_xy fTri_eq, sum_triNN]
    simp only [V_cTri, rTri]
    ring

/-! ## Main theorems -/

/-- Square lattice, nearest neighbour hopping: `a* = 1/4`. -/
theorem isoCurvatures_squareNN : IsGreatest (isoCurvatures squareNN) (1 / 4) :=
  ⟨half_mem_squareNN, fun _ ha => squareNN_le ha⟩

/-- Triangular lattice with unit lattice constant, nearest neighbour hopping: `a* = 1/3`. -/
theorem isoCurvatures_triNN : IsGreatest (isoCurvatures triNN) (1 / 3) :=
  ⟨third_mem_triNN, fun _ ha => triNN_le ha⟩

/-- `S = {0, ±(1,0), ±(1,1)}`: the only isotropic Hessian at a zero is `0`. -/
theorem isoCurvatures_skewSet : isoCurvatures skewSet = {0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun _ ha => skewSet_eq_zero ha⟩
  refine ⟨fun _ _ => 0, 0, 0, ⟨⟨fun _ => 0, fun x y => by simp⟩, fun _ _ => le_refl 0,
    fun _ _ => zero_le_one⟩, rfl, ?_, ?_, ?_, ?_⟩ <;> simp

end Qgeo.AStarNN

end

#print axioms Qgeo.AStarNN.isoCurvatures_squareNN
#print axioms Qgeo.AStarNN.isoCurvatures_triNN
#print axioms Qgeo.AStarNN.isoCurvatures_skewSet
