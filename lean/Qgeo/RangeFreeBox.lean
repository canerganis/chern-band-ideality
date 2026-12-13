import Qgeo.Bernstein
import Qgeo.RangeFree

/-!
# The bound `2 / (π d²)` on the square lattice, conditional form

This file joins the two files it imports. It contains one theorem and no new mathematics.

* `Qgeo.RangeFree` proves, from displayed lines of the paper taken as hypotheses (`Hyp`),
  that `liminf T_j / r_j ≥ A_cell / (π a)`, and `≥ A_cell / (π a*)` when `a ≤ a*`.
* `Qgeo.Bernstein` proves `a ≤ d² / 2` when `a` is a pure second partial derivative, at any
  point, of a function `f` with Fourier support in the box `[-d, d]²` and `0 ≤ f ≤ 1`.

Together, on the square lattice (`A_cell = 1`): `liminf T_j / r_j ≥ 2 / (π d²)`, the bound of
Theorem `thm:U` of `qgeo/paper/main.tex`.

The theorem is CONDITIONAL in the same sense as `Qgeo.RangeFree`: the band map, the functional
`T` and the bubble are not formalised, the index `j` runs over the subsequence on which the
bubble datum and the limit profile exist, and the displays bundled in `Hyp` stay on paper. In
addition this file takes as hypotheses, without proof, that the number `a` of `Hyp` is the
second partial derivative at the bubble point of a limit profile `f` with the properties
listed (paper: `f(k₀) = 0`, `Hess f(k₀) = a I`, `0 ≤ f ≤ 1`, Fourier support in the box).
-/

namespace Qgeo.RangeFreeBox

open Filter Topology Real

/-- Conditional form of the lower bound of Theorem `thm:U`: the displays of the paper (`Hyp`,
with `A_cell = 1`) and a limit profile `f` with Fourier support in the box of range `d`,
`0 ≤ f ≤ 1`, and second partial derivatives `a` at the bubble point give
`liminf T_j / r_j ≥ 2 / (π d²)`. The liminf is taken in `EReal`. -/
theorem liminf_T_div_r_box (d : ℕ) (hd : 0 < d) (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ x y : ℝ, f x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re)
    (hnonneg : ∀ x y : ℝ, 0 ≤ f x y) (hle : ∀ x y : ℝ, f x y ≤ 1) (x₀ y₀ : ℝ)
    (hzero : f x₀ y₀ = 0) (a : ℝ)
    (hxx : deriv (deriv (fun x : ℝ => f x y₀)) x₀ = a)
    (hyy : deriv (deriv (fun y : ℝ => f x₀ y)) y₀ = a)
    {T lo hi lam I X M δ η atil : ℕ → ℝ} {mu S0 P C : ℝ}
    (h : Qgeo.RangeFree.Hyp T lo hi lam I X M δ η atil 1 mu S0 a P C) :
    ((2 / (π * (d : ℝ) ^ 2) : ℝ) : EReal) ≤
      liminf (fun j => ((T j / (lo j / hi j) : ℝ) : EReal)) atTop := by
  have ha : a ≤ (d : ℝ) ^ 2 / 2 :=
    Qgeo.Bernstein.box_isotropic_le d c f hf hnonneg hle x₀ y₀ hzero a hxx hyy
  have key := Qgeo.RangeFree.liminf_T_div_r_astar ((d : ℝ) ^ 2 / 2) h ha
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have h1 : π * ((d : ℝ) ^ 2 / 2) ≠ 0 := ne_of_gt (by positivity)
  have h2 : π * (d : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have e : (1 : ℝ) / (π * ((d : ℝ) ^ 2 / 2)) = 2 / (π * (d : ℝ) ^ 2) := by
    rw [div_eq_div_iff h1 h2]
    ring
  rw [e] at key
  exact key

end Qgeo.RangeFreeBox

#print axioms Qgeo.RangeFreeBox.liminf_T_div_r_box
