import Qgeo.AStarNN
import Qgeo.RangeFree

/-!
# Nearest neighbour bounds `4/π` (square) and `3√3/(2π)` (triangular), conditional form

This file joins the two files it imports. It contains two theorems and no new mathematics.

* `Qgeo.RangeFree` proves, from displayed lines of the paper taken as hypotheses (`Hyp`),
  that `liminf T_j / r_j ≥ A_cell / (π a)`, and `≥ A_cell / (π a*)` when `a ≤ a*`.
* `Qgeo.AStarNN` proves `a* = 1/4` for nearest neighbour hopping on the square lattice and
  `a* = 1/3` on the triangular lattice with unit lattice constant: every isotropic second
  derivative `a` at a zero of an admissible `f` (Fourier support in the set, `0 ≤ f ≤ 1`)
  satisfies `a ≤ 1/4`, respectively `a ≤ 1/3`.

Together: `liminf T_j / r_j ≥ 1 / (π/4) = 4/π` on the square lattice (`A_cell = 1`) and
`≥ (√3/2) / (π/3) = 3√3/(2π)` on the triangular lattice (`A_cell = √3/2`), the values of
`qgeo/paper/app_unconditional.tex` (remark after Theorem `thm:Uprime`, item (3)).

The theorems are CONDITIONAL in the same sense as `Qgeo.RangeFree`: the band map, the functional
`T` and the bubble are not formalised, the index `j` runs over the subsequence on which the
bubble datum and the limit profile exist, and the displays bundled in `Hyp` stay on paper. In
addition this file takes as a hypothesis, without proof, that the number `a` of `Hyp` lies in
`isoCurvatures S`, i.e. is the isotropic Hessian at the bubble point of a limit profile `f` with
the properties listed (paper: `f(k₀) = 0`, `Hess f(k₀) = a I`, `0 ≤ f ≤ 1`, Fourier support in
the nearest neighbour set `S`).
-/

namespace Qgeo.AStarBounds

open Filter Topology Real

/-- Conditional form of the nearest neighbour bound on the square lattice: the displays of the
paper (`Hyp`, with `A_cell = 1`) and a limit profile in the admissible class of `squareNN` with
isotropic Hessian `a` at its zero give `liminf T_j / r_j ≥ 4/π`. The liminf is taken in
`EReal`. -/
theorem liminf_T_div_r_squareNN {a : ℝ} (ha : a ∈ Qgeo.AStarNN.isoCurvatures Qgeo.AStarNN.squareNN)
    {T lo hi lam I X M δ η atil : ℕ → ℝ} {mu S0 P C : ℝ}
    (h : Qgeo.RangeFree.Hyp T lo hi lam I X M δ η atil 1 mu S0 a P C) :
    ((4 / π : ℝ) : EReal) ≤ liminf (fun j => ((T j / (lo j / hi j) : ℝ) : EReal)) atTop := by
  have ha' : a ≤ 1 / 4 := Qgeo.AStarNN.isoCurvatures_squareNN.2 ha
  have key := Qgeo.RangeFree.liminf_T_div_r_astar (1 / 4) h ha'
  have e : (1 : ℝ) / (π * (1 / 4)) = 4 / π := by
    have := Real.pi_pos.ne'
    field_simp
  rw [e] at key
  exact key

/-- Conditional form of the nearest neighbour bound on the triangular lattice with unit lattice
constant: the displays of the paper (`Hyp`, with `A_cell = √3/2`) and a limit profile in the
admissible class of `triNN` with isotropic Hessian `a` at its zero give
`liminf T_j / r_j ≥ 3√3/(2π)`. The liminf is taken in `EReal`. -/
theorem liminf_T_div_r_triNN {a : ℝ} (ha : a ∈ Qgeo.AStarNN.isoCurvatures Qgeo.AStarNN.triNN)
    {T lo hi lam I X M δ η atil : ℕ → ℝ} {mu S0 P C : ℝ}
    (h : Qgeo.RangeFree.Hyp T lo hi lam I X M δ η atil (Real.sqrt 3 / 2) mu S0 a P C) :
    ((3 * Real.sqrt 3 / (2 * π) : ℝ) : EReal) ≤
      liminf (fun j => ((T j / (lo j / hi j) : ℝ) : EReal)) atTop := by
  have ha' : a ≤ 1 / 3 := Qgeo.AStarNN.isoCurvatures_triNN.2 ha
  have key := Qgeo.RangeFree.liminf_T_div_r_astar (1 / 3) h ha'
  have e : Real.sqrt 3 / 2 / (π * (1 / 3)) = 3 * Real.sqrt 3 / (2 * π) := by
    have := Real.pi_pos.ne'
    field_simp
  rw [e] at key
  exact key

end Qgeo.AStarBounds

#print axioms Qgeo.AStarBounds.liminf_T_div_r_squareNN
#print axioms Qgeo.AStarBounds.liminf_T_div_r_triNN
