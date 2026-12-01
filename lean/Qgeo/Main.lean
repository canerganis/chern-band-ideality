import Qgeo.Regions

/-!
# Theorem K, the one-variable inequality: `κ(A) > 31/48` for `A > 0`, `A ≠ 1/2`

Statement to check against `qgeo/paper/app_kappa1.tex`, Proposition `appK:prop5`.
The definitions it uses are in `Qgeo/Defs.lean` (about 40 lines):

* `L t = ∫₀¹ ds / (1 + t s²)`: `L(t)` of Section "The closed form of J(A,b) for all A>0".
  It is an integral, not `arctan` or `artanh`.
* `j0 A`, `j1 A`, `j2 A`: the closed forms of Lemma `appK:closed`, with `L = L(2A - 1)`.
* `Φ A = j0 A - j1 A ^ 2 / (4 * j2 A)` and `κ A = max 2 (4 * A) * Φ A`: Definition
  `appK:defkappa`.

Out of scope here: the reduction from the band problem to this inequality and the value
`κ(1/2) = 31/48`. (The identification of the closed forms with the torus integrals is proved in
`Qgeo/TorusMain.lean`, `J_closed`; the integral-defined version is `kappaInt_gt` there.) At
`A = 1/2` the closed forms divide by zero and Lean's convention `x / 0 = 0` gives `κ(1/2) = 0`,
so "equality only at `A = 1/2`" is not part of this statement.

Proof structure (proof of Proposition `appK:prop5`, Step 3):
* `0 < A < 1/2`: `kappa_region_I` (pieces B3 and B1), `Qgeo/Regions.lean`.
* `1/2 < A ≤ 1`: `kappa_B2` (piece B2). Proved in `Qgeo/RegionB2.lean`.
* `1 < A`: `kappa_region_tail` (pieces B2' and B4), `Qgeo/Regions.lean`.
-/

namespace Qgeo

/-- **Proposition `appK:prop5`** (the constant `31/48` of Theorem K): for every `A > 0` with
`A ≠ 1/2`, `κ(A) > 31/48`. -/
theorem kappa_gt (A : ℝ) (hA : 0 < A) (hA2 : A ≠ 1 / 2) : 31 / 48 < κ A := by
  rcases lt_or_gt_of_ne hA2 with h | h
  · exact kappa_region_I hA h
  · rcases le_or_gt A 1 with h1 | h1
    · exact kappa_B2 h h1
    · exact kappa_region_tail h1

end Qgeo

#print axioms Qgeo.kappa_B2
#print axioms Qgeo.kappa_region_I
#print axioms Qgeo.kappa_region_tail
#print axioms Qgeo.kappa_gt
