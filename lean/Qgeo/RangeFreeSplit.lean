import Qgeo.RangeFree

/-!
# The "Combining" display split into its four inputs

`Qgeo.RangeFree` takes the "Combining" display of Step 2 of the paper's proof as one hypothesis
(`Hyp.H1`). That display is the place where the hard analysis enters. In the paper it is obtained
from four separate facts. This file takes those four facts as hypotheses instead and derives the
display, so that each remaining hypothesis corresponds to one named tool.

Paper: `qgeo/paper/app_unconditional.tex` (AU), proof of Proposition `appU:precise`, Step 2.
With `w'_j` the stereographic coordinate of the rotated map and `Ω_j` the torus minus the bubble
disc and the degree zero piece `X_j`:

* `A j = |∫_{Ω_j} ∂_z w'_j d²k|`,
* `B j = |∮_{c_j + λ_j ∂O} w'_j dz̄|` (the circle around the bubble),
* `D j = |∮_{∂X_j} w'_j dz̄|` (the boundary of the degree zero piece).

The four inputs:

* `stokes`  (AU 216, Stokes on `Ω_j`):            `A j ≥ B j / 2 - D j / 2`.
* `degzero` (AU 210, Lemma `appU:degzero`):       `D j ≤ C_ε |X_j|^{1/2} T_j^{1/2}`.
* `circle`  (AU 225, residue on the circle):      `B j / 2 = (π λ_j / |μ|) P (1 + o(1))`; only `≥` is used.
* `cs`      (AU 233, Cauchy Schwarz):             `A j ≤ (π/2)^{1/2} T_j^{1/2} I_j^{1/2}`.

Case covered, as in `Qgeo.RangeFree`: aligned bubble (`e_∞ = ẑ`) and constant bubble factor
`S₀ > 0`. In that case the limit of `I_j` is `A_BZ P²` with the same `P = 2/(1 - p·ẑ)` as in the
circle term (AU 229, 241, 260). The other cases give `T_j / r_j → ∞` in the paper and are not here.

Like `Qgeo.RangeFree`, this is CONDITIONAL: the band map, the functional `T`, the sets `Ω_j`,
`X_j` and the integrals are not formalised; `A`, `B`, `D` are real sequences. The index `j` runs
over the subsequence on which the bubble datum exists.
-/

namespace Qgeo.RangeFreeSplit

open Filter Topology Real

/-- All hypotheses of `Qgeo.RangeFree.Hyp`, with the "Combining" display `H1` replaced by its four
inputs `stokes`, `degzero`, `circle`, `cs`. The other fields are those of `Qgeo.RangeFree.Hyp`. -/
structure HypSplit (T lo hi lam I X M δ η atil A B D : ℕ → ℝ) (A_cell mu S0 a P C : ℝ) : Prop where
  /-- `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- `min |h_j| > 0`. -/
  lo_pos : ∀ j, 0 < lo j
  /-- `max |h_j| > 0`. -/
  hi_pos : ∀ j, 0 < hi j
  /-- `T_j ≥ 0`. -/
  T_nonneg : ∀ j, 0 ≤ T j
  /-- `I_j ≥ 0`. -/
  I_nonneg : ∀ j, 0 ≤ I j
  /-- `|X_j| ≥ 0`. -/
  X_nonneg : ∀ j, 0 ≤ X j
  /-- `C_ε ≥ 0`. -/
  C_nonneg : 0 ≤ C
  /-- `P = 2/(1 - p·ẑ) > 0`. -/
  P_pos : 0 < P
  /-- `|μ| > 0`. -/
  mu_pos : 0 < mu
  /-- `S₀ > 0`. -/
  S0_pos : 0 < S0
  /-- `A_cell > 0`. -/
  A_cell_pos : 0 < A_cell
  /-- `a > 0`. -/
  a_pos : 0 < a
  /-- The `o(1)` of the circle term. -/
  δ_lim : Tendsto δ atTop (𝓝 0)
  /-- Stokes on `Ω_j`, AU line 216. -/
  stokes : ∀ᶠ j in atTop, B j / 2 - D j / 2 ≤ A j
  /-- Lemma `appU:degzero` applied to `X_j`, AU line 210. -/
  degzero : ∀ᶠ j in atTop, D j ≤ C * Real.sqrt (X j) * Real.sqrt (T j)
  /-- The circle term, AU line 225 (the paper has equality). -/
  circle : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤ B j / 2
  /-- Cauchy Schwarz, AU line 233. -/
  cs : ∀ᶠ j in atTop, A j ≤ Real.sqrt (π / 2) * Real.sqrt (T j) * Real.sqrt (I j)
  /-- H2 of `Qgeo.RangeFree.Hyp`. -/
  H2 : Tendsto I atTop (𝓝 (4 * π ^ 2 / A_cell * P ^ 2))
  /-- H3 of `Qgeo.RangeFree.Hyp`. -/
  H3 : Tendsto X atTop (𝓝 0)
  /-- The `o(1)` of H4. -/
  η_lim : Tendsto η atTop (𝓝 0)
  /-- H4 of `Qgeo.RangeFree.Hyp`. -/
  H4 : ∀ᶠ j in atTop, lo j / hi j ≤ M j * (S0 + η j)
  /-- H5 of `Qgeo.RangeFree.Hyp`. -/
  H5 : Tendsto (fun j => 2 * S0 * mu ^ 2 * M j / lam j ^ 2) atTop (𝓝 a)
  /-- H6 of `Qgeo.RangeFree.Hyp`. -/
  H6 : ∀ j, atil j = a * hi j

/-- The "Combining" display follows from its four inputs. -/
theorem combining {T lam I X A B D δ : ℕ → ℝ} {mu P C : ℝ}
    (stokes : ∀ᶠ j in atTop, B j / 2 - D j / 2 ≤ A j)
    (degzero : ∀ᶠ j in atTop, D j ≤ C * Real.sqrt (X j) * Real.sqrt (T j))
    (circle : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤ B j / 2)
    (cs : ∀ᶠ j in atTop, A j ≤ Real.sqrt (π / 2) * Real.sqrt (T j) * Real.sqrt (I j)) :
    ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤
      Real.sqrt (T j) * (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)) := by
  filter_upwards [stokes, degzero, circle, cs] with j h1 h2 h3 h4
  have e : Real.sqrt (T j) * (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))
      = Real.sqrt (π / 2) * Real.sqrt (T j) * Real.sqrt (I j)
        + (C * Real.sqrt (X j) * Real.sqrt (T j)) / 2 := by ring
  rw [e]
  linarith

/-- The split hypotheses give the hypotheses of `Qgeo.RangeFree`. -/
theorem HypSplit.toHyp {T lo hi lam I X M δ η atil A B D : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : HypSplit T lo hi lam I X M δ η atil A B D A_cell mu S0 a P C) :
    Qgeo.RangeFree.Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C where
  lam_pos := h.lam_pos
  lo_pos := h.lo_pos
  hi_pos := h.hi_pos
  T_nonneg := h.T_nonneg
  I_nonneg := h.I_nonneg
  X_nonneg := h.X_nonneg
  C_nonneg := h.C_nonneg
  P_pos := h.P_pos
  mu_pos := h.mu_pos
  S0_pos := h.S0_pos
  A_cell_pos := h.A_cell_pos
  a_pos := h.a_pos
  δ_lim := h.δ_lim
  H1 := combining h.stokes h.degzero h.circle h.cs
  H2 := h.H2
  H3 := h.H3
  η_lim := h.η_lim
  H4 := h.H4
  H5 := h.H5
  H6 := h.H6

/-- The range-free bound from the split hypotheses: `liminf T_j ã_j / min |h_j| ≥ A_cell / π`. -/
theorem rangefree_split {T lo hi lam I X M δ η atil A B D : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : HypSplit T lo hi lam I X M δ η atil A B D A_cell mu S0 a P C) :
    ((A_cell / π : ℝ) : EReal) ≤
      liminf (fun j => ((T j * atil j / lo j : ℝ) : EReal)) atTop :=
  Qgeo.RangeFree.rangefree h.toHyp

end Qgeo.RangeFreeSplit

#print axioms Qgeo.RangeFreeSplit.combining
#print axioms Qgeo.RangeFreeSplit.HypSplit.toHyp
#print axioms Qgeo.RangeFreeSplit.rangefree_split
