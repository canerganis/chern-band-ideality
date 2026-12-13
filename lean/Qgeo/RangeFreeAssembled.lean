import Qgeo.RangeFreeSplit
import Qgeo.WeightedCS
import Qgeo.CircleTerm

/-!
# The range-free bound with the circle term and Cauchy Schwarz discharged

No new mathematics. This file joins `Qgeo.RangeFreeSplit`, `Qgeo.WeightedCS` and
`Qgeo.CircleTerm` into one theorem, `rangefree_assembled`:

  `((A_cell / π : ℝ) : EReal) ≤ liminf (fun j => ((T j * atil j / lo j : ℝ) : EReal)) atTop`.

Compared with `Qgeo.RangeFreeSplit.HypSplit`:

* the input `cs` (AU line 233) is no longer assumed. It is proved by
  `Qgeo.WeightedCS.cs_eventually` from a measure space, the sets `Ω j`, the functions
  `g j` (role of `∂_z w'_j`) and `w j` (role of `w'_j`) and the hypotheses listed below;
* the input `circle` (AU lines 219 to 226) and the sequence `δ` with `δ_lim` are no longer
  assumed. They are produced by `Qgeo.CircleTerm.circle_term_scaled` from uniform convergence
  of the rescaled maps on the circle `∂O`. No `δ` appears in the statement;
* `B j` is no longer a free sequence: it is `bubbleB … j = ‖∮_{c_j + λ_j ∂O} W_j dz̄‖`;
* `mu` is `‖μ‖` for the complex `μ`, and `P` is `1 / ‖α‖ ^ 2`. The fields `mu_pos`, `P_pos`
  disappear (they follow from `μ ≠ 0`, `α ≠ 0`).

Case covered, as in `Qgeo.RangeFree`: aligned bubble (`e_∞ = ẑ`) and constant bubble factor
`S₀ > 0`. Only there is the limit of `I_j` equal to `A_BZ P²` with the same `P = 1/|α|²` as in the
circle term, which is how `H2` is written (AU 229, 241, 260). The other cases give
`T_j / r_j → ∞` in the paper and are not formalised.

Paper: `qgeo/paper/app_unconditional.tex` (AU), `qgeo/paper/main.tex` (MT),
`qgeo/proof_unconditional.md` (PU).

## What remains a hypothesis, and which tool each one is

* `stokes`: `B_j/2 - D_j/2 ≤ A_j`. Stokes on `Ω_j`, AU line 216.
* `degzero`: `D_j ≤ C_ε |X_j|^{1/2} T_j^{1/2}`. Lemma `appU:degzero` applied to `X_j`,
  AU line 210.
* `W_cont`, `W_unif`: the rescaled maps `κ ↦ W_j (c_j + λ_j κ)` are continuous on `∂O` and
  converge uniformly there to `w'_N`. Uniform convergence at the bubble
  (`n̂_j → N_μ` in `C^1` on `Ō`), AU lines 219 to 223.
* `α_ne`, `μ_ne`, `κp_mem`: `α ≠ 0`, `μ ≠ 0`, `κ_p ∈ O` (from `p ≠ ẑ` and the geometry of
  `R_1`, AU lines 221 to 223). That `w'_N` is the coordinate of `R_1 N_μ` and that
  `P = 1/|α|² = 2/(1 - p·ẑ)` stay on paper (see `Qgeo.CircleTerm`).
* `e_int`, `W_int`: integrability of the density `e_j` and of the weight `(1 + |w'_j|²)²` on
  `Ω_j`. Finite area of `Ω_j`, continuity of `e_j` on the compact torus, and the bound
  `(1 + |w'_j|²)² ≤ (1 + ω_+²)²` on `Ω_j` (AU line 228).
* `A_eq`: `A_j = |∫_{Ω_j} ∂_z w'_j d²k|`, the definition of `A_j` (AU line 216), with `g j`
  in the role of `∂_z w'_j`.
* `e_le_T`: `∫_{Ω_j} e_j ≤ T_j`. The identity of (S2) (AU line 9) that the excess density
  is `(2/π) |∂_z w|² / (1 + |w|²)²`, plus `T_j = ∫_torus e_j` and `e_j ≥ 0`.
* `I_eq`: `I_j = ∫_{Ω_j} (1 + |w'_j|²)² d²k`, the definition of `I_j`.
* `H2`: `I_j → A_BZ P²`. Dominated convergence for `I_j` (change 2 of the general lattice
  proof, AU lines 301 and 309, PU lines 246 and 260).
* `H3`: `|X_j| → 0`, AU line 212, PU line 176.
* `η_lim`, `H4`: `r_j ≤ M_j (S₀ + o(1))`, AU line 251, PU line 212.
* `H5`: `2 S₀ |μ|² M_j / λ_j² → a`, AU line 264, PU line 226.
* `H6`: `ã_j = a max |h_j|`, MT line 226.
* Signs: `λ_j > 0`, `lo_j > 0`, `hi_j > 0`, `T_j ≥ 0`, `I_j ≥ 0`, `|X_j| ≥ 0`, `C_ε ≥ 0`,
  `S₀ > 0`, `A_cell > 0`, `a > 0`.

## Still not formalised

The band map `h_j`, the functional `T`, the stereographic coordinate `w'_j`, the sets `Ω_j`,
`X_j`, the torus with its Lebesgue measure, the bubble and its subsequence are NOT formalised.
The measure space `K`, the sets `Ω j` and the functions `g j`, `w j`, `W_j` are abstract; the
identification of them with the paper's objects stays on paper, as do all the facts listed
above. Like its three inputs, this theorem is CONDITIONAL.

## Satisfiability

`witness` gives explicit data (one point space, `α = μ = 1`, `β = κ_p = c = 0`, `R = 1`,
`λ_j = 1`, `W_j = w'_N`) that satisfies every field of `HypAssembled`, so the hypotheses are
jointly satisfiable. In that instance `T_j = j + 1` grows, so it does not test sharpness of
the constant; sharpness at the level of real sequences is `Qgeo.RangeFree.witness`.
-/

namespace Qgeo.RangeFreeAssembled

open Filter Topology Real MeasureTheory

/-- `B_j = ‖∮_{c_j + λ_j ∂O} W_j dz̄‖`, the circle around the bubble, with `∂O = C(c, R)`.
This is the quantity named `B` in `Qgeo.RangeFreeSplit`. -/
noncomputable def bubbleB (Wb : ℕ → ℂ → ℂ) (cj : ℕ → ℂ) (lam : ℕ → ℝ) (c : ℂ) (R : ℝ)
    (j : ℕ) : ℝ :=
  ‖Qgeo.CircleTerm.cbarIntegral (Wb j) (cj j + lam j * c) (lam j * R)‖

/-- All hypotheses of the assembled range-free bound. Compared with
`Qgeo.RangeFreeSplit.HypSplit`, `cs` is replaced by the hypotheses of
`Qgeo.WeightedCS.cs_eventually`, and `circle`, `δ_lim` by those of
`Qgeo.CircleTerm.circle_term_scaled`; `mu = ‖μ‖`, `P = 1 / ‖α‖ ^ 2`, `B = bubbleB`.

Parameters: `vol` the measure on the torus `K`, `Ω j` the set `Ω_j`, `g j` the role of
`∂_z w'_j`, `w j` the role of `w'_j`; `Wb j` the coordinate `w'_j` near the bubble, `cj j` the
bubble centre, `α β μ κp` the data of `w'_N`, `C(c, R)` the circle `∂O`; the real sequences and
constants are those of `Qgeo.RangeFree` (see its dictionary). -/
structure HypAssembled {K : Type*} [MeasurableSpace K] (vol : Measure K) (Ω : ℕ → Set K)
    (g w : ℕ → K → ℂ) (Wb : ℕ → ℂ → ℂ) (cj : ℕ → ℂ) (α β μ κp c : ℂ) (R : ℝ)
    (T lo hi lam I X M η atil A D : ℕ → ℝ) (A_cell S0 a C : ℝ) : Prop where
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
  /-- `S₀ > 0`. -/
  S0_pos : 0 < S0
  /-- `A_cell > 0`. -/
  A_cell_pos : 0 < A_cell
  /-- `a > 0`, MT line 226. -/
  a_pos : 0 < a
  /-- `α ≠ 0` (from `p ≠ ẑ`), AU lines 221 to 223. -/
  α_ne : α ≠ 0
  /-- `μ ≠ 0`, the bubble `N_μ`, AU line 221. -/
  μ_ne : μ ≠ 0
  /-- `κ_p ∈ O`, the pole of `w'_N` lies inside the circle, AU lines 221 to 223. -/
  κp_mem : κp ∈ Metric.ball c R
  /-- The rescaled maps are continuous on `∂O` (smoothness of the band map). -/
  W_cont : ∀ j, ContinuousOn (fun κ => Wb j (cj j + lam j * κ)) (Metric.sphere c R)
  /-- Uniform convergence at the bubble: `w'_j(c_j + λ_j ·) → w'_N` uniformly on `∂O`
  (from `n̂_j → N_μ` in `C^1` on `Ō`), AU lines 219 to 223. -/
  W_unif : TendstoUniformlyOn (fun j κ => Wb j (cj j + lam j * κ))
    (Qgeo.CircleTerm.wN α β μ κp) atTop (Metric.sphere c R)
  /-- The density `e_j` is integrable on `Ω_j` (continuous on the compact torus). -/
  e_int : ∀ᶠ j in atTop, IntegrableOn (Qgeo.WeightedCS.e (g j) (w j)) (Ω j) vol
  /-- The weight `(1 + |w'_j|²)²` is integrable on `Ω_j` (bounded by `(1 + ω_+²)²` on a set of
  finite area, AU line 228). -/
  W_int : ∀ᶠ j in atTop, IntegrableOn (Qgeo.WeightedCS.W (w j)) (Ω j) vol
  /-- `A_j = |∫_{Ω_j} ∂_z w'_j d²k|`, AU line 216. -/
  A_eq : ∀ᶠ j in atTop, A j = ‖∫ x in Ω j, g j x ∂vol‖
  /-- `∫_{Ω_j} e_j ≤ T_j`: identity (S2), AU line 9, with `T_j = ∫_torus e_j` and `e_j ≥ 0`. -/
  e_le_T : ∀ᶠ j in atTop, ∫ x in Ω j, Qgeo.WeightedCS.e (g j) (w j) x ∂vol ≤ T j
  /-- `I_j = ∫_{Ω_j} (1 + |w'_j|²)² d²k`, the definition of `I_j`. -/
  I_eq : ∀ᶠ j in atTop, I j = ∫ x in Ω j, Qgeo.WeightedCS.W (w j) x ∂vol
  /-- Stokes on `Ω_j`, AU line 216. -/
  stokes : ∀ᶠ j in atTop, bubbleB Wb cj lam c R j / 2 - D j / 2 ≤ A j
  /-- Lemma `appU:degzero` applied to `X_j`, AU line 210. -/
  degzero : ∀ᶠ j in atTop, D j ≤ C * Real.sqrt (X j) * Real.sqrt (T j)
  /-- H2, `I_j → A_BZ P²` with `A_BZ = 4π²/A_cell`, `P = 1/|α|²` (dominated convergence),
  AU lines 301 and 309, PU lines 246 and 260. -/
  H2 : Tendsto I atTop (𝓝 (4 * π ^ 2 / A_cell * (1 / ‖α‖ ^ 2) ^ 2))
  /-- H3, `|X_j| → 0`, AU line 212, PU line 176. -/
  H3 : Tendsto X atTop (𝓝 0)
  /-- The `o(1)` of H4. -/
  η_lim : Tendsto η atTop (𝓝 0)
  /-- H4, `r_j ≤ M_j (S₀ + o(1))`, AU line 251 (first inequality), PU line 212. -/
  H4 : ∀ᶠ j in atTop, lo j / hi j ≤ M j * (S0 + η j)
  /-- H5, `2 S₀ |μ|² M_j / λ_j² → a`, AU line 264, PU line 226. -/
  H5 : Tendsto (fun j => 2 * S0 * ‖μ‖ ^ 2 * M j / lam j ^ 2) atTop (𝓝 a)
  /-- H6, `ã_j = a max |h_j|`, MT line 226. -/
  H6 : ∀ j, atil j = a * hi j

/-- The range-free bound `liminf T_j ã_j / min |h_j| ≥ A_cell / π` (Corollary `cor:rangefree`,
MT line 225), with the Cauchy Schwarz line and the circle term proved, not assumed. -/
theorem rangefree_assembled {K : Type*} [MeasurableSpace K] {vol : Measure K}
    {Ω : ℕ → Set K} {g w : ℕ → K → ℂ} {Wb : ℕ → ℂ → ℂ} {cj : ℕ → ℂ} {α β μ κp c : ℂ} {R : ℝ}
    {T lo hi lam I X M η atil A D : ℕ → ℝ} {A_cell S0 a C : ℝ}
    (h : HypAssembled vol Ω g w Wb cj α β μ κp c R T lo hi lam I X M η atil A D A_cell S0 a C) :
    ((A_cell / π : ℝ) : EReal) ≤
      liminf (fun j => ((T j * atil j / lo j : ℝ) : EReal)) atTop := by
  obtain ⟨δ, hδ, hcirc⟩ := Qgeo.CircleTerm.circle_term_scaled (W := Wb) (lam := lam) (cj := cj)
    h.α_ne h.μ_ne h.κp_mem h.lam_pos h.W_cont h.W_unif
  have hcs : ∀ᶠ j in atTop, A j ≤ Real.sqrt (Real.pi / 2) * Real.sqrt (T j) * Real.sqrt (I j) :=
    Qgeo.WeightedCS.cs_eventually vol Ω g w A T I (by
      filter_upwards [h.e_int, h.W_int, h.A_eq, h.e_le_T, h.I_eq] with j h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩)
  have hα : 0 < ‖α‖ := norm_pos_iff.mpr h.α_ne
  have hP : 0 < 1 / ‖α‖ ^ 2 := by positivity
  exact Qgeo.RangeFreeSplit.rangefree_split (B := bubbleB Wb cj lam c R) (δ := δ)
    { lam_pos := h.lam_pos
      lo_pos := h.lo_pos
      hi_pos := h.hi_pos
      T_nonneg := h.T_nonneg
      I_nonneg := h.I_nonneg
      X_nonneg := h.X_nonneg
      C_nonneg := h.C_nonneg
      P_pos := hP
      mu_pos := norm_pos_iff.mpr h.μ_ne
      S0_pos := h.S0_pos
      A_cell_pos := h.A_cell_pos
      a_pos := h.a_pos
      δ_lim := hδ
      stokes := h.stokes
      degzero := h.degzero
      circle := Eventually.of_forall fun j => (hcirc j).le
      cs := hcs
      H2 := h.H2
      H3 := h.H3
      η_lim := h.η_lim
      H4 := h.H4
      H5 := h.H5
      H6 := h.H6 }

/-! ## Joint satisfiability -/

/-- The rescaled map of the witness is `w'_N` itself. -/
lemma witness_rescaled :
    (fun κ : ℂ => Qgeo.CircleTerm.wN 1 0 1 0 ((0 : ℂ) + ((1 : ℝ) : ℂ) * κ)) =
      Qgeo.CircleTerm.wN 1 0 1 0 := by
  funext κ
  simp

/-- Explicit data satisfying every field of `HypAssembled`: one point space with the Dirac
measure, `Ω_j` everything, `g = w = 0`, `W_j = w'_N` with `α = μ = 1`, `β = κ_p = 0`, `∂O` the
unit circle, `λ_j = 1`, `c_j = 0`, `T_j = j + 1`, `|X_j| = 1/(j+1)`, `C_ε = D_j = 2π`,
`A_cell = 4π²`, `S₀ = M_j = lo_j = hi_j = I_j = 1`, `a = ã_j = 2`, `A_j = η_j = 0`. -/
theorem witness :
    HypAssembled (Measure.dirac ()) (fun _ => (Set.univ : Set Unit)) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ => Qgeo.CircleTerm.wN 1 0 1 0) (fun _ => 0) 1 0 1 0 0 1
      (fun j => (j : ℝ) + 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun j => 1 / ((j : ℝ) + 1)) (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 0)
      (fun _ => 2 * π) (4 * π ^ 2) 1 2 (2 * π) := by
  have hpi : 0 < π := Real.pi_pos
  have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  refine
    { lam_pos := fun _ => one_pos
      lo_pos := fun _ => one_pos
      hi_pos := fun _ => one_pos
      T_nonneg := fun j => by positivity
      I_nonneg := fun _ => zero_le_one
      X_nonneg := fun j => by positivity
      C_nonneg := by positivity
      S0_pos := one_pos
      A_cell_pos := by positivity
      a_pos := two_pos
      α_ne := one_ne_zero
      μ_ne := one_ne_zero
      κp_mem := hmem
      W_cont := fun j => ?_
      W_unif := ?_
      e_int := Eventually.of_forall fun _ => Integrable.of_finite.integrableOn
      W_int := Eventually.of_forall fun _ => Integrable.of_finite.integrableOn
      A_eq := Eventually.of_forall fun _ => ?_
      e_le_T := Eventually.of_forall fun j => ?_
      I_eq := Eventually.of_forall fun _ => ?_
      stokes := Eventually.of_forall fun _ => ?_
      degzero := Eventually.of_forall fun j => ?_
      H2 := ?_
      H3 := tendsto_one_div_add_atTop_nhds_zero_nat
      η_lim := tendsto_const_nhds
      H4 := Eventually.of_forall fun _ => by norm_num
      H5 := ?_
      H6 := fun _ => by norm_num }
  · show ContinuousOn (fun κ : ℂ => Qgeo.CircleTerm.wN 1 0 1 0 ((0 : ℂ) + ((1 : ℝ) : ℂ) * κ))
      (Metric.sphere 0 1)
    rw [witness_rescaled]
    exact Qgeo.CircleTerm.continuousOn_wN one_ne_zero one_ne_zero hmem
  · show TendstoUniformlyOn
      (fun (_ : ℕ) (κ : ℂ) => Qgeo.CircleTerm.wN 1 0 1 0 ((0 : ℂ) + ((1 : ℝ) : ℂ) * κ))
      (Qgeo.CircleTerm.wN 1 0 1 0) atTop (Metric.sphere 0 1)
    rw [witness_rescaled]
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa using hε
  · simp
  · show ∫ x in (Set.univ : Set Unit),
        Qgeo.WeightedCS.e (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) x ∂(Measure.dirac ()) ≤
      (j : ℝ) + 1
    rw [Measure.restrict_univ, integral_dirac]
    simp only [Qgeo.WeightedCS.e, norm_zero]
    norm_num
    try positivity
  · show (1 : ℝ) = ∫ x in (Set.univ : Set Unit),
        Qgeo.WeightedCS.W (fun _ => (0 : ℂ)) x ∂(Measure.dirac ())
    rw [Measure.restrict_univ, integral_dirac]
    simp [Qgeo.WeightedCS.W]
  · show ‖Qgeo.CircleTerm.cbarIntegral (Qgeo.CircleTerm.wN 1 0 1 0)
        ((0 : ℂ) + ((1 : ℝ) : ℂ) * 0) (1 * 1)‖ / 2 - 2 * π / 2 ≤ 0
    rw [show (0 : ℂ) + ((1 : ℝ) : ℂ) * 0 = 0 by simp, show (1 : ℝ) * 1 = 1 by norm_num]
    have hh := Qgeo.CircleTerm.half_norm_cbarIntegral_wN (α := 1) (β := 0) (μ := 1) (κp := 0)
      (c := 0) (R := 1) one_ne_zero one_ne_zero hmem
    rw [norm_one, one_pow, one_mul, div_one] at hh
    linarith
  · show 2 * π ≤ 2 * π * Real.sqrt (1 / ((j : ℝ) + 1)) * Real.sqrt ((j : ℝ) + 1)
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), one_div_mul_cancel (by positivity),
      Real.sqrt_one, mul_one]
  · have e : 4 * π ^ 2 / (4 * π ^ 2) * (1 / ‖(1 : ℂ)‖ ^ 2) ^ 2 = 1 := by
      rw [norm_one, div_self (by positivity)]
      norm_num
    rw [e]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr (fun j => ?_)
    norm_num

end Qgeo.RangeFreeAssembled

#print axioms Qgeo.RangeFreeAssembled.rangefree_assembled
#print axioms Qgeo.RangeFreeAssembled.witness
