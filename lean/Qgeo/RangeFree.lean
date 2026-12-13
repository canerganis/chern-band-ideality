import Mathlib

/-!
# The range-free bound, conditional on displayed lines of the paper

This file is a theorem CONDITIONAL on displays of the paper. It is NOT a proof of the
band statement (Corollary `cor:rangefree` of `qgeo/paper/main.tex`, about line 225).
The band map `h`, the functional `T`, the blow-up and the bubble are not formalised here.
Everything is about real sequences and real constants. A reader who accepts the displayed
lines listed below as hypotheses gets the conclusion of `cor:rangefree` from Lean, including
every constant: `π`, the factors `2`, `A_BZ = 4 π² / A_cell`, and the cancellation of `|μ|`
and of the pole factor `P`.

Case covered: aligned bubble (`e_∞ = ẑ`), constant bubble factor `S₀ > 0`, any lattice.

## What stays on paper

The index `j` of every sequence in this file runs over the subsequence of
`cor:rangefree` (MT lines 225 to 229, "along this subsequence"): the subsequence on which
`h_j / max |h_j| → f e_∞`, the bubble datum `(c_j, λ_j, μ, S₀)` exists and the limit
profile `f` with `Hess f(k₀) = a I` is defined. So `a` is a number of the limit profile of
that subsequence, not a quantity of a single band, and the conclusion is a `liminf` along
that subsequence only. The existence of this subsequence, the hypothesis `|deg n_j| = 1`
(and the other hypotheses of `thm:Uprime`: fixed finite hopping set, `r_j → 0`, `T_j / r_j`
bounded), the reduction to the aligned constant factor case (the other cases give
`T_j / r_j → ∞`), and every displayed line used as a hypothesis below are NOT proved here.
They stay on paper.

## Dictionary (Lean name, paper object)

* `T j`    : the deficit `T_j`.
* `lo j`   : `min |h_j|` (not normalised).
* `hi j`   : `max |h_j|` (not normalised). The gap ratio is `r_j = lo j / hi j`.
* `lam j`  : the bubble scale `λ_j`.
* `I j`    : the weight integral `I_j = ∫_{Ω_j} (1 + |w'_j|²)² d²k`.
* `X j`    : the area `|X_j|` of the degree zero piece.
* `M j`    : the bubble amplitude `M_j = sup_{|κ|≤1} |h_j(c_j + λ_j κ)|` of the map normalised
             to `max |h_j| = 1` as in (S1) of `app_unconditional.tex` line 5.
* `mu`     : `|μ|`.
* `S0`     : the constant bubble factor `S₀`.
* `a`      : `a = lim 2 S₀ |μ|² M_j / λ_j²`.
* `P`      : the pole factor `2 / (1 - p·ẑ)`; only `P > 0` is used.
* `C`      : `C_ε`.
* `A_cell` : the cell area; `A_BZ = 4 π² / A_cell`.
* `δ`, `η` : the two `o(1)` terms of the paper.
* `atil j` : `ã_j = a · max |h_j|`.

## Hypotheses and their sources

Paths are relative to `qgeo/`. `PU` is `proof_unconditional.md`, `AU` is
`paper/app_unconditional.tex`, `MT` is `paper/main.tex`.

* `H1` (`Hyp.H1`): the "Combining" display of Step 2,
  `T_j^{1/2} [ (π/2)^{1/2} I_j^{1/2} + (C_ε/2) |X_j|^{1/2} ] ≥ (π λ_j/|μ|) (2/(1 - p·ẑ)) (1 + o(1))`.
  AU lines 233 to 236; PU line 196. It is written in the square lattice proof; the general
  lattice proof (AU line 303, PU line 256) says that this proof "goes through", so for a
  general lattice H1 is inherited by reference, not redisplayed.
* `H2` (`Hyp.H2`): `I_j → A_BZ (2/(1 - p·e_∞))²`, change 2 of the general lattice proof,
  AU line 309, PU line 260. In the aligned case `e_∞ = ẑ` this is `A_BZ · P²`.
  `A_BZ = 4π²/A_cell`: AU line 301, PU line 246.
* `H3` (`Hyp.H3`): `|X_j| → 0`, AU line 212, PU line 176.
* `H4` (`Hyp.H4`): `r_j ≤ M_j (S₀ + o(1))`, the first inequality of display (appU:eq:r),
  AU line 251 (PU line 212, display (5.3)); restated in AU line 264. The paper writes
  `r_j = min |h_j|` under the normalisation `max |h_j| = 1` of (S1); here `r_j = lo j / hi j`.
* `H5` (`Hyp.H5`): `a = lim 2 S₀ |μ|² M_j / λ_j²`, AU line 264, PU line 226. The paper has
  `a ≥ 0`; `a > 0` is the case of `cor:rangefree` (MT line 226).
* `H6` (`Hyp.H6`): `ã_j = a · max |h_j|`, MT line 226.
* Sign conditions: `λ_j > 0`, `lo_j > 0`, `hi_j > 0`, `T_j ≥ 0`, `I_j ≥ 0`, `X_j ≥ 0`,
  `C_ε ≥ 0`, `P > 0`, `|μ| > 0`, `S₀ > 0`, `A_cell > 0`, `a > 0`.

## Results

* `lattice_lower_bound`: `T_j ≥ (2π λ_j² / (A_BZ |μ|²)) (1 - o(1))` (AU line 311) from H1 to H3.
* `ratio_upper_bound`: `r_j ≤ (λ_j² / (2|μ|²)) (a + o(1))` (AU line 264) from H4, H5.
* `liminf_T_div_r`: `liminf T_j / r_j ≥ A_cell / (π a)`.
* `liminf_T_div_r_astar`: with `a ≤ a*`, `liminf T_j / r_j ≥ A_cell / (π a*)`.
* `rangefree`: `liminf T_j ã_j / min |h_j| ≥ A_cell / π`, the conclusion of `cor:rangefree`.
* `witness`: explicit data satisfying every hypothesis with `T_j ã_j / lo_j = A_cell / π`
  for every `j`.

All `liminf`s are taken in `EReal`, a complete linear order, so they are the mathematical
`liminf` also when the sequence is unbounded (no junk value). `rangefree_eventually` gives
the same conclusion in the unfolded form `∀ c < A_cell/π, eventually c < T_j ã_j / lo_j`.
-/

namespace Qgeo.RangeFree

open Filter Topology Real

/-- Generic step: a real minorant with a real limit bounds the `EReal` liminf from below. -/
theorem ereal_le_liminf_of_tendsto {u q : ℕ → ℝ} {L : ℝ}
    (hq : Tendsto q atTop (𝓝 L)) (h : ∀ᶠ j in atTop, q j ≤ u j) :
    ((L : ℝ) : EReal) ≤ liminf (fun j => ((u j : ℝ) : EReal)) atTop := by
  have h1 : Tendsto (fun j => ((q j : ℝ) : EReal)) atTop (𝓝 ((L : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp hq
  rw [← h1.liminf_eq]
  exact liminf_le_liminf (h.mono fun j hj => EReal.coe_le_coe_iff.mpr hj)

/-- The same step in unfolded form. -/
theorem eventually_lt_of_tendsto {u q : ℕ → ℝ} {L : ℝ}
    (hq : Tendsto q atTop (𝓝 L)) (h : ∀ᶠ j in atTop, q j ≤ u j) :
    ∀ c : ℝ, c < L → ∀ᶠ j in atTop, c < u j := by
  intro c hc
  filter_upwards [hq.eventually (lt_mem_nhds hc), h] with j h1 h2
  exact lt_of_lt_of_le h1 h2

/-- Step 2 of the paper in the form `T_j ≥ κ_j λ_j²` with `κ_j → 2π / (A_BZ |μ|²)`. -/
theorem lower_bound_kappa (T I X lam δ : ℕ → ℝ) (A_BZ mu P C : ℝ)
    (hlam : ∀ j, 0 < lam j) (hT : ∀ j, 0 ≤ T j) (hBZ : 0 < A_BZ) (hmu : 0 < mu)
    (hP : 0 < P) (hδ : Tendsto δ atTop (𝓝 0))
    (H1 : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤
      Real.sqrt (T j) * (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)))
    (H2 : Tendsto I atTop (𝓝 (A_BZ * P ^ 2))) (H3 : Tendsto X atTop (𝓝 0)) :
    ∃ κ : ℕ → ℝ, Tendsto κ atTop (𝓝 (2 * π / (A_BZ * mu ^ 2))) ∧
      ∀ᶠ j in atTop, 0 ≤ κ j ∧ κ j * lam j ^ 2 ≤ T j := by
  have hB : Tendsto (fun j => Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))
      atTop (𝓝 (Real.sqrt (π / 2) * Real.sqrt (A_BZ * P ^ 2))) := by
    have h := (H2.sqrt.const_mul (Real.sqrt (π / 2))).add (H3.sqrt.const_mul (C / 2))
    rwa [Real.sqrt_zero, mul_zero, add_zero] at h
  have hB0 : 0 < Real.sqrt (π / 2) * Real.sqrt (A_BZ * P ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hB0sq : (Real.sqrt (π / 2) * Real.sqrt (A_BZ * P ^ 2)) ^ 2 = π / 2 * (A_BZ * P ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hδ1 : Tendsto (fun j => 1 + δ j) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hδ
    rwa [add_zero] at h
  have hρ : Tendsto (fun j => (π * P / mu) * (1 + δ j) /
      (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))) atTop
      (𝓝 ((π * P / mu) * 1 / (Real.sqrt (π / 2) * Real.sqrt (A_BZ * P ^ 2)))) :=
    (hδ1.const_mul (π * P / mu)).div hB hB0.ne'
  have hlim : ((π * P / mu) * 1 / (Real.sqrt (π / 2) * Real.sqrt (A_BZ * P ^ 2))) ^ 2
      = 2 * π / (A_BZ * mu ^ 2) := by
    rw [div_pow, hB0sq]
    have := hBZ.ne'
    have := hmu.ne'
    have := hP.ne'
    have := Real.pi_pos.ne'
    first
      | (field_simp; ring)
      | field_simp
  refine ⟨fun j => ((π * P / mu) * (1 + δ j) /
      (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))) ^ 2, ?_, ?_⟩
  · rw [← hlim]
    exact hρ.pow 2
  · filter_upwards [H1, hB.eventually (lt_mem_nhds hB0), hδ1.eventually (lt_mem_nhds one_pos)]
      with j h1 hBj hδj
    have hc : 0 ≤ π * P / mu := by positivity
    have hρ0 : 0 ≤ (π * P / mu) * (1 + δ j) /
        (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)) :=
      div_nonneg (mul_nonneg hc hδj.le) hBj.le
    have hρle : (π * P / mu) * (1 + δ j) /
        (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)) * lam j
        ≤ Real.sqrt (T j) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hBj]
      calc (π * P / mu) * (1 + δ j) * lam j = (π * lam j / mu) * P * (1 + δ j) := by ring
        _ ≤ _ := h1
    refine ⟨sq_nonneg _, ?_⟩
    calc ((π * P / mu) * (1 + δ j) /
          (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))) ^ 2 * lam j ^ 2
        = ((π * P / mu) * (1 + δ j) /
          (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)) * lam j) ^ 2 := by
          ring
      _ ≤ Real.sqrt (T j) ^ 2 := pow_le_pow_left₀ (mul_nonneg hρ0 (hlam j).le) hρle 2
      _ = T j := Real.sq_sqrt (hT j)

/-- General lattice lower bound (AU line 311, aligned case `A(p) = 1`):
`T_j ≥ (2π λ_j² / (A_BZ |μ|²)) (1 - ε_j)` eventually, with `ε_j → 0`. -/
theorem lattice_lower_bound (T I X lam δ : ℕ → ℝ) (A_BZ mu P C : ℝ)
    (hlam : ∀ j, 0 < lam j) (hT : ∀ j, 0 ≤ T j) (hBZ : 0 < A_BZ) (hmu : 0 < mu)
    (hP : 0 < P) (hδ : Tendsto δ atTop (𝓝 0))
    (H1 : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤
      Real.sqrt (T j) * (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j)))
    (H2 : Tendsto I atTop (𝓝 (A_BZ * P ^ 2))) (H3 : Tendsto X atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, 2 * π * lam j ^ 2 / (A_BZ * mu ^ 2) * (1 - ε j) ≤ T j := by
  obtain ⟨κ, hκ, hev⟩ :=
    lower_bound_kappa T I X lam δ A_BZ mu P C hlam hT hBZ hmu hP hδ H1 H2 H3
  have hK : 0 < 2 * π / (A_BZ * mu ^ 2) := by positivity
  refine ⟨fun j => 1 - κ j / (2 * π / (A_BZ * mu ^ 2)), ?_, ?_⟩
  · have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (hκ.div_const (2 * π / (A_BZ * mu ^ 2)))
    rwa [div_self hK.ne', sub_self] at h
  · filter_upwards [hev] with j hj
    have e : 2 * π * lam j ^ 2 / (A_BZ * mu ^ 2) * (1 - (1 - κ j / (2 * π / (A_BZ * mu ^ 2))))
        = κ j * lam j ^ 2 := by
      rw [show (1 : ℝ) - (1 - κ j / (2 * π / (A_BZ * mu ^ 2))) = κ j / (2 * π / (A_BZ * mu ^ 2))
        by ring]
      have := hBZ.ne'
      have := hmu.ne'
      have := Real.pi_pos.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    exact hj.2

/-- Step 4 in the form `r_j ≤ (λ_j² / (2|μ|²)) α_j` with `α_j → a`. -/
theorem ratio_upper_alpha (lo hi lam M η : ℕ → ℝ) (mu S0 a : ℝ)
    (hlam : ∀ j, 0 < lam j) (hmu : 0 < mu) (hS0 : 0 < S0) (hη : Tendsto η atTop (𝓝 0))
    (H4 : ∀ᶠ j in atTop, lo j / hi j ≤ M j * (S0 + η j))
    (H5 : Tendsto (fun j => 2 * S0 * mu ^ 2 * M j / lam j ^ 2) atTop (𝓝 a)) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 a) ∧
      ∀ᶠ j in atTop, lo j / hi j ≤ lam j ^ 2 / (2 * mu ^ 2) * α j := by
  refine ⟨fun j => 2 * mu ^ 2 * M j * (S0 + η j) / lam j ^ 2, ?_, ?_⟩
  · have hS : Tendsto (fun j => (S0 + η j) / S0) atTop (𝓝 ((S0 + 0) / S0)) :=
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => S0) atTop (𝓝 S0)).add hη).div_const S0
    rw [add_zero, div_self hS0.ne'] at hS
    have h := H5.mul hS
    rw [mul_one] at h
    refine h.congr (fun j => ?_)
    have := (hlam j).ne'
    have := hS0.ne'
    first
      | (field_simp; ring)
      | field_simp
  · filter_upwards [H4] with j hj
    have e : lam j ^ 2 / (2 * mu ^ 2) * (2 * mu ^ 2 * M j * (S0 + η j) / lam j ^ 2)
        = M j * (S0 + η j) := by
      have := (hlam j).ne'
      have := hmu.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    exact hj

/-- Step 4 (AU line 264): `r_j ≤ (λ_j² / (2|μ|²)) (a + ε_j)` eventually, with `ε_j → 0`. -/
theorem ratio_upper_bound (lo hi lam M η : ℕ → ℝ) (mu S0 a : ℝ)
    (hlam : ∀ j, 0 < lam j) (hmu : 0 < mu) (hS0 : 0 < S0) (hη : Tendsto η atTop (𝓝 0))
    (H4 : ∀ᶠ j in atTop, lo j / hi j ≤ M j * (S0 + η j))
    (H5 : Tendsto (fun j => 2 * S0 * mu ^ 2 * M j / lam j ^ 2) atTop (𝓝 a)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, lo j / hi j ≤ lam j ^ 2 / (2 * mu ^ 2) * (a + ε j) := by
  obtain ⟨α, hα, hev⟩ := ratio_upper_alpha lo hi lam M η mu S0 a hlam hmu hS0 hη H4 H5
  refine ⟨fun j => α j - a, ?_, ?_⟩
  · have h := hα.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))
    rwa [sub_self] at h
  · filter_upwards [hev] with j hj
    have e : a + (α j - a) = α j := by ring
    rw [e]
    exact hj

/-- All hypotheses of the aligned, constant factor case. Each field cites its paper line;
see the module docstring. -/
structure Hyp (T lo hi lam I X M δ η atil : ℕ → ℝ) (A_cell mu S0 a P C : ℝ) : Prop where
  /-- `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- `min |h_j| > 0` (h_j has no zero). -/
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
  /-- `a > 0` (MT line 226). -/
  a_pos : 0 < a
  /-- The `o(1)` of H1. -/
  δ_lim : Tendsto δ atTop (𝓝 0)
  /-- H1, the "Combining" display, AU lines 233 to 236, PU line 196. -/
  H1 : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤
    Real.sqrt (T j) * (Real.sqrt (π / 2) * Real.sqrt (I j) + C / 2 * Real.sqrt (X j))
  /-- H2, `I_j → A_BZ P²` with `A_BZ = 4π²/A_cell`, AU lines 301 and 309, PU lines 246 and 260. -/
  H2 : Tendsto I atTop (𝓝 (4 * π ^ 2 / A_cell * P ^ 2))
  /-- H3, `|X_j| → 0`, AU line 212, PU line 176. -/
  H3 : Tendsto X atTop (𝓝 0)
  /-- The `o(1)` of H4. -/
  η_lim : Tendsto η atTop (𝓝 0)
  /-- H4, `r_j ≤ M_j (S₀ + o(1))`, AU line 251 (first inequality), PU line 212. -/
  H4 : ∀ᶠ j in atTop, lo j / hi j ≤ M j * (S0 + η j)
  /-- H5, `2 S₀ |μ|² M_j / λ_j² → a`, AU line 264, PU line 226. -/
  H5 : Tendsto (fun j => 2 * S0 * mu ^ 2 * M j / lam j ^ 2) atTop (𝓝 a)
  /-- H6, `ã_j = a max |h_j|`, MT line 226. -/
  H6 : ∀ j, atil j = a * hi j

/-- Core: a real minorant of `T_j / r_j` with limit `A_cell / (π a)`. -/
theorem core {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 (A_cell / (π * a))) ∧
      ∀ᶠ j in atTop, 0 ≤ q j ∧ q j ≤ T j / (lo j / hi j) := by
  have hBZ : 0 < 4 * π ^ 2 / A_cell := by
    have := h.A_cell_pos
    positivity
  obtain ⟨κ, hκ, hκev⟩ := lower_bound_kappa T I X lam δ (4 * π ^ 2 / A_cell) mu P C
    h.lam_pos h.T_nonneg hBZ h.mu_pos h.P_pos h.δ_lim h.H1 h.H2 h.H3
  obtain ⟨α, hα, hαev⟩ := ratio_upper_alpha lo hi lam M η mu S0 a
    h.lam_pos h.mu_pos h.S0_pos h.η_lim h.H4 h.H5
  have hmu := h.mu_pos
  have ha := h.a_pos
  have hA := h.A_cell_pos
  refine ⟨fun j => 2 * mu ^ 2 * κ j / α j, ?_, ?_⟩
  · have hq := (hκ.const_mul (2 * mu ^ 2)).div hα ha.ne'
    have e : 2 * mu ^ 2 * (2 * π / (4 * π ^ 2 / A_cell * mu ^ 2)) / a = A_cell / (π * a) := by
      have := hmu.ne'
      have := ha.ne'
      have := hA.ne'
      have := Real.pi_pos.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e] at hq
    exact hq
  · filter_upwards [hκev, hαev, hα.eventually (lt_mem_nhds ha)] with j hκj hr hαj
    have hq0 : 0 ≤ 2 * mu ^ 2 * κ j / α j := div_nonneg (mul_nonneg (by positivity) hκj.1) hαj.le
    refine ⟨hq0, ?_⟩
    have hr0 : 0 < lo j / hi j := div_pos (h.lo_pos j) (h.hi_pos j)
    rw [le_div_iff₀ hr0]
    have hl := (h.lam_pos j).ne'
    calc 2 * mu ^ 2 * κ j / α j * (lo j / hi j)
        ≤ 2 * mu ^ 2 * κ j / α j * (lam j ^ 2 / (2 * mu ^ 2) * α j) :=
          mul_le_mul_of_nonneg_left hr hq0
      _ = κ j * lam j ^ 2 := by
          have := hmu.ne'
          have := hαj.ne'
          first
            | (field_simp; ring)
            | field_simp
      _ ≤ T j := hκj.2

/-- `liminf_j T_j / r_j ≥ A_cell / (π a)`, liminf in `EReal`. -/
theorem liminf_T_div_r {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) :
    ((A_cell / (π * a) : ℝ) : EReal) ≤
      liminf (fun j => ((T j / (lo j / hi j) : ℝ) : EReal)) atTop := by
  obtain ⟨q, hq, hev⟩ := core h
  exact ereal_le_liminf_of_tendsto hq (hev.mono fun j hj => hj.2)

/-- With `a ≤ a*`: `liminf_j T_j / r_j ≥ A_cell / (π a*)`, liminf in `EReal`. -/
theorem liminf_T_div_r_astar {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (astar : ℝ) (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) (ha : a ≤ astar) :
    ((A_cell / (π * astar) : ℝ) : EReal) ≤
      liminf (fun j => ((T j / (lo j / hi j) : ℝ) : EReal)) atTop := by
  refine le_trans ?_ (liminf_T_div_r h)
  apply EReal.coe_le_coe_iff.mpr
  have hA := h.A_cell_pos
  have hpa : 0 < π * a := mul_pos Real.pi_pos h.a_pos
  exact div_le_div_of_nonneg_left hA.le hpa (mul_le_mul_of_nonneg_left ha Real.pi_pos.le)

/-- A real minorant of `T_j ã_j / min |h_j|` with limit `A_cell / π`. -/
theorem core_rangefree {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 (A_cell / π)) ∧
      ∀ᶠ j in atTop, q j ≤ T j * atil j / lo j := by
  obtain ⟨q, hq, hev⟩ := core h
  have ha := h.a_pos
  refine ⟨fun j => a * q j, ?_, ?_⟩
  · have h1 := hq.const_mul a
    have e : a * (A_cell / (π * a)) = A_cell / π := by
      have := ha.ne'
      have := Real.pi_pos.ne'
      first
        | (field_simp; ring)
        | field_simp
    rwa [e] at h1
  · filter_upwards [hev] with j hj
    have e : T j * atil j / lo j = a * (T j / (lo j / hi j)) := by
      rw [h.H6 j]
      have := (h.lo_pos j).ne'
      have := (h.hi_pos j).ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hj.2 ha.le

/-- Corollary `cor:rangefree` (MT line 225), conditional on H1 to H6:
`liminf_j T_j ã_j / min |h_j| ≥ A_cell / π`, liminf in `EReal`. -/
theorem rangefree {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) :
    ((A_cell / π : ℝ) : EReal) ≤
      liminf (fun j => ((T j * atil j / lo j : ℝ) : EReal)) atTop := by
  obtain ⟨q, hq, hev⟩ := core_rangefree h
  exact ereal_le_liminf_of_tendsto hq hev

/-- `rangefree` in unfolded form: every `c < A_cell/π` is eventually below the ratio. -/
theorem rangefree_eventually {T lo hi lam I X M δ η atil : ℕ → ℝ} {A_cell mu S0 a P C : ℝ}
    (h : Hyp T lo hi lam I X M δ η atil A_cell mu S0 a P C) :
    ∀ c : ℝ, c < A_cell / π → ∀ᶠ j in atTop, c < T j * atil j / lo j := by
  obtain ⟨q, hq, hev⟩ := core_rangefree h
  exact eventually_lt_of_tendsto hq hev

/-- Witness: for all positive `A_cell, |μ|, S₀, a, P`, explicit sequences satisfy every
hypothesis (with `δ = η = 0`, `X = 0`, `C_ε = 0`, `λ_j = 1/(j+1)`, `max |h_j| = 1`) and
`T_j ã_j / lo_j = A_cell / π` for every `j`. So the hypotheses are jointly satisfiable and
the constant `A_cell / π` is exactly what they give. -/
theorem witness (A_cell mu S0 a P : ℝ) (hA : 0 < A_cell) (hmu : 0 < mu) (hS0 : 0 < S0)
    (ha : 0 < a) (hP : 0 < P) :
    Hyp (fun j => A_cell * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * π * mu ^ 2))
      (fun j => S0 * (a * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * S0 * mu ^ 2)))
      (fun _ => 1)
      (fun j => 1 / ((j : ℝ) + 1))
      (fun _ => 4 * π ^ 2 / A_cell * P ^ 2)
      (fun _ => 0)
      (fun j => a * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * S0 * mu ^ 2))
      (fun _ => 0) (fun _ => 0)
      (fun _ => a * 1)
      A_cell mu S0 a P 0 ∧
    ∀ j : ℕ, (A_cell * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * π * mu ^ 2)) * (a * 1) /
      (S0 * (a * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * S0 * mu ^ 2))) = A_cell / π := by
  have hpi := Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, le_refl 0, hP, hmu, hS0, hA, ha, tendsto_const_nhds, ?_,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro j; try dsimp only
    positivity
  · intro j; try dsimp only
    positivity
  · intro j; try dsimp only
    positivity
  · intro j; try dsimp only
    positivity
  · intro j; try dsimp only
    positivity
  · intro j; exact le_refl 0
  · refine Eventually.of_forall fun j => le_of_eq ?_
    try dsimp only
    have hl : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hT0 : 0 ≤ A_cell * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * π * mu ^ 2) := by positivity
    have hT1 : 0 ≤ A_cell * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * π * mu ^ 2) * (π / 2) := by
      positivity
    symm
    rw [zero_div, zero_mul, add_zero, ← mul_assoc, ← Real.sqrt_mul hT0 (π / 2),
      ← Real.sqrt_mul hT1 (4 * π ^ 2 / A_cell * P ^ 2)]
    have e : A_cell * (1 / ((j : ℝ) + 1)) ^ 2 / (2 * π * mu ^ 2) * (π / 2) *
        (4 * π ^ 2 / A_cell * P ^ 2) = (π * (1 / ((j : ℝ) + 1)) / mu * P * (1 + 0)) ^ 2 := by
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have := hA.ne'
      have := hmu.ne'
      have := hpi.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    exact Real.sqrt_sq (by positivity)
  · refine Eventually.of_forall fun j => le_of_eq ?_
    try dsimp only
    ring
  · refine tendsto_const_nhds.congr (fun j => ?_)
    try dsimp only
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hl : (1 / ((j : ℝ) + 1)) ≠ 0 := by positivity
    have := hS0.ne'
    have := hmu.ne'
    first
      | (field_simp; ring)
      | field_simp
  · intro j
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hl : (1 / ((j : ℝ) + 1)) ≠ 0 := by positivity
    have := hS0.ne'
    have := hmu.ne'
    have := ha.ne'
    have := hpi.ne'
    first
      | (field_simp; ring)
      | field_simp

end Qgeo.RangeFree

#print axioms Qgeo.RangeFree.ereal_le_liminf_of_tendsto
#print axioms Qgeo.RangeFree.eventually_lt_of_tendsto
#print axioms Qgeo.RangeFree.lower_bound_kappa
#print axioms Qgeo.RangeFree.lattice_lower_bound
#print axioms Qgeo.RangeFree.ratio_upper_alpha
#print axioms Qgeo.RangeFree.ratio_upper_bound
#print axioms Qgeo.RangeFree.core
#print axioms Qgeo.RangeFree.liminf_T_div_r
#print axioms Qgeo.RangeFree.liminf_T_div_r_astar
#print axioms Qgeo.RangeFree.core_rangefree
#print axioms Qgeo.RangeFree.rangefree
#print axioms Qgeo.RangeFree.rangefree_eventually
#print axioms Qgeo.RangeFree.witness
