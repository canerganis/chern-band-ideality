import Qgeo.Corollaries
import Qgeo.GradientClosed
import Qgeo.PaperForm

/-!
# The range `d` halves of `cor:R2`, `prop:logbound`, `cor:S1`, `cor:R3` with `lem:gradient` closed

Paper: `qgeo/paper/main.tex`. Definitions lines 98 to 121, `thm:R` lines 272 to 277 (display 275), `cor:R2`
lines 279 to 284, `prop:logbound` lines 288 to 294, `thm:S` lines 302 to 307, `cor:S1` lines 309
to 311, `cor:R3` lines 315 to 317, `thm:D` lines 321 to 323, `lem:gradient` lines 692 to 697,
`lem:lambdapi` lines 699 to 704, proofs of the corollaries line 706.

`Qgeo.Corollaries` proves each deduction with every parent a real hypothesis. Here the parent
`Λ² ≤ d²/(2r²)` (`lem:gradient`) is no longer a hypothesis: it is `GradientClosed.lem_gradient_sup_ratio`.
`r > 0` is `GradientClosed.r_mem`. What remains assumed in each theorem is the analytic parent
(`thm:R`, `thm:S`, `thm:D`, the first display of `prop:logbound`) and, where it enters,
`lem:lambdapi`, for the abstract real number `T`.

## Objects
* `Band N d`: an isolated simple band of a range `d` model (the hypotheses of `lem_gradient_sup`):
  `M : RangeDHam N d` (lines 100, 106), a gap `D > 0`, at every `k` a simple eigenvalue `E₀ k` with
  unit eigenvector `ψ₀ k` and every other eigenvalue at distance `≥ D` (lines 103 to 105), and a
  pointwise `tr g` function `TG` (`IsTrG`, lines 113 to 115).
* `Band.Lsq b = ⨆ k, TG k` is `Λ²` (line 121, there `max_k tr g`), `Band.r b = D/W` (line 108).
* `T` is never defined: it is a real number (or a real function on a class of bands) tied to the
  band only through the parent hypothesis.

## How the paper's `Λ` and `λ_π` enter
* `T ≥ c/Λ²` is stated cleared of the division, `c ≤ T·Λ²`. With `Λ² > 0` the two are equivalent;
  in Lean `c/0 = 0`, so the printed form at `Λ² = 0` would read `0 ≤ T` and the corollary would be
  false there. The cleared form forces `Λ² > 0` (on paper `Λ² ≥ 1/(2π)` follows from `|C| = 1`,
  lines 115 to 121, which is not formalised).
* `λ_π` (line 121) is not defined in Lean. Where `thm:R` or `lem:lambdapi` is used, `λ_π` is an
  arbitrary real `lam` with the property the lemma gives: `λ_π ≥ 1/Λ` as `1 ≤ lam·Λ`, `Λ = √Λ²`
  (the proof at line 703 ends with `π ≤ πλ_π²Λ²`), and `λ_π < π`.
* The class theorems (`cor:S1`, `cor:R3`) take a predicate `cls` on bands: the bands with `|C| = 1`
  (not formalised), on which the parents are asserted. Any `cls` is allowed.

## Differences from the printed statements (also in the report)
* `M.W` is the length of an interval containing the spectrum, not necessarily `max E_N − min E_1`,
  and `D` is any lower bound of the gap; so the Lean `r = D/M.W` is at most the paper's `r`. For
  `cor:R2` and `prop:logbound` this gives the paper's bound at a smaller `r` (weaker, still true
  for the true `r` by taking `D`, `W` exact). In `cor:S1`, `cor:R3` the `r` also sits in `r ≤ r_ε`.
* `Λ²` is the supremum of a pointwise choice `TG`; attainment (the paper's `max`) and independence
  of the choice are not proved in `GradientClosed`. The parents are asserted for every choice.
* Extremality (`cor:R3`, line 110) is "`E₀ k` is the lowest, or the highest, eigenvalue at every `k`".
-/

open Qgeo.BernsteinMatrix Qgeo.BernsteinFirst Qgeo.GradientFull Qgeo.GradientTrig Qgeo.PaperForm
  Qgeo.GradientClosed
open Module.End Filter Topology Real

namespace Qgeo.CorollariesClosed

noncomputable section

variable {N d : ℕ}

/-- An **isolated simple band of a range `d` model** with a pointwise `tr g` (main.tex lines 100 to
115): exactly the hypotheses of `GradientClosed.lem_gradient_sup` and an `IsTrG` function. -/
structure Band (N d : ℕ) where
  /-- The model (lines 100, 106). -/
  M : RangeDHam N d
  /-- A direct gap (line 104). -/
  D : ℝ
  hD : 0 < D
  /-- The band energy at each `k`. -/
  E₀ : ℝ × ℝ → ℝ
  /-- A unit eigenvector at each `k` (no continuity assumed). -/
  ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)
  hψ₀ : ∀ k, ‖ψ₀ k‖ = 1
  /-- `E₀ k` simple, every other eigenvalue at distance `≥ D` (lines 103 to 105). -/
  hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D
  /-- A pointwise `tr g` of the band (lines 113 to 115). -/
  TG : ℝ × ℝ → ℝ
  hTG : IsTrG M E₀ TG

namespace Band

/-- `r = D/W` (line 108). -/
def r (b : Band N d) : ℝ := b.D / b.M.W

/-- `Λ² = sup_k tr g` (line 121). -/
def Lsq (b : Band N d) : ℝ := ⨆ k, b.TG k

theorem TG_nonneg (b : Band N d) (k : ℝ × ℝ) : 0 ≤ b.TG k := by
  obtain ⟨E, ψ, -, -, -, -, -, h⟩ := b.hTG k
  rw [h]
  unfold Qgeo.BernsteinMatrix.trg
  positivity

theorem bdd (b : Band N d) : BddAbove (Set.range b.TG) :=
  ((lem_gradient_sup b.M b.D b.hD b.E₀ b.ψ₀ b.hψ₀ b.hiso).2 b.TG b.hTG).1

theorem Lsq_nonneg (b : Band N d) : 0 ≤ b.Lsq :=
  (b.TG_nonneg 0).trans (le_ciSup b.bdd 0)

/-- `Λ² ≤ d²/(2r²)`: `lem:gradient` (line 693), from `GradientClosed.lem_gradient_sup_ratio`. -/
theorem gradient (b : Band N d) (hN : 2 ≤ N) : b.Lsq ≤ (d : ℝ) ^ 2 / (2 * b.r ^ 2) :=
  ((lem_gradient_sup_ratio b.M hN b.D b.hD b.E₀ b.ψ₀ b.hψ₀ b.hiso).2 b.TG b.hTG).2

/-- `r > 0` (line 108), from `GradientClosed.r_mem`. -/
theorem r_pos (b : Band N d) (hN : 2 ≤ N) : 0 < b.r :=
  (r_mem b.M hN 0 (b.E₀ 0) (b.ψ₀ 0) b.D b.hD (b.hψ₀ 0) (b.hiso 0)).1

/-- `Λ² > 0` forces `d ≥ 1` (for `d = 0` the gradient bound gives `Λ² ≤ 0`). -/
theorem d_pos (b : Band N d) (hN : 2 ≤ N) (h : 0 < b.Lsq) : 0 < (d : ℝ) := by
  have hg := b.gradient hN
  by_contra hd
  have hd0 : (d : ℝ) = 0 := le_antisymm (not_lt.mp hd) (Nat.cast_nonneg d)
  rw [hd0] at hg
  have : (0 : ℝ) ^ 2 / (2 * b.r ^ 2) = 0 := by ring
  linarith

theorem Lsq_pos_of {b : Band N d} {T c : ℝ} (hc : 0 < c) (h : c ≤ T * b.Lsq) : 0 < b.Lsq := by
  rcases b.Lsq_nonneg.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, mul_zero] at h
    linarith

/-- `1 ≤ λ·Λ` (`lem:lambdapi`, `Λ = √Λ²`) gives `Λ > 0`, `λ > 0`, `λ²Λ² ≥ 1`. -/
theorem sqrt_facts (b : Band N d) {lam : ℝ} (hlam : 1 ≤ lam * Real.sqrt b.Lsq) :
    0 < Real.sqrt b.Lsq ∧ 0 < lam ∧ 1 ≤ lam ^ 2 * b.Lsq := by
  have hs0 := Real.sqrt_nonneg b.Lsq
  have hs : 0 < Real.sqrt b.Lsq := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hlam
      linarith
  have hl : 0 < lam := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hsq : Real.sqrt b.Lsq ^ 2 = b.Lsq := Real.sq_sqrt b.Lsq_nonneg
  refine ⟨hs, hl, ?_⟩
  have h1 : 1 ≤ (lam * Real.sqrt b.Lsq) ^ 2 := by nlinarith
  rw [mul_pow, hsq] at h1
  exact h1

end Band

open Band

/-! ## 1. `cor:R2`, second statement (main.tex 280 to 283) -/

/-- **`cor:R2`, range `d` half** (main.tex 280 to 283): `T ≥ (2c_N/d²) r²`.
The one parent still assumed: the first statement of `cor:R2` (main.tex 280, `T ≥ c_N/Λ²`, itself
`thm:R` line 275 with `lem:lambdapi` line 700), written `c_N ≤ T·Λ²` for this band's `Λ² = ⨆ tr g`.
Other hypotheses: `N ≥ 2` (line 273, `thm:R` is for `N ≥ 2`), `c_N > 0` (line 273); the band
(`Band`, lines 100 to 115). `lem:gradient` and `r > 0` are proved (`GradientClosed`); `d ≥ 1`
follows. -/
theorem corR2_range (b : Band N d) (hN : 2 ≤ N) {T c : ℝ} (hc : 0 < c)
    (hR : c ≤ T * b.Lsq) : 2 * c / (d : ℝ) ^ 2 * b.r ^ 2 ≤ T := by
  have hL := Lsq_pos_of hc hR
  have h1 : c / b.Lsq ≤ T := (div_le_iff₀ hL).2 hR
  exact Qgeo.Corollaries.corR2_second hc (b.r_pos hN) (b.d_pos hN hL) hL h1 (b.gradient hN)

/-- **`cor:R2` from `thm:R`** (main.tex 275, 280 to 283, proof line 706). Parents still assumed:
Theorem `thm:R`, `T ≥ c_N λ_π²` (line 275), and Lemma `lem:lambdapi`, `λ_π ≥ 1/Λ` (line 700),
written `1 ≤ λ_π·√Λ²`; `λ_π` is not defined in Lean, so it is a real number `lam` carrying exactly
these two properties. `c_N > 0`, `N ≥ 2` (line 273). -/
theorem corR2_range_of_thmR (b : Band N d) (hN : 2 ≤ N) {T c lam : ℝ} (hc : 0 < c)
    (hR : c * lam ^ 2 ≤ T) (hlam : 1 ≤ lam * Real.sqrt b.Lsq) :
    2 * c / (d : ℝ) ^ 2 * b.r ^ 2 ≤ T := by
  obtain ⟨-, -, h1⟩ := b.sqrt_facts hlam
  refine corR2_range b hN hc ?_
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * (lam ^ 2 * b.Lsq) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = (c * lam ^ 2) * b.Lsq := by ring
    _ ≤ T * b.Lsq := mul_le_mul_of_nonneg_right hR b.Lsq_nonneg

/-! ## 2. `prop:logbound`, second display (main.tex 290 to 292) -/

/-- **`prop:logbound`, range `d` half** (main.tex 290 to 292):
`T ≥ 2c₀r²/(d² log(πed²/r²))`. Parents still assumed: the first display of `prop:logbound`,
`T ≥ c₀/(Λ² log(2πeΛ²))` (line 289), as printed, for this band's `Λ² = ⨆ tr g`; and
`lem:lambdapi` (line 700), `λ_π ≥ 1/Λ` (as `1 ≤ λ_π√Λ²`) and `λ_π < π`, which supplies the range
condition `2πeΛ² > 1` that line 289 leaves implicit (`Corollaries.logbound_needs_range`).
`c₀ > 0` (line 289), `N ≥ 2`. `lem:gradient` and `r > 0` are proved. -/
theorem logbound_range (b : Band N d) (hN : 2 ≤ N) {T c0 lam : ℝ} (hc0 : 0 < c0)
    (hP : c0 / (b.Lsq * Real.log (2 * π * Real.exp 1 * b.Lsq)) ≤ T)
    (hlam : 1 ≤ lam * Real.sqrt b.Lsq) (hlampi : lam < π) :
    2 * c0 * b.r ^ 2 / ((d : ℝ) ^ 2 * Real.log (π * Real.exp 1 * (d : ℝ) ^ 2 / b.r ^ 2)) ≤ T := by
  obtain ⟨hs, -, -⟩ := b.sqrt_facts hlam
  have hsq : Real.sqrt b.Lsq ^ 2 = b.Lsq := Real.sq_sqrt b.Lsq_nonneg
  have hL : 0 < b.Lsq := by rw [← hsq]; positivity
  have hlam' : 1 / Real.sqrt b.Lsq ≤ lam := by
    rw [div_le_iff₀ hs]
    exact hlam
  refine Qgeo.Corollaries.logbound_hence_of_lambdapi hc0 (b.r_pos hN) (b.d_pos hN hL) hs hlam'
    hlampi ?_ ?_
  · rw [hsq]
    exact hP
  · rw [hsq]
    exact b.gradient hN

/-! ## 2b. Unbundled forms, parents as printed -/

/-- **`cor:R2`, range `d` half, unbundled, parent as printed** (main.tex 280 to 283): for
`M : RangeDHam N d` and the hypotheses of `GradientClosed.lem_gradient_sup` (lines 100 to 106),
a pointwise `tr g` function `TG` (lines 113 to 115), `Λ² = ⨆ TG` (line 121), `r = D/W`
(line 108): `T ≥ c_N/Λ²` (line 280, the one parent) gives `T ≥ (2c_N/d²) r²`. The printed division
needs `Λ² > 0` as a separate hypothesis (Lean has `c/0 = 0`; on paper it follows from `|C| = 1`,
lines 115 to 121); `corR2_range` is the cleared form without it. -/
theorem corR2_range_unbundled (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (E₀ : ℝ × ℝ → ℝ) (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (TG : ℝ × ℝ → ℝ)
    (hTG : IsTrG M E₀ TG) {T c : ℝ} (hc : 0 < c) (hΛ : 0 < ⨆ k, TG k)
    (hR : c / (⨆ k, TG k) ≤ T) :
    2 * c / (d : ℝ) ^ 2 * (D / M.W) ^ 2 ≤ T :=
  corR2_range ⟨M, D, hD, E₀, ψ₀, hψ₀, hiso, TG, hTG⟩ hN hc ((div_le_iff₀ hΛ).1 hR)

/-- **`prop:logbound`, range `d` half, unbundled** (main.tex 290 to 292). Hypotheses as in
`corR2_range_unbundled` for the band; parents: line 289 as printed, and `lem:lambdapi` (line 700)
with `λ_π` an arbitrary real `lam`, `1 ≤ lam·Λ`, `lam < π`, `Λ = √(⨆ TG)`. -/
theorem logbound_range_unbundled (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (E₀ : ℝ × ℝ → ℝ) (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (TG : ℝ × ℝ → ℝ)
    (hTG : IsTrG M E₀ TG) {T c0 lam : ℝ} (hc0 : 0 < c0)
    (hP : c0 / ((⨆ k, TG k) * Real.log (2 * π * Real.exp 1 * (⨆ k, TG k))) ≤ T)
    (hlam : 1 ≤ lam * Real.sqrt (⨆ k, TG k)) (hlampi : lam < π) :
    2 * c0 * (D / M.W) ^ 2 /
      ((d : ℝ) ^ 2 * Real.log (π * Real.exp 1 * (d : ℝ) ^ 2 / (D / M.W) ^ 2)) ≤ T :=
  logbound_range ⟨M, D, hD, E₀, ψ₀, hψ₀, hiso, TG, hTG⟩ hN hc0 hP hlam hlampi

/-! ## 3. `cor:S1` (main.tex 309 to 311) -/

/-- **`cor:S1`** (main.tex 309 to 311): for every `ε > 0` there is `r_ε > 0` such that every band
of the class with `r ≤ r_ε` has `T ≥ (2/(πd²) − ε) r²`. Parent still assumed: Theorem `thm:S`,
second display (line 305), `liminf T_jΛ_j² ≥ 1/π` along sequences of the class with `T_j → 0`,
in the form "for every `δ > 0` eventually `T_jΛ_j² ≥ 1/π − δ`". Also assumed: `T ≥ 0` on the class
(line 121, a property of the definition of `T`, which is not formalised). The class `cls` stands
for `|C| = 1` (not formalised); `N ≥ 2`, `d ≥ 1` (line 310 "Fix `N ≥ 2`, `d ≥ 1`").
`lem:gradient` and `r > 0` are proved. -/
theorem corS1_range (hN : 2 ≤ N) (hd : 1 ≤ d) (cls : Band N d → Prop) (T : Band N d → ℝ)
    (hT : ∀ b, cls b → 0 ≤ T b)
    (hS : ∀ s : ℕ → Band N d, (∀ j, cls (s j)) → Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ T (s j) * (s j).Lsq) :
    ∀ ε > 0, ∃ rε > 0, ∀ b, cls b → b.r ≤ rε → (2 / (π * (d : ℝ) ^ 2) - ε) * b.r ^ 2 ≤ T b := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  intro ε hε
  obtain ⟨rε, hrε, h⟩ := Qgeo.Corollaries.corS1 (B := {b : Band N d // cls b})
    (fun b => T b.1) (fun b => b.1.r) (fun b => b.1.Lsq) hd' (fun b => hT b.1 b.2)
    (fun b => b.1.r_pos hN) (fun s hs => hS (fun j => (s j).1) (fun j => (s j).2) hs)
    (fun b => b.1.gradient hN) ε hε
  exact ⟨rε, hrε, fun b hb hr => h ⟨b, hb⟩ hr⟩

/-- **`cor:S1`, "In particular"** (main.tex 310): along every sequence of bands of the class with
`r_j → 0`, for every `ε > 0` eventually `T_j/r_j² ≥ 2/(πd²) − ε`. Hypotheses as in
`corS1_range`. -/
theorem corS1_range_liminf (hN : 2 ≤ N) (hd : 1 ≤ d) (cls : Band N d → Prop)
    (T : Band N d → ℝ) (hT : ∀ b, cls b → 0 ≤ T b)
    (hS : ∀ s : ℕ → Band N d, (∀ j, cls (s j)) → Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ T (s j) * (s j).Lsq)
    (s : ℕ → Band N d) (hs : ∀ j, cls (s j)) (hr : Tendsto (fun j => (s j).r) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ j in atTop, 2 / (π * (d : ℝ) ^ 2) - ε ≤ T (s j) / (s j).r ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact Qgeo.Corollaries.corS1_liminf (B := {b : Band N d // cls b})
    (fun b => T b.1) (fun b => b.1.r) (fun b => b.1.Lsq) hd' (fun b => hT b.1 b.2)
    (fun b => b.1.r_pos hN) (fun s hs => hS (fun j => (s j).1) (fun j => (s j).2) hs)
    (fun b => b.1.gradient hN) (fun j => ⟨s j, hs j⟩) hr

/-! ## 4. `cor:R3` (main.tex 315 to 317) -/

/-- The band is **extremal** (line 110, `n = 1` or `n = N`): `E₀ k` is the lowest eigenvalue at
every `k`, or the highest at every `k`. -/
def IsExtremal (b : Band N d) : Prop :=
  (∀ k (μ : ℝ), HasEigenvalue (Hop d b.M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin N)) (μ : ℂ) → b.E₀ k ≤ μ) ∨
  (∀ k (μ : ℝ), HasEigenvalue (Hop d b.M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin N)) (μ : ℂ) → μ ≤ b.E₀ k)

/-- **`cor:R3`** (main.tex 315 to 317): for every `K` there is `r_K > 0` such that every extremal
band of the class with `r ≤ r_K` has `T ≥ K r²`. This corollary does not use `lem:gradient`; the
range `d` input discharged here is only `r > 0`. Parents still assumed (two, as in the paper's
proof at line 706): the first statement of `cor:R2`, `T ≥ c_N/Λ²` (line 280, cleared as
`c_N ≤ TΛ²`), on the class; and Theorem `thm:D` (lines 321 to 323), for every `ε > 0` a `δ > 0`
with `T ≤ δ → rΛ ≤ ε` for extremal bands of the class (`Λ = √Λ²`). Also `c_N > 0`, `N ≥ 2`
(line 273). `T ≥ 0` is not assumed: it follows from `c_N ≤ TΛ²`. `cls` stands for `|C| = 1`. -/
theorem corR3_range (hN : 2 ≤ N) (cls : Band N d → Prop) (T : Band N d → ℝ) {c : ℝ}
    (hc : 0 < c) (hR2 : ∀ b, cls b → c ≤ T b * b.Lsq)
    (hD : ∀ ε > 0, ∃ δ > 0, ∀ b, cls b → IsExtremal b → T b ≤ δ →
      b.r * Real.sqrt b.Lsq ≤ ε) :
    ∀ K : ℝ, ∃ rK > 0, ∀ b, cls b → IsExtremal b → b.r ≤ rK → K * b.r ^ 2 ≤ T b := by
  intro K
  have hT : ∀ b, cls b → 0 ≤ T b := by
    intro b hb
    have hL := Lsq_pos_of hc (hR2 b hb)
    have h := hR2 b hb
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith
  have hR2' : ∀ b : {b : Band N d // cls b ∧ IsExtremal b},
      c / Real.sqrt b.1.Lsq ^ 2 ≤ T b.1 := by
    intro b
    have hL := Lsq_pos_of hc (hR2 b.1 b.2.1)
    rw [Real.sq_sqrt hL.le, div_le_iff₀ hL]
    exact hR2 b.1 b.2.1
  have hD' : ∀ ε > 0, ∃ δ > 0, ∀ b : {b : Band N d // cls b ∧ IsExtremal b},
      T b.1 ≤ δ → b.1.r * Real.sqrt b.1.Lsq ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hD ε hε
    exact ⟨δ, hδ, fun b hb => h b.1 b.2.1 b.2.2 hb⟩
  obtain ⟨rK, hrK, h⟩ := Qgeo.Corollaries.corR3 (B := {b : Band N d // cls b ∧ IsExtremal b})
    (fun b => T b.1) (fun b => b.1.r) (fun b => Real.sqrt b.1.Lsq) hc (fun b => hT b.1 b.2.1)
    (fun b => b.1.r_pos hN) (fun b => Real.sqrt_pos.2 (Lsq_pos_of hc (hR2 b.1 b.2.1)))
    hR2' hD' K
  exact ⟨rK, hrK, fun b hb he hr => h ⟨b, hb, he⟩ hr⟩

/-! ## 5. Instances -/

/-- Every real eigenvalue of `H(k)` lies in `[a, a + W]` (line 106). -/
theorem eig_mem_width (M : RangeDHam N d) (k : ℝ × ℝ) (μ : ℝ)
    (h : HasEigenvalue (Hop d M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin N)) (μ : ℂ)) : M.a ≤ μ ∧ μ ≤ M.a + M.W := by
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hv
  change Hop d M.C k v = (μ : ℂ) • v at hv
  have hu := norm_smul_inv_norm (𝕜 := ℂ) hv0
  refine eig_in_width M k μ _ hu ?_
  rw [map_smul, hv, smul_comm]

/-- The rotating model `Mrot` (`H = cos kₓ σ_z + sin kₓ σ_x`, `d = 1`, `W = 2`) with its upper
band `E₀ = 1`, `ψ₀ = ψrot`, `D = 2` and `tr g` of `ψrot` (`GradientClosed.sup_hyps`). It has
`C = 0` (it depends on `kₓ` only), so it is not a band of the paper's class: it shows the Lean
hypotheses are consistent, not that the paper's class is inhabited. -/
def rotBand : Band 2 1 where
  M := Mrot
  D := 2
  hD := two_pos
  E₀ := Erot
  ψ₀ := ψrot
  hψ₀ := GaugeFree.ψrot_norm
  hiso := Mrot_isolated
  TG := fun k => trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1))
  hTG := sup_hyps.2.2.2.2.2

/-- `1/4 ≤ Λ² ≤ 1/2` for `rotBand` (`tr g(0) = 1/4`, `GaugeFree.rot_trgP`; upper bound from
`GradientClosed.sup_applied`). -/
theorem rotBand_Lsq : (1 / 4 : ℝ) ≤ rotBand.Lsq ∧ rotBand.Lsq ≤ 1 / 2 := by
  constructor
  · have h := le_ciSup rotBand.bdd 0
    have hv : rotBand.TG 0 = 1 / 4 := GaugeFree.rot_trgP.2
    rw [hv] at h
    exact h
  · have h := sup_applied.1
    have e : ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) = 1 / 2 := by
      show ((1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (2 * 2 ^ 2) = 1 / 2
      norm_num
    rw [e] at h
    exact h

theorem rotBand_r : rotBand.r = 1 := by
  show (2 : ℝ) / 2 = 1
  norm_num

theorem rotBand_sqrt : 1 ≤ (2 : ℝ) * Real.sqrt rotBand.Lsq := by
  have h := rotBand_Lsq.1
  have h0 : 0 ≤ rotBand.Lsq := rotBand.Lsq_nonneg
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg rotBand.Lsq]

/-- **Non-vacuity of `corR2_range`, `corR2_range_of_thmR`, `logbound_range`**: for `rotBand`,
`N = 2`, `c = c₀ = 1`, `T = 4`, `λ = 2`, every hypothesis holds together. -/
theorem corR2_logbound_nonvacuous :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 4 * rotBand.Lsq ∧ (1 : ℝ) * 2 ^ 2 ≤ 4 ∧
      1 ≤ (2 : ℝ) * Real.sqrt rotBand.Lsq ∧ (2 : ℝ) < π ∧
      1 / (rotBand.Lsq * Real.log (2 * π * Real.exp 1 * rotBand.Lsq)) ≤ 4 := by
  obtain ⟨h1, -⟩ := rotBand_Lsq
  have hpi := Real.pi_gt_three
  have he := Real.exp_pos 1
  refine ⟨le_rfl, one_pos, by linarith, by norm_num, rotBand_sqrt, by linarith, ?_⟩
  have h2 : 1 ≤ 2 * π * rotBand.Lsq := by nlinarith
  have harg : Real.exp 1 ≤ 2 * π * Real.exp 1 * rotBand.Lsq := by
    calc Real.exp 1 = 1 * Real.exp 1 := (one_mul _).symm
      _ ≤ (2 * π * rotBand.Lsq) * Real.exp 1 := mul_le_mul_of_nonneg_right h2 he.le
      _ = 2 * π * Real.exp 1 * rotBand.Lsq := by ring
  have hlog : 1 ≤ Real.log (2 * π * Real.exp 1 * rotBand.Lsq) := by
    have := Real.log_le_log he harg
    rwa [Real.log_exp] at this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The three theorems applied to `rotBand` (here `r = 1`). -/
theorem corR2_logbound_applied :
    2 * 1 / ((1 : ℕ) : ℝ) ^ 2 * rotBand.r ^ 2 ≤ 4 ∧
    2 * 1 * rotBand.r ^ 2 /
      (((1 : ℕ) : ℝ) ^ 2 * Real.log (π * Real.exp 1 * ((1 : ℕ) : ℝ) ^ 2 / rotBand.r ^ 2)) ≤ 4 := by
  obtain ⟨hN, hc, h1, h2, h3, h4, h5⟩ := corR2_logbound_nonvacuous
  have a := corR2_range rotBand hN hc (by linarith : (1 : ℝ) ≤ 4 * rotBand.Lsq)
  have _b := corR2_range_of_thmR rotBand hN hc h2 h3
  exact ⟨a, logbound_range rotBand hN hc h5 h3 h4⟩

/-- `T` for the `cor:S1` instance: `1/(πΛ²)` if `Λ² > 0`, else `1`. Then `TΛ² = 1/π` whenever
`T < 1`, the constant of `thm:S` with equality. -/
def TS (b : Band N d) : ℝ := if 0 < b.Lsq then 1 / (π * b.Lsq) else 1

/-- **Non-vacuity of `corS1_range` and `corS1_range_liminf`**: `N = 2`, `d = 1`, the class of all
bands (`cls = True`), `T = TS`. `T ≥ 0`, and `thm:S` holds in the form used: along every sequence
with `T_j → 0`, eventually `T_jΛ_j² = 1/π` exactly. The sequence hypotheses of the liminf form are
instantiated in `corS1_liminf_applied`. That a sequence of the class with `T_j → 0` exists is not
shown (it would need `Λ → ∞`). -/
theorem corS1_nonvacuous :
    (2 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 1 ∧ (∀ b : Band 2 1, True → 0 ≤ TS b) ∧
      (∀ s : ℕ → Band 2 1, (∀ _j : ℕ, True) → Tendsto (fun j => TS (s j)) atTop (𝓝 0) →
        ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ TS (s j) * (s j).Lsq) := by
  refine ⟨le_rfl, le_rfl, fun b _ => ?_, fun s _ hs δ hδ => ?_⟩
  · unfold TS
    split_ifs with h
    · have := Real.pi_pos
      positivity
    · exact zero_le_one
  · filter_upwards [hs.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
    unfold TS at hj ⊢
    split_ifs at hj ⊢ with h
    · have hpi := Real.pi_pos.ne'
      have hL := h.ne'
      have e : 1 / (π * (s j).Lsq) * (s j).Lsq = 1 / π := by field_simp
      rw [e]
      linarith
    · linarith

/-- `T` for the `cor:R3` instance: `1/Λ² + rΛ` if `Λ² > 0`, else `1`. -/
def TR (b : Band N d) : ℝ :=
  if 0 < b.Lsq then 1 / b.Lsq + b.r * Real.sqrt b.Lsq else 1

/-- **Non-vacuity of `corR3_range`**: `N = 2`, `d = 1`, `c = 1`, the class `Λ² > 0` (on paper
implied by `|C| = 1`), `T = TR`. All hypotheses hold together (`thm:D` with `δ = ε`, not by
vacuity of `T ≤ δ`), and `rotBand` is in the class and extremal (`E₀ = 1` is the top of the
spectrum `[−1, 1]`). -/
theorem corR3_nonvacuous :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 1 ∧
      (∀ b : Band 2 1, 0 < b.Lsq → 1 ≤ TR b * b.Lsq) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ b : Band 2 1, 0 < b.Lsq → IsExtremal b → TR b ≤ δ →
        b.r * Real.sqrt b.Lsq ≤ ε) ∧
      (0 < rotBand.Lsq ∧ IsExtremal rotBand) := by
  refine ⟨le_rfl, one_pos, fun b hb => ?_, fun ε hε => ⟨ε, hε, fun b hb _ hT => ?_⟩,
    ⟨by linarith [rotBand_Lsq.1], Or.inr fun k μ h => ?_⟩⟩
  · have hr := b.r_pos le_rfl
    unfold TR
    simp only [hb, ↓reduceIte]
    rw [add_mul, one_div_mul_cancel hb.ne']
    have := mul_nonneg (mul_nonneg hr.le (Real.sqrt_nonneg b.Lsq)) hb.le
    linarith
  · unfold TR at hT
    simp only [hb, ↓reduceIte] at hT
    have : 0 < 1 / b.Lsq := by positivity
    linarith
  · have h2 : μ ≤ Mrot.a + Mrot.W := (eig_mem_width Mrot k μ h).2
    have e : Mrot.a + Mrot.W = 1 := by
      show (-1 : ℝ) + 2 = 1
      norm_num
    show μ ≤ 1
    linarith

/-- `corR3_range` applied to the instance; and `corS1_range` applied to its instance. -/
theorem corS1_R3_applied :
    (∀ ε > 0, ∃ rε > 0, ∀ b : Band 2 1, True → b.r ≤ rε →
      (2 / (π * ((1 : ℕ) : ℝ) ^ 2) - ε) * b.r ^ 2 ≤ TS b) ∧
    (∀ K : ℝ, ∃ rK > 0, ∀ b : Band 2 1, 0 < b.Lsq → IsExtremal b → b.r ≤ rK →
      K * b.r ^ 2 ≤ TR b) := by
  obtain ⟨hN, hd, hT, hS⟩ := corS1_nonvacuous
  obtain ⟨-, hc, hR2, hD, -⟩ := corR3_nonvacuous
  exact ⟨corS1_range hN hd (fun _ => True) TS hT hS,
    corR3_range hN (fun b => 0 < b.Lsq) TR hc hR2 hD⟩

/-- `Mrot` with the width interval enlarged to `[−1, 1 + j]` (`W = 2 + j`): still a valid
`RangeDHam` in Lean, since `width` only asks that the spectrum lie in `[a, a + W]`. -/
def Mstretch (j : ℕ) : RangeDHam 2 1 where
  C := Mrot.C
  hop := Mrot.hop
  a := Mrot.a
  W := 2 + j
  width x y i := by
    have h := Mrot.width x y i
    have hW : Mrot.W = 2 := rfl
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨h.1, by linarith [h.2]⟩

/-- `rotBand` with `W = 2 + j`: the same Hamiltonian and band, `r = 2/(2 + j)`. -/
def stretchBand (j : ℕ) : Band 2 1 where
  M := Mstretch j
  D := 2
  hD := two_pos
  E₀ := Erot
  ψ₀ := ψrot
  hψ₀ := GaugeFree.ψrot_norm
  hiso := Mrot_isolated
  TG := fun k => trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1))
  hTG := sup_hyps.2.2.2.2.2

theorem stretchBand_r_tendsto : Tendsto (fun j => (stretchBand j).r) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) + j) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 tendsto_natCast_atTop_atTop
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h
  exact h2

/-- **Non-vacuity of `corS1_range_liminf`, including its sequence hypotheses**: `N = 2`, `d = 1`,
`cls = True`, `T = TS`, the sequence `stretchBand j` (all in the class, `r_j = 2/(2+j) → 0`), and
the theorem applied to it. The sequence is one fixed Hamiltonian with a growing width interval: it
exhibits the slack of `M.W` over the paper's `W` (see the module docstring), not a family of
models with small gap. -/
theorem corS1_liminf_applied :
    (∀ _j : ℕ, True) ∧ Tendsto (fun j => (stretchBand j).r) atTop (𝓝 0) ∧
    ∀ ε > 0, ∀ᶠ j in atTop,
      2 / (π * ((1 : ℕ) : ℝ) ^ 2) - ε ≤ TS (stretchBand j) / (stretchBand j).r ^ 2 := by
  obtain ⟨hN, hd, hT, hS⟩ := corS1_nonvacuous
  exact ⟨fun _ => trivial, stretchBand_r_tendsto,
    corS1_range_liminf hN hd (fun _ => True) TS hT hS stretchBand (fun _ => trivial)
      stretchBand_r_tendsto⟩

end

end Qgeo.CorollariesClosed

#print axioms Qgeo.CorollariesClosed.corR2_range
#print axioms Qgeo.CorollariesClosed.corR2_range_of_thmR
#print axioms Qgeo.CorollariesClosed.logbound_range
#print axioms Qgeo.CorollariesClosed.corS1_range
#print axioms Qgeo.CorollariesClosed.corS1_range_liminf
#print axioms Qgeo.CorollariesClosed.corR3_range
#print axioms Qgeo.CorollariesClosed.corR2_logbound_nonvacuous
#print axioms Qgeo.CorollariesClosed.corR2_logbound_applied
#print axioms Qgeo.CorollariesClosed.corS1_nonvacuous
#print axioms Qgeo.CorollariesClosed.corR3_nonvacuous
#print axioms Qgeo.CorollariesClosed.corS1_R3_applied
#print axioms Qgeo.CorollariesClosed.corS1_liminf_applied
#print axioms Qgeo.CorollariesClosed.corR2_range_unbundled
#print axioms Qgeo.CorollariesClosed.logbound_range_unbundled
