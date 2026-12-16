import Qgeo.LemmaGFull
import Qgeo.BernsteinMatrix

/-!
# Lemma `lem:G` for a trigonometric Bloch Hamiltonian, no analytic hypothesis left

Paper: `qgeo/paper/main.tex`, Lemma `lem:G` (lines 801 to 806), its proof (Step 1, line 815, which
uses Lemma `lem:bernsteinmatrix`, lines 685 to 690).

`LemmaGFull.lemG_full` proves `lem:G` for a `C²` family `H : ℂ → Mat (n+2)` under the hypothesis
`|⟨u, ΔH(k) u⟩| ≤ d²W |u|²` on the open disc. `BernsteinMatrix.gform_laplacian_abs_le` proves that
hypothesis, on all of `ℂ`, for `H(k) = boxE d C (Re k) (Im k)` (range `d` box trigonometric polynomial
with complex matrix coefficients) whose numerical range lies in one interval `[a, a + W]` for every
`k`, and `BernsteinMatrix.contDiff_boxC` gives `C²`. This file joins them.

The join is definitional: the two files define the quadratic form `Re ⟨u, A u⟩` with the same text
under two names (`LemmaG.gform`, `BernsteinMatrix.gform`), and `LemmaGFull.lapMat H k` is
`Matrix.of (Δ (fun k i j => H k i j) k)`, which is the shape of `gform_laplacian_abs_le`
(`lap_bound`). No index shift and no change of set: the bound holds for every `k`, the lemma needs it
on the open disc.

## Results
* `lemG_trig`: the conclusion of `lem:G` (line 804, with the line 806 replacement of `D`) for
  `H = boxE d C`, any sorted eigen data `S`; hypotheses: the width condition, `e` a unit vector,
  `1 ≤ m` (paper `m ≥ 2`, Lean indices start at `0`), `θ ∈ (0, (m−1)/m]` (Lean: `(0, m/(m+1)]`),
  `c` in the open disc, `t(c) ≤ 1 − θ ≤ inf_∂ t`.
* `lemG_m2_trig`: the `m = 2` corollary of line 806.
* Non-vacuity (`instance_hyps`, `lemG_trig_instance`, `lemG_m2_trig_instance`): the two band
  Qi–Wu–Zhang type family `H(k) = sin x σ_x + sin y σ_y + (cos x + cos y − 3/2) σ_z`, written as
  `boxE 1 Cq` (`boxE_Cq`), Hermitian, numerical range in `[−6, 6]` (`a = −6`, `W = 12`), not
  constant, with `e = e₁`, `c₀ = c = 0`, `ρ = 3`, `m = 2`, `θ = 1/2`: band inversion,
  `t(0) < 1/2 < t` on the circle `|k| = 3`. Every hypothesis of both theorems holds together.

## Stays on paper
* That the paper's `W` (total width, `‖H(k) − E_c‖ ≤ W/2`) is the width used here: here it is the
  hypothesis `hW` on the numerical range, which for Hermitian `H(k)` is the same statement.
* `H` is `2π`-periodic; the disc is any disc in `ℂ ≅ ℝ²` (the paper's "`H` regarded as periodic").
* That `D` (isolated band) is positive: the conclusion is stated with the smallest `E₂ − E₁` on
  `{c} ∪ ∂D`, as in line 806; positivity is not needed for the inequality.
-/

namespace Qgeo.LemmaGTrig

open Matrix Finset Metric
open scoped Laplacian
open Qgeo.LemmaG (SortedEigen)

noncomputable section

/-! ## 1. The join -/

section Join

variable {n : ℕ}

/-- `H(k) = boxE d C (Re k) (Im k)` as a matrix family on `ℂ`. -/
def Htrig (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (k : ℂ) : LemmaG.Mat (n + 2) :=
  Matrix.of (BernsteinMatrix.boxE d C k.re k.im)

theorem contDiff_Htrig (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) :
    ContDiff ℝ 2 (LemmaGFull.Hf (Htrig d C)) :=
  BernsteinMatrix.contDiff_boxC d C

/-- The hypothesis `hΔ` of `lemG_full`, for every `k`, from the width condition. The two
quadratic forms are the same definition text, so the statement of `gform_laplacian_abs_le` is the
hypothesis up to unfolding. -/
theorem lap_bound (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin (n + 2) → ℂ,
      a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u
        ≤ (a + W) * BernsteinMatrix.nsq u)
    (k : ℂ) (u : Fin (n + 2) → ℂ) :
    |LemmaG.gform (LemmaGFull.lapMat (Htrig d C) k) u| ≤ (d : ℝ) ^ 2 * W * (star u ⬝ᵥ u).re := by
  have h := BernsteinMatrix.gform_laplacian_abs_le d C a W hW k u
  exact h

/-- **Lemma `lem:G` (main.tex lines 801 to 806) for a range `d` trigonometric `H`.** Hypotheses:
the width condition (numerical range of every `H(k)` in one interval `[a, a + W]`), `e` a unit
vector, `θ` in range, `c` in the open disc, `t(c) ≤ 1 − θ ≤ inf_∂ t`. -/
theorem lemG_trig (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin (n + 2) → ℂ,
      a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u
        ≤ (a + W) * BernsteinMatrix.nsq u)
    (S : ∀ k, SortedEigen (Htrig d C k))
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + (d : ℝ) ^ 2 * W * ρ ^ 2 / 2 :=
  LemmaGFull.lemG_full (Htrig d C) S (contDiff_Htrig d C) e he m hm θ hθ c₀ c ρ hc d W
    (fun k _ u => lap_bound d C a W hW k u) hθ₁ hθ₂

/-- **The `m = 2` corollary** (main.tex line 806) for a range `d` trigonometric `H`. -/
theorem lemG_m2_trig (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin (n + 2) → ℂ,
      a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u
        ≤ (a + W) * BernsteinMatrix.nsq u)
    (S : ∀ k, SortedEigen (Htrig d C k))
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hhalf : 1 / 2 ≤ ⨅ k : sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : sphere c₀ ρ, (S k).am 1 e) + (d : ℝ) ^ 2 * W * ρ ^ 2 / 2 :=
  LemmaGFull.lemG_m2_full (Htrig d C) S (contDiff_Htrig d C) e he c₀ c ρ hc d W
    (fun k _ u => lap_bound d C a W hW k u) hhalf hlt

end Join

/-! ## 2. Non-vacuity: a two band trigonometric family with band inversion -/

section Instance

open Complex in
/-- Coefficient of `σ_z`-part: `cos x + cos y − 3/2`. -/
def s00 (m n : ℤ) : ℂ :=
  if m = 1 ∧ n = 0 then 1 / 2 else if m = -1 ∧ n = 0 then 1 / 2
  else if m = 0 ∧ n = 1 then 1 / 2 else if m = 0 ∧ n = -1 then 1 / 2
  else if m = 0 ∧ n = 0 then -3 / 2 else 0

/-- Coefficients of `sin x + i sin y`. -/
def s10 (m n : ℤ) : ℂ :=
  if m = 1 ∧ n = 0 then -Complex.I / 2 else if m = -1 ∧ n = 0 then Complex.I / 2
  else if m = 0 ∧ n = 1 then 1 / 2 else if m = 0 ∧ n = -1 then -1 / 2 else 0

/-- Coefficients of `sin x − i sin y`. -/
def s01 (m n : ℤ) : ℂ :=
  if m = 1 ∧ n = 0 then -Complex.I / 2 else if m = -1 ∧ n = 0 then Complex.I / 2
  else if m = 0 ∧ n = 1 then -1 / 2 else if m = 0 ∧ n = -1 then 1 / 2 else 0

/-- The coefficient matrices. -/
def Cq : ℤ → ℤ → BernsteinMatrix.Ent 2 := fun m n i j =>
  if i = 0 ∧ j = 0 then s00 m n else if i = 1 ∧ j = 1 then -s00 m n
  else if i = 1 ∧ j = 0 then s10 m n else s01 m n

/-- `d_z = cos x + cos y − 3/2`. -/
def dzq (x y : ℝ) : ℝ := Real.cos x + Real.cos y - 3 / 2

/-- The closed form. -/
def Hq (x y : ℝ) : BernsteinMatrix.Ent 2 := fun i j =>
  if i = 0 ∧ j = 0 then ((dzq x y : ℝ) : ℂ) else if i = 1 ∧ j = 1 then -((dzq x y : ℝ) : ℂ)
  else if i = 1 ∧ j = 0 then ((Real.sin x : ℝ) : ℂ) + ((Real.sin y : ℝ) : ℂ) * Complex.I
  else ((Real.sin x : ℝ) : ℂ) - ((Real.sin y : ℝ) : ℂ) * Complex.I

theorem sum9 (x y : ℝ) (s : ℤ → ℤ → ℂ) :
    (∑ m ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * s m n)
    = ∑ m ∈ ({-1, 0, 1} : Finset ℤ), ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * s m n := by
  have hI : Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  rw [hI]

theorem boxE_Cq (x y : ℝ) : BernsteinMatrix.boxE 1 Cq x y = Hq x y := by
  funext i j
  have h : BernsteinMatrix.boxE 1 Cq x y i j
      = ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * Cq m n i j := by
    simp [BernsteinMatrix.boxE, Finset.sum_apply]
  rw [h, sum9]
  fin_cases i <;> fin_cases j <;>
    simp [Cq, Hq, s00, s01, s10, dzq, Finset.sum_insert, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.cos, Complex.sin] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

/-- The family. -/
abbrev Hqk : ℂ → LemmaG.Mat 2 := Htrig (n := 0) 1 Cq

theorem Hqk_eq (k : ℂ) : Hqk k = Matrix.of (Hq k.re k.im) := by
  show Matrix.of (BernsteinMatrix.boxE 1 Cq k.re k.im) = _
  rw [boxE_Cq]

theorem Hqk_herm (k : ℂ) : (Hqk k).IsHermitian := by
  rw [Hqk_eq]
  show (Matrix.of (Hq k.re k.im))ᴴ = Matrix.of (Hq k.re k.im)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hq, Matrix.conjTranspose_apply, Complex.ext_iff]

/-- Sorted eigen data (Mathlib's eigenvectors, sorted). -/
def Sq (k : ℂ) : SortedEigen (Hqk k) := LemmaGFull.ofHermitian (Hqk_herm k)

/-! ### Width -/

theorem gformB_sum (M : BernsteinMatrix.Mat 2) (v : Fin 2 → ℂ) :
    BernsteinMatrix.gform M v = (∑ i, ∑ j, star (v i) * M i j * v j).re := by
  unfold BernsteinMatrix.gform
  simp [dotProduct, mulVec, mul_assoc]
  ring

theorem gform_Hq (x y : ℝ) (u : Fin 2 → ℂ) :
    BernsteinMatrix.gform (Matrix.of (Hq x y)) u
      = dzq x y * (((u 0).re ^ 2 + (u 0).im ^ 2) - ((u 1).re ^ 2 + (u 1).im ^ 2))
        + 2 * Real.sin x * ((u 0).re * (u 1).re + (u 0).im * (u 1).im)
        + 2 * Real.sin y * ((u 0).re * (u 1).im - (u 0).im * (u 1).re) := by
  rw [gformB_sum]
  simp [Fin.sum_univ_two, Hq, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re]
  ring

theorem nsq_two (u : Fin 2 → ℂ) :
    BernsteinMatrix.nsq u = ((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2) := by
  unfold BernsteinMatrix.nsq
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_re]
  ring

theorem width_Hq (x y : ℝ) (u : Fin 2 → ℂ) :
    -6 * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE 1 Cq x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE 1 Cq x y)) u
        ≤ (-6 + 12) * BernsteinMatrix.nsq u := by
  rw [boxE_Cq, gform_Hq, nsq_two]
  set p := (u 0).re
  set q := (u 0).im
  set r := (u 1).re
  set s := (u 1).im
  have hz : |dzq x y| ≤ 7 / 2 := by
    unfold dzq
    have := Real.neg_one_le_cos x; have := Real.cos_le_one x
    have := Real.neg_one_le_cos y; have := Real.cos_le_one y
    rw [abs_le]; constructor <;> linarith
  have hsx : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have hsy : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
  have hP : |(p ^ 2 + q ^ 2) - (r ^ 2 + s ^ 2)| ≤ (p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r, sq_nonneg s]
  have hA : |p * r + q * s| ≤ ((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) / 2 := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (p - r), sq_nonneg (p + r), sq_nonneg (q - s), sq_nonneg (q + s)]
  have hB : |p * s - q * r| ≤ ((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) / 2 := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (p - s), sq_nonneg (p + s), sq_nonneg (q - r), sq_nonneg (q + r)]
  have hN : 0 ≤ (p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2) := by positivity
  have h1 : |dzq x y * ((p ^ 2 + q ^ 2) - (r ^ 2 + s ^ 2))|
      ≤ 7 / 2 * ((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul hz hP (abs_nonneg _) (by norm_num)
  have h2 : |Real.sin x * (p * r + q * s)| ≤ 1 * (((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) / 2) := by
    rw [abs_mul]
    exact mul_le_mul hsx hA (abs_nonneg _) (by norm_num)
  have h3 : |Real.sin y * (p * s - q * r)| ≤ 1 * (((p ^ 2 + q ^ 2) + (r ^ 2 + s ^ 2)) / 2) := by
    rw [abs_mul]
    exact mul_le_mul hsy hB (abs_nonneg _) (by norm_num)
  rw [abs_le] at h1 h2 h3
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨h3a, h3b⟩ := h3
  constructor <;> nlinarith

/-! ### Band inversion: `t(0) < 1/2 < t` on `|k| = 3` -/

/-- For sorted eigen data of a traceless `2 × 2` Hermitian `M`: `E₂ ≥ 0` and
`Re M₁₁ = E₂ (1 − 2t)` (with `e = e₁`). -/
theorem t_relation {M : LemmaG.Mat 2} (S : SortedEigen M) (htr : (M 0 0 + M 1 1).re = 0) :
    0 ≤ S.E 1 ∧ (M 0 0).re = S.E 1 * (1 - 2 * S.t LemmaGFull.eUp) := by
  have htr' := congrArg Complex.re (LemmaGFull.trace_eq_sum S)
  rw [Matrix.trace_fin_two, Fin.sum_univ_two] at htr'
  simp only [Complex.add_re, Complex.ofReal_re] at htr'
  rw [Complex.add_re] at htr
  have hg := S.gform_eq LemmaGFull.eUp
  rw [Fin.sum_univ_two] at hg
  have hge : LemmaG.gform M LemmaGFull.eUp = (M 0 0).re := by
    rw [LemmaGFull.gform_eq_sum]; simp [LemmaGFull.eUp, Fin.sum_univ_two]
  have hs := S.sum_p LemmaGFull.eUp LemmaGFull.eUp_unit
  rw [Fin.sum_univ_two] at hs
  have hmono : S.E 0 ≤ S.E 1 := S.mono (Fin.zero_le 1)
  have hE0 : S.E 0 = -S.E 1 := by linarith
  have hp1 : S.p LemmaGFull.eUp 1 = 1 - S.p LemmaGFull.eUp 0 := by linarith
  rw [hE0, hp1] at hg
  unfold SortedEigen.t
  refine ⟨by linarith, ?_⟩
  rw [← hge, hg]
  ring

theorem t_rel_q (k : ℂ) (S : SortedEigen (Hqk k)) :
    0 ≤ S.E 1 ∧ dzq k.re k.im = S.E 1 * (1 - 2 * S.t LemmaGFull.eUp) := by
  obtain ⟨h0, h1⟩ := t_relation S (by rw [Hqk_eq]; simp [Hq])
  refine ⟨h0, ?_⟩
  rw [← h1, Hqk_eq]
  simp [Hq]

theorem cos_lt_half {a : ℝ} (h1 : |a| ≤ 3) (h2 : 9 / 2 ≤ a ^ 2) : Real.cos a < 1 / 2 := by
  have hpi := Real.pi_gt_three
  rw [abs_le] at h1
  have hc := Real.cos_le_one_div_sqrt_sq_add_one (x := a) (by linarith) (by linarith)
  have hs : 2 < √(a ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have : (1 : ℝ) / √(a ^ 2 + 1) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hs
  linarith

theorem dzq_circle (k : ℂ) (hk : k ∈ sphere (0 : ℂ) 3) : dzq k.re k.im < 0 := by
  have hn : ‖k‖ = 3 := mem_sphere_zero_iff_norm.mp hk
  have hsq : k.re ^ 2 + k.im ^ 2 = 9 := by
    have := Complex.sq_norm k
    rw [hn, Complex.normSq_apply] at this
    nlinarith
  have hre : |k.re| ≤ 3 := hn ▸ Complex.abs_re_le_norm k
  have him : |k.im| ≤ 3 := hn ▸ Complex.abs_im_le_norm k
  have := Real.cos_le_one k.re
  have := Real.cos_le_one k.im
  unfold dzq
  rcases le_total (9 / 2) (k.re ^ 2) with h | h
  · have := cos_lt_half hre h; linarith
  · have := cos_lt_half him (by linarith); linarith

theorem t_center : (Sq 0).t LemmaGFull.eUp < 1 / 2 := by
  obtain ⟨h0, h1⟩ := t_rel_q 0 (Sq 0)
  have hdz : dzq (0 : ℂ).re (0 : ℂ).im = 1 / 2 := by simp [dzq]; norm_num
  rw [hdz] at h1
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hcon)]

theorem t_circle (k : ℂ) (hk : k ∈ sphere (0 : ℂ) 3) : 1 / 2 < (Sq k).t LemmaGFull.eUp := by
  obtain ⟨h0, h1⟩ := t_rel_q k (Sq k)
  have hdz := dzq_circle k hk
  rw [h1] at hdz
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hcon)]

theorem half_le_iInf : 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp := by
  have : Nonempty (sphere (0 : ℂ) 3) :=
    (NormedSpace.sphere_nonempty.mpr (by norm_num)).to_subtype
  exact le_ciInf fun k => (t_circle k k.2).le

theorem Hqk_nonconst : Hqk 0 ≠ Hqk (Real.pi : ℂ) := by
  intro h
  have h00 := congrArg (fun M : LemmaG.Mat 2 => (M 0 0).re) h
  simp only [Hqk_eq] at h00
  simp [Hq, dzq] at h00

/-- **Non-vacuity.** For the non-constant trigonometric two band family `Hqk` (range `d = 1`)
with its sorted eigen data `Sq`, all hypotheses of `lemG_trig` (with `a = −6`, `W = 12`,
`e = e₁`, `m = 2` i.e. Lean index `1`, `θ = 1/2`, `c₀ = c = 0`, `ρ = 3`) and of `lemG_m2_trig`
hold together. -/
theorem instance_hyps :
    Hqk 0 ≠ Hqk (Real.pi : ℂ) ∧
    (∀ x y : ℝ, ∀ u : Fin 2 → ℂ,
      -6 * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE 1 Cq x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE 1 Cq x y)) u
        ≤ (-6 + 12) * BernsteinMatrix.nsq u) ∧
    star LemmaGFull.eUp ⬝ᵥ LemmaGFull.eUp = 1 ∧ (1 : Fin 2) ≥ 1 ∧
    (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) ((((1 : Fin 2) : ℕ) : ℝ) / ((((1 : Fin 2) : ℕ) : ℝ) + 1)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) 3 ∧
    (Sq 0).t LemmaGFull.eUp ≤ 1 - 1 / 2 ∧
    1 - 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    (Sq 0).t LemmaGFull.eUp < ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp := by
  refine ⟨Hqk_nonconst, width_Hq, LemmaGFull.eUp_unit, le_rfl, ?_, mem_ball_self (by norm_num),
    by linarith [t_center], by linarith [half_le_iInf], half_le_iInf,
    lt_of_lt_of_le t_center half_le_iInf⟩
  simp only [Fin.val_one, Nat.cast_one]
  exact ⟨by norm_num, by norm_num⟩

/-- `lemG_trig` applied to the instance. -/
theorem lemG_trig_instance :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ 1 / 2 * (Sq 0).w 1
        + (⨆ k : sphere (0 : ℂ) 3,
            ((1 - (Sq k).t LemmaGFull.eUp) * (Sq k).w 1 + (Sq k).am 1 LemmaGFull.eUp))
        + ((1 : ℕ) : ℝ) ^ 2 * 12 * 3 ^ 2 / 2 := by
  obtain ⟨-, hW, he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := instance_hyps
  exact lemG_trig 1 Cq (-6) 12 hW Sq LemmaGFull.eUp he 1 le_rfl (1 / 2) hθ 0 0 3 hc hθ₁ hθ₂

/-- `lemG_m2_trig` applied to the instance. -/
theorem lemG_m2_trig_instance :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ (⨆ k : sphere (0 : ℂ) 3, (Sq k).am 1 LemmaGFull.eUp) + ((1 : ℕ) : ℝ) ^ 2 * 12 * 3 ^ 2 / 2 := by
  obtain ⟨-, hW, he, -, -, hc, -, -, hhalf, hlt⟩ := instance_hyps
  exact lemG_m2_trig 1 Cq (-6) 12 hW Sq LemmaGFull.eUp he 0 0 3 hc hhalf hlt

end Instance

end

end Qgeo.LemmaGTrig

#print axioms Qgeo.LemmaGTrig.lemG_trig
#print axioms Qgeo.LemmaGTrig.lemG_m2_trig
#print axioms Qgeo.LemmaGTrig.instance_hyps
#print axioms Qgeo.LemmaGTrig.lemG_trig_instance
#print axioms Qgeo.LemmaGTrig.lemG_m2_trig_instance
