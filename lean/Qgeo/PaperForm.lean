import Qgeo.SpectralWidth
import Qgeo.BoxHermitian

/-!
# The three range `d` lemmas in the paper's own form

Paper: `qgeo/paper/main.tex`. Model display line 100 (`H(k) = ∑_{|R_x|,|R_y| ≤ d} c_R e^{ik·R}`,
`c_{−R} = c_R^†`), total spectral width line 106, `r = D/W` line 108, Lemma `lem:bernsteinmatrix`
(lines 685 to 690), Lemma `lem:gradient` (lines 692 to 697), Lemma `lem:G` (lines 801 to 806).

This file joins `BoxHermitian` (Hermiticity from the hopping condition) and `SpectralWidth`
(the width hypothesis as a statement on eigenvalues). The standing data are bundled in
`RangeDHam N d`, whose fields are literal displays of the paper:

* `C m n` the hopping matrices `c_R`, `R = (m, n)` (line 100, the box `|m|, |n| ≤ d`);
* `hop`: `c_{−R} = c_R^†` for `R` in the box (line 100);
* `a`, `W`, `width`: every eigenvalue of every `H(k)` lies in `[a, a + W]` (line 106: one interval
  of length `W` containing the whole spectrum). The eigenvalues are Mathlib's, of the matrix
  `H(k)`, which is Hermitian by `hop` (the field `width` refers to that proof, it does not assume
  Hermiticity separately).

No field is a consequence of another one: Hermiticity, the numerical range bound, `0 ≤ W` are
derived (`RangeDHam.herm`, `RangeDHam.form`, `RangeDHam.W_nonneg`).

## Main theorems
* `lem_bernsteinmatrix` (line 686), `lem_bernsteinmatrix_word` (any order of partials).
* `lem_gradient` (line 693, `d²W²/(2D²)`), `lem_gradient_ratio` (line 693, `d²/(2r²)`).
* `lem_G_D` (line 804, printed form with the direct gap `D` of the lowest band), `lem_G` (line 804
  with the line 806 replacement of `D`), `lem_G_m2` (line 806, `m = 2`).
* `RangeDHam.ofAll`: the bundle from `c_{−R} = c_R^†` for all `R` (`HermCoeffAll`).

The point `k` is two reals `x y` in `lem_bernsteinmatrix`, a point of `ℝ × ℝ` in `lem_gradient`
and a point of `ℂ` in `lem_G` (as in the imported files); all three are `(kₓ, k_y)`.

## Instances
* `Mmod`: `H = cos x σ_y + cos y σ_z`, `d = 1`, `a = −2`, `W = 4`; `c_{(1,0)} = σ_y/2` has the
  off diagonal entry `−i/2` (`Mmod_complex`). Instance of the standing hypotheses and of
  `lem_bernsteinmatrix` (which has no other hypothesis).
* `Mrot`: `H = cos x σ_z + sin x σ_x`, `d = 1`, `a = −1`, `W = 2`, with the eigen data of
  `GradientTrig.trig_nonvacuous` (`gradient_instance`); `c_{(1,0)} = σ_z/2 − (i/2) σ_x`.
* `Mq`: `H = sin x σ_x + sin y σ_y + (cos x + cos y − 3/2) σ_z`, `d = 1`, `a = −6`, `W = 12`, with
  the data of `LemmaGTrig.instance_hyps` (`lemG_instance`).

## Stays on paper / differences from the printed statements
* `hop` is `c_{−R} = c_R^†` for `R` in the box `|R_x|, |R_y| ≤ d` (`HermCoeff d`), the only `R`
  for which the paper's `c_R` exist; `HermCoeffAll` (all `R ∈ ℤ²`) implies it (`ofAll`). On the box
  it is equivalent to Hermiticity of every `H(k)` (`BoxHermitian.isHermitian_iff_hermCoeff`).
* `W`: the paper defines `W = max_k E_N − min_k E_1`; Lean assumes only that some interval
  `[a, a + W]` contains every eigenvalue, i.e. `W ≥ max E_N − min E_1`. The paper's `W` is the
  choice `a = min E_1`; the Lean theorems are therefore (weakly) stronger.
* `N ≥ 1` (`NeZero N`) in `lem_bernsteinmatrix`: for `N = 0` the width condition is vacuous and
  the bound fails for `W < 0` (`SpectralWidth.opNorm_N0_counterexample`).
* `lem_gradient`: the paper's `D` is the direct gap minimised over all `k` (line 104); Lean uses
  the gap at the point `k` only (`IsolatedSimple`, weaker). The differentiable unit eigenvector
  field `ψ`, the differentiable eigenvalue `E` and `Hψ = Eψ` near `k` are hypotheses; the paper
  takes them from the isolation of the band (local unit eigenvector, line 113). The ratio form
  assumes `0 < W`, implicit in the paper's `r = D/W ∈ (0, 1]` (line 108). The "hence `Λ²`" clause
  is the pointwise bound at every `k` (`Λ² = max_k tr g`, line 121) and is not restated.
* `lem_G`: Lean index `m : Fin N` is the paper's `m − 1`, so `1 ≤ m` and `θ ≤ m/(m+1)` read
  `m ≥ 2` and `θ ≤ (m−1)/m`. "Lowest band isolated" is not used: the conclusion is the line 806
  form, with the smallest `E₂ − E₁` on `{c} ∪ ∂D`. The eigen data `t, w_m, a_m` (line 799) are
  those of a sorted eigendecomposition `S k` of `H(k)`.
-/

namespace Qgeo.PaperForm

open Matrix Finset Metric Filter Topology
open Qgeo.BernsteinMatrix
open Qgeo.LemmaG (SortedEigen)

noncomputable section

/-! ## 1. The standing hypotheses -/

/-- **A range `d` Bloch Hamiltonian on `ℂᴺ` with total width `W`** (main.tex lines 98 to 106).
`H(k) = ∑_{|m|,|n| ≤ d} e^{i(m kₓ + n k_y)} C m n` (`boxE d C`). Fields: the hopping matrices, the
hopping condition `c_{−R} = c_R^†` on the box (line 100), and one interval `[a, a + W]` containing
every eigenvalue of every `H(k)` (line 106). -/
structure RangeDHam (N d : ℕ) where
  /-- The hopping matrices `c_R`, `R = (m, n)` (line 100). -/
  C : ℤ → ℤ → Ent N
  /-- `c_{−R} = c_R^†` for `|R_x|, |R_y| ≤ d` (line 100). -/
  hop : BoxHermitian.HermCoeff d C
  /-- Lower end of the spectral interval. -/
  a : ℝ
  /-- Total spectral width (line 106). -/
  W : ℝ
  /-- Every eigenvalue of every `H(k)` lies in `[a, a + W]` (line 106). -/
  width : ∀ x y : ℝ, ∀ i : Fin N,
    a ≤ (BoxHermitian.isHermitian_of_hermCoeff d C hop x y).eigenvalues i ∧
      (BoxHermitian.isHermitian_of_hermCoeff d C hop x y).eigenvalues i ≤ a + W

namespace RangeDHam

variable {N d : ℕ}

/-- `H(k)` is Hermitian (from `hop`). -/
theorem herm (M : RangeDHam N d) (x y : ℝ) : (Matrix.of (boxE d M.C x y)).IsHermitian :=
  BoxHermitian.isHermitian_of_hermCoeff d M.C M.hop x y

/-- The numerical range form of the width condition, used by the imported files. -/
theorem form (M : RangeDHam N d) :
    ∀ x y : ℝ, ∀ u : Fin N → ℂ, M.a * nsq u ≤ gform (Matrix.of (boxE d M.C x y)) u ∧
      gform (Matrix.of (boxE d M.C x y)) u ≤ (M.a + M.W) * nsq u := fun x y =>
  (SpectralWidth.form_iff_eigenvalues (M.herm x y) M.a (M.a + M.W)).2 (M.width x y)

/-- `0 ≤ W` for `N ≥ 1`. -/
theorem W_nonneg [NeZero N] (M : RangeDHam N d) : 0 ≤ M.W := by
  have h := M.width 0 0 0
  linarith [h.1, h.2]

/-- Construction from the paper's display `c_{−R} = c_R^†` for all `R` (`HermCoeffAll`, line 100);
the field `hop` only needs it on the box `|R_x|, |R_y| ≤ d`, where the `c_R` of the model live. -/
abbrev ofAll (C : ℤ → ℤ → Ent N) (hC : BoxHermitian.HermCoeffAll C) (a W : ℝ)
    (width : ∀ x y : ℝ, ∀ i : Fin N,
      a ≤ (BoxHermitian.isHermitian_of_hermCoeffAll d C hC x y).eigenvalues i ∧
        (BoxHermitian.isHermitian_of_hermCoeffAll d C hC x y).eigenvalues i ≤ a + W) :
    RangeDHam N d :=
  ⟨C, BoxHermitian.hermCoeff_of_all d C hC, a, W, width⟩

end RangeDHam

/-! ## 2. Lemma `lem:bernsteinmatrix` -/

/-- **Lemma `lem:bernsteinmatrix`** (main.tex lines 685 to 687).
Hypotheses, line by line:
* `M : RangeDHam N d`: range `d` model with `c_{−R} = c_R^†` (line 100) and total width `W`
  (line 106);
* `[NeZero N]`: at least one band (implicit in the paper; needed, see the module docstring);
* `(i, j) ≠ (0, 0)`: the multi-index `α = (i, j) ≠ 0` (line 686).
Conclusion: `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2`, operator norm on `ℂᴺ` (line 686).
Nothing the paper derives is assumed. -/
theorem lem_bernsteinmatrix {N d : ℕ} [NeZero N] (M : RangeDHam N d)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d M.C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * M.W / 2 :=
  BoxHermitian.opNorm_pd_le_coeff d M.C M.a M.W M.W_nonneg M.form M.hop i j hij x y

/-- Lemma `lem:bernsteinmatrix` for the partials taken in any order (a nonempty word `w` of `∂ₓ`,
`∂ᵧ`), so `∂^α` needs no convention (main.tex line 686). -/
theorem lem_bernsteinmatrix_word {N d : ℕ} [NeZero N] (M : RangeDHam N d)
    (w : List Bool) (hw : w ≠ []) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (BoxHermitian.dword w (boxE d M.C) x y))‖ ≤ (d : ℝ) ^ w.length * M.W / 2 :=
  BoxHermitian.opNorm_dword_le_coeff d M.C M.a M.W M.W_nonneg M.form M.hop w hw x y

/-! ## 3. Lemma `lem:gradient` -/

open Qgeo.GradientFull Qgeo.GradientTrig in
/-- **Lemma `lem:gradient`** (main.tex lines 692 to 693), first form `tr g ≤ d²W²/(2D²)`.
Hypotheses, line by line:
* `M : RangeDHam N d`: line 100 and line 106;
* `0 < D`, `IsolatedSimple (H(k)) (E k) (ψ k) D`: "isolated band" (lines 103 to 105), here only at
  the point `k`: `E(k)` is a simple eigenvalue with eigenvector `ψ(k)` and every other eigenvalue of
  `H(k)` is at distance `≥ D`;
* `‖ψ k‖ = 1`: `ψ` a local unit eigenvector (line 113);
* still assumed, derived on paper: `ψ` and `E` differentiable at `k`, and `H ψ = E ψ` near `k`
  (the paper's local differentiable eigenvector of an isolated band, line 113, used in the proof
  line 696).
Conclusion: `tr g(k) ≤ d²W²/(2D²)`, with `tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²` (`trg`, line 115). Here `k` is
a point of `ℝ × ℝ` (in `lem_bernsteinmatrix` two reals `x y`, in `lem_G` a point of `ℂ`). -/
theorem lem_gradient {N d : ℕ} (M : RangeDHam N d)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hiso : IsolatedSimple (Hop d M.C k) (E k) (ψ k) D) (hψ1 : ‖ψ k‖ = 1)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
      ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) :=
  lem_gradient_trig d M.C M.a M.W M.form M.herm ψ E k D hD hψ1 hiso hψd hEd heig

open Qgeo.GradientFull Qgeo.GradientTrig in
/-- **Lemma `lem:gradient`, ratio form** (main.tex line 693, `tr g ≤ d²/(2r²)`, `r = D/W`).
Hypotheses as in `lem_gradient`, plus `0 < W` (line 108: `r = D/W ∈ (0, 1]` presupposes it). -/
theorem lem_gradient_ratio {N d : ℕ} (M : RangeDHam N d) (hW : 0 < M.W)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hiso : IsolatedSimple (Hop d M.C k) (E k) (ψ k) D) (hψ1 : ‖ψ k‖ = 1)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤ (d : ℝ) ^ 2 / (2 * (D / M.W) ^ 2) :=
  lem_gradient_trig_ratio d M.C M.a M.W hW M.form M.herm ψ E k D hD hψ1 hiso hψd hEd heig

/-! ## 4. Lemma `lem:G` -/

section LemmaG

variable {n d : ℕ}

open Qgeo.LemmaGTrig

/-- **Lemma `lem:G`** (main.tex lines 801 to 806), in the line 806 form.
Hypotheses, line by line:
* `M : RangeDHam (n + 2) d`: line 100 and line 106, `N = n + 2 ≥ 2` bands;
* `S k`: sorted eigen data of `H(k)`, defining `t`, `w_m`, `a_m` (line 799);
* `e` a unit vector (line 802);
* `1 ≤ m`, `θ ∈ (0, m/(m+1)]`: the paper's `m ∈ {2, …, N}`, `θ ∈ (0, (m−1)/m]` with Lean index
  `m` = paper `m − 1` (line 802);
* `c ∈ D_ρ(c₀)`, a disc in `ℂ ≅ ℝ²` (line 802);
* `t(c) ≤ 1 − θ ≤ min_{∂D} t` (line 802, `τ₁ ≤ 1 − θ ≤ τ₂`).
Conclusion: line 804 with `D` replaced by `min(E₂ − E₁)` on `{c} ∪ ∂D` (line 806). The paper's
"lowest band isolated" is not needed for this form. Nothing the paper derives is assumed. -/
theorem lem_G (M : RangeDHam (n + 2) d) (S : ∀ k, SortedEigen (Htrig d M.C k))
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + (d : ℝ) ^ 2 * M.W * ρ ^ 2 / 2 :=
  lemG_trig d M.C M.a M.W M.form S e he m hm θ hθ c₀ c ρ hc hθ₁ hθ₂

/-- **Lemma `lem:G`, printed form with `D`** (main.tex line 804). Hypotheses of `lem_G`, plus
"the lowest band is isolated" with direct gap `D` (lines 102 to 105, line 802): `D ≤ E₂(k) − E₁(k)`
for every `k` (the paper's `D` is the minimum, an admissible choice). `D > 0` is not needed. -/
theorem lem_G_D (M : RangeDHam (n + 2) d) (S : ∀ k, SortedEigen (Htrig d M.C k))
    (D : ℝ) (hD : ∀ k, D ≤ (S k).E 1 - (S k).E 0)
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e) * D
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + (d : ℝ) ^ 2 * M.W * ρ ^ 2 / 2 := by
  have hρ : 0 ≤ ρ := by
    have h1 := mem_ball.mp hc
    have h2 := dist_nonneg (x := c) (y := c₀)
    linarith
  haveI : Nonempty (sphere c₀ ρ) := (NormedSpace.sphere_nonempty.mpr hρ).to_subtype
  have hmin : D ≤ min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0)) :=
    le_min (hD c) (le_ciInf fun k => hD k)
  have hnn : 0 ≤ (⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e := by linarith
  exact (mul_le_mul_of_nonneg_left hmin hnn).trans
    (lem_G M S e he m hm θ hθ c₀ c ρ hc hθ₁ hθ₂)

/-- **Lemma `lem:G`, `m = 2`** (main.tex line 806): hypotheses as in `lem_G`, with `m = 2` (Lean
index `1`) and `min_{∂D} t ≥ 1/2`, `t(c) < min_{∂D} t` in place of the `θ` conditions. -/
theorem lem_G_m2 (M : RangeDHam (n + 2) d) (S : ∀ k, SortedEigen (Htrig d M.C k))
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hhalf : 1 / 2 ≤ ⨅ k : sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : sphere c₀ ρ, (S k).am 1 e) + (d : ℝ) ^ 2 * M.W * ρ ^ 2 / 2 :=
  lemG_m2_trig d M.C M.a M.W M.form S e he c₀ c ρ hc hhalf hlt

end LemmaG

/-! ## 5. Instances -/

/-- `H = cos x σ_y + cos y σ_z` (`BoxHermitian.Cmod`), `d = 1`, `[a, a + W] = [−2, 2]`. -/
abbrev Mmod : RangeDHam 2 1 where
  C := BoxHermitian.Cmod
  hop := BoxHermitian.hermCoeff_of_all 1 BoxHermitian.Cmod BoxHermitian.hermAll_Cmod
  a := -2
  W := 4
  width x y := (SpectralWidth.form_iff_eigenvalues
    (BoxHermitian.isHermitian_of_hermCoeff 1 BoxHermitian.Cmod
      (BoxHermitian.hermCoeff_of_all 1 BoxHermitian.Cmod BoxHermitian.hermAll_Cmod) x y)
    (-2) (-2 + 4)).1 (BoxHermitian.model_width x y)

/-- The standing model has genuinely complex off diagonal hopping: `c_{(1,0)} = σ_y/2`, entries
`(0,1) = −i/2`, `(1,0) = i/2`, and it satisfies the paper's display for all `R` as well. -/
theorem Mmod_complex :
    Mmod.C 1 0 0 1 = -Complex.I / 2 ∧ Mmod.C 1 0 1 0 = Complex.I / 2 ∧
      BoxHermitian.HermCoeffAll Mmod.C := by
  obtain ⟨-, -, hall, -, -, -, -, h1, h2, -⟩ := BoxHermitian.model_nonvacuous
  exact ⟨h1, h2, hall⟩

/-- `lem_bernsteinmatrix` applied to `Mmod`, `α = (1, 1)`: `‖∂ₓ∂ᵧH(k)‖ ≤ 1² · 4/2`. -/
theorem bernstein_instance (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv 1 (fun s => iteratedDeriv 1 (fun t => boxE 1 Mmod.C s t) y) x))‖
      ≤ ((1 : ℕ) : ℝ) ^ (1 + 1) * Mmod.W / 2 :=
  lem_bernsteinmatrix Mmod 1 1 (by decide) x y

/-- `lem_bernsteinmatrix_word` applied to `Mmod`, word `∂ₓ∂ᵧ` (`[true, false]`). -/
theorem bernstein_word_instance (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.of (BoxHermitian.dword [true, false] (boxE 1 Mmod.C) x y))‖
      ≤ ((1 : ℕ) : ℝ) ^ [true, false].length * Mmod.W / 2 :=
  lem_bernsteinmatrix_word Mmod [true, false] (by simp) x y

/-- `H = cos x σ_z + sin x σ_x` (`GradientTrig.Crot`), `d = 1`, `[a, a + W] = [−1, 1]`;
`c_{(1,0)} = σ_z/2 − (i/2) σ_x` (complex off diagonal). -/
abbrev Mrot : RangeDHam 2 1 where
  C := GradientTrig.Crot
  hop := BoxHermitian.hermCoeff_of_isHermitian 1 GradientTrig.Crot GradientTrig.rot_herm
  a := -1
  W := 2
  width x y := (SpectralWidth.form_iff_eigenvalues
    (BoxHermitian.isHermitian_of_hermCoeff 1 GradientTrig.Crot
      (BoxHermitian.hermCoeff_of_isHermitian 1 GradientTrig.Crot GradientTrig.rot_herm) x y)
    (-1) (-1 + 2)).1 (GradientTrig.rot_width x y)

open Qgeo.GradientFull Qgeo.GradientTrig in
/-- **Non-vacuity of `lem_gradient`, `lem_gradient_ratio`**: for `Mrot` with
`ψ(k) = (cos(kₓ/2), sin(kₓ/2))`, `E = 1`, `k = 0`, `D = 2`, every hypothesis holds, and `0 < W`. -/
theorem gradient_instance :
    0 < Mrot.W ∧ (0 : ℝ) < 2 ∧ IsolatedSimple (Hop 1 Mrot.C 0) (Erot 0) (ψrot 0) 2 ∧
      ‖ψrot 0‖ = 1 ∧ DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Mrot.C k' (ψrot k') = (Erot k' : ℂ) • ψrot k') := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5⟩ := trig_nonvacuous
  exact ⟨show (0 : ℝ) < 2 by norm_num, two_pos, h2, h1, h3, h4, h5⟩

open Qgeo.GradientFull Qgeo.GradientTrig in
/-- `lem_gradient_ratio` applied to the instance: `tr g(0) ≤ 1/(2 (2/2)²)`. -/
theorem gradient_ratio_applied :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / Mrot.W) ^ 2) := by
  obtain ⟨hW, hD, h2, h1, h3, h4, h5⟩ := gradient_instance
  exact lem_gradient_ratio Mrot hW ψrot Erot 0 2 hD h2 h1 h3 h4 h5

open Qgeo.GradientFull Qgeo.GradientTrig in
/-- `lem_gradient` applied to the instance. -/
theorem gradient_applied :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hD, h2, h1, h3, h4, h5⟩ := gradient_instance
  exact lem_gradient Mrot ψrot Erot 0 2 hD h2 h1 h3 h4 h5

/-- `H = sin x σ_x + sin y σ_y + (cos x + cos y − 3/2) σ_z` (`LemmaGTrig.Cq`), `d = 1`,
`[a, a + W] = [−6, 6]`. -/
abbrev Mq : RangeDHam 2 1 where
  C := LemmaGTrig.Cq
  hop := BoxHermitian.hermCoeff_of_isHermitian 1 LemmaGTrig.Cq
    (fun x y => LemmaGTrig.Hqk_herm ⟨x, y⟩)
  a := -6
  W := 12
  width x y := (SpectralWidth.form_iff_eigenvalues
    (BoxHermitian.isHermitian_of_hermCoeff 1 LemmaGTrig.Cq
      (BoxHermitian.hermCoeff_of_isHermitian 1 LemmaGTrig.Cq
        (fun x y => LemmaGTrig.Hqk_herm ⟨x, y⟩)) x y)
    (-6) (-6 + 12)).1 (LemmaGTrig.width_Hq x y)

open Qgeo.LemmaGTrig in
/-- **Non-vacuity of `lem_G`, `lem_G_m2`**: `Mq` with its sorted eigen data `Sq`, `e = e₁`,
`m = 2` (Lean `1`), `θ = 1/2`, `c₀ = c = 0`, `ρ = 3`: every hypothesis of both theorems holds. -/
theorem lemG_instance :
    star LemmaGFull.eUp ⬝ᵥ LemmaGFull.eUp = 1 ∧ (1 : Fin 2) ≥ 1 ∧
    (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) ((((1 : Fin 2) : ℕ) : ℝ) / ((((1 : Fin 2) : ℕ) : ℝ) + 1)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) 3 ∧
    (Sq 0).t LemmaGFull.eUp ≤ 1 - 1 / 2 ∧
    1 - 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    (Sq 0).t LemmaGFull.eUp < ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp :=
  instance_hyps.2.2

open Qgeo.LemmaGTrig in
/-- `lem_G` applied to the instance. -/
theorem lemG_applied :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ 1 / 2 * (Sq 0).w 1
        + (⨆ k : sphere (0 : ℂ) 3,
            ((1 - (Sq k).t LemmaGFull.eUp) * (Sq k).w 1 + (Sq k).am 1 LemmaGFull.eUp))
        + ((1 : ℕ) : ℝ) ^ 2 * Mq.W * 3 ^ 2 / 2 := by
  obtain ⟨he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := lemG_instance
  exact lem_G (n := 0) Mq Sq LemmaGFull.eUp he 1 le_rfl (1 / 2) hθ 0 0 3 hc hθ₁ hθ₂

open Qgeo.LemmaGTrig in
/-- `lem_G_D` applied to the instance with `D = 0` (`0 ≤ E₂ − E₁` by sorting; no positive gap of
this model is proved here). -/
theorem lemG_D_applied :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp) * 0
      ≤ 1 / 2 * (Sq 0).w 1
        + (⨆ k : sphere (0 : ℂ) 3,
            ((1 - (Sq k).t LemmaGFull.eUp) * (Sq k).w 1 + (Sq k).am 1 LemmaGFull.eUp))
        + ((1 : ℕ) : ℝ) ^ 2 * Mq.W * 3 ^ 2 / 2 := by
  obtain ⟨he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := lemG_instance
  have hD : ∀ k, (0 : ℝ) ≤ (Sq k).E 1 - (Sq k).E 0 := fun k => by
    have := (Sq k).mono (show (0 : Fin 2) ≤ 1 by decide)
    linarith
  exact lem_G_D (n := 0) Mq Sq 0 hD LemmaGFull.eUp he 1 le_rfl (1 / 2) hθ 0 0 3 hc hθ₁ hθ₂

open Qgeo.LemmaGTrig in
/-- `lem_G_m2` applied to the instance. -/
theorem lemG_m2_applied :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ (⨆ k : sphere (0 : ℂ) 3, (Sq k).am 1 LemmaGFull.eUp)
        + ((1 : ℕ) : ℝ) ^ 2 * Mq.W * 3 ^ 2 / 2 := by
  obtain ⟨he, -, -, hc, -, -, hhalf, hlt⟩ := lemG_instance
  exact lem_G_m2 (n := 0) Mq Sq LemmaGFull.eUp he 0 0 3 hc hhalf hlt

end

end Qgeo.PaperForm

#print axioms Qgeo.PaperForm.RangeDHam.form
#print axioms Qgeo.PaperForm.lem_bernsteinmatrix
#print axioms Qgeo.PaperForm.lem_bernsteinmatrix_word
#print axioms Qgeo.PaperForm.lem_gradient
#print axioms Qgeo.PaperForm.lem_gradient_ratio
#print axioms Qgeo.PaperForm.lem_G
#print axioms Qgeo.PaperForm.lem_G_D
#print axioms Qgeo.PaperForm.lem_G_m2
#print axioms Qgeo.PaperForm.bernstein_word_instance
#print axioms Qgeo.PaperForm.lemG_D_applied
#print axioms Qgeo.PaperForm.Mmod_complex
#print axioms Qgeo.PaperForm.bernstein_instance
#print axioms Qgeo.PaperForm.gradient_instance
#print axioms Qgeo.PaperForm.gradient_ratio_applied
#print axioms Qgeo.PaperForm.gradient_applied
#print axioms Qgeo.PaperForm.lemG_instance
#print axioms Qgeo.PaperForm.lemG_applied
#print axioms Qgeo.PaperForm.lemG_m2_applied
