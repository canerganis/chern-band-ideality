import Qgeo.GradientClosed
import Qgeo.SimpleNearby
import Qgeo.CorollariesClosed

/-!
# The band's `tr g` is one function; `Λ²` is one number; periodicity

Paper: `qgeo/paper/main.tex`, Section `Setting and definitions`, lines 100 to 124: the model
(line 100, `H` `2π` periodic, line 102), the isolated band and `D` (lines 102 to 105), `W`
(line 106), `tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²` with "`ψ` a local unit eigenvector" (lines 113 to 115) and
`Λ² = max_k tr g` (line 121).

## Main results
* `isTrG_unique` (lines 113 to 115): under the hypotheses of `GradientClosed.lem_gradient_sup`
  (every `E₀ k` a simple eigenvalue with gap `≥ D > 0`), two pointwise `tr g` functions (`IsTrG`)
  are equal. `band_trg_existsUnique`: there is exactly one.
* `trgBand M E₀`: the canonical function, defined from `M` and `E₀` alone (no `ψ₀`, no `D`);
  `trgBand_spec`, `trgBand_eq_field` (any admissible local field at `k` computes `trgBand k`).
* `LsqBand M E₀ = ⨆ k, trgBand M E₀ k` and `LsqBand_le`, `LsqBand_le_ratio` (line 121, line 693).
* `Band_TG_eq`, `Band_Lsq_eq`, `Band_Lsq_congr`: every `CorollariesClosed.Band` has `TG = trgBand`,
  so two bands with the same model and the same `E₀` have the same `Λ²`.
* `trgBand_translate`, `trgBand_periodic_x`, `trgBand_periodic_y` (line 102): if `E₀` is `2π`
  periodic in a variable, so is `trgBand`. `Hop_periodic_x`, `Hop_periodic_y`: `H(k)` is.

* `exists_C1_field`: near a simple eigenvalue of a `C¹` Hermitian family there is a unit eigenvector
  field that is `C¹` at every point of a neighbourhood (Mathlib's `C¹` implicit function theorem on
  `EigenField.eigMap`; `EigenField` had differentiability at the point only).
* `trgBand_continuousAt`, `trgBand_continuous` (line 115): with `E₀` continuous, `trgBand` is
  continuous. `LsqBand_isMax` (line 121): with `E₀` also `2π` periodic in both variables, the
  supremum is a maximum, attained at a point of `[0, 2π]²`: the paper's `Λ² = max_k tr g`.

## Instances (rotating model `Mrot`, `E₀ = Erot = 1`, `ψ₀ = ψrot`, `D = 2`)
* `trg_ψrot`: `tr g` of `ψrot` is `1/4` at every `k` (the library had `k = 0` only).
* `rot_trgBand`: `trgBand Mrot Erot = fun _ => 1/4`; `rot_LsqBand`: `Λ² = 1/4`, attained.
* `rotBand'`: a second `Band` on `Mrot`, `Erot` with `TG` computed from the other gauge `χrot`;
  `rot_Lsq_congr`: both bands have `Lsq = 1/4`.

## What must be assumed, and why
* Periodicity of `E₀` is a hypothesis. It does not follow from the pointwise data: `E₀` may pick a
  different simple eigenvalue at `k` and at `k + 2π e_x` (for `N ≥ 3` with all eigenvalues simple and
  separated, any pointwise choice is admissible). For the paper's `E_n` (`n`-th sorted eigenvalue)
  it holds since `H` is periodic; for a continuous `E₀` it follows on paper (intermediate value
  argument, see the report), not formalised here.
* No continuity of `E₀` is needed for (1) and (2): uniqueness is pointwise.
* Continuity of `E₀` is a hypothesis of (3) and cannot be dropped: a pointwise `E₀` that jumps
  between two simple eigenvalues makes `trgBand` jump. For the paper's sorted `E_n` it holds
  (continuity of ordered eigenvalues); that identification is not formalised.
* `rot_isMax` and `rot_trgBand` use a model with `C = 0` (`Mrot` depends on `kₓ` only), so they show
  the hypotheses are consistent, not that the paper's `|C| = 1` class is inhabited.
-/

namespace Qgeo.BandMetric

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig Qgeo.PaperForm Qgeo.GradientClosed
open Module.End Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {N d : ℕ}

/-! ## 1. Helpers on the model -/

theorem Hop_symm (M : RangeDHam N d) (k : ℝ × ℝ) :
    (Hop d M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)).IsSymmetric :=
  (Matrix.isSymmetric_toEuclideanLin_iff (A := Matrix.of (boxE d M.C k.1 k.2))).2 (M.herm k.1 k.2)

theorem Hop_continuous (M : RangeDHam N d) : Continuous (Hop d M.C) :=
  (Qgeo.EigenField.Hop_contDiff d M.C).continuous

/-- Two admissible local fields at `k` of the same eigenvalue `E₀` give the same `tr g(k)`. -/
theorem trg_eq_of_fields (M : RangeDHam N d) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hEk : E k = E₀)
    (hψd : DifferentiableAt ℝ ψ k) (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k')
    (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hE'k : E' k = E₀)
    (hχd : DifferentiableAt ℝ χ k) (hunit' : ∀ᶠ k' in 𝓝 k, ‖χ k'‖ = 1)
    (heig' : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (χ k') = (E' k' : ℂ) • χ k') :
    trg (χ k) (fderiv ℝ χ k (1, 0)) (fderiv ℝ χ k (0, 1))
      = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) := by
  have hiso' : IsolatedSimple (Hop d M.C k) E₀ (ψ k) D := by
    have h := heig.self_of_nhds
    rw [hEk] at h
    exact isolated_transfer hiso (ne_zero_of_norm_one hunit.self_of_nhds) h
  exact Qgeo.SimpleNearby.trg_unique (Hop d M.C) k (Hop_continuous M).continuousAt
    (Eventually.of_forall (Hop_symm M)) E₀ (ψ k) D hD hiso' E ψ hEk rfl hψd heig hunit E' χ hE'k
    hχd heig' hunit'

/-! ## 2. One `tr g` function per band -/

/-- **Uniqueness of the band's `tr g`** (main.tex lines 113 to 115: `tr g` defined through "a local
unit eigenvector", line 121: `Λ² = max_k tr g` presupposes one function). Hypotheses: `M` (lines
100, 106); `0 < D` and, at every `k`, `E₀ k` a simple eigenvalue of `H(k)` (eigenvector `ψ₀ k`) with
every other eigenvalue at distance `≥ D` (lines 103 to 105). Then any two pointwise `tr g`
functions of `E₀` coincide. No continuity of `E₀` or `ψ₀` and no normalisation of `ψ₀` is used. -/
theorem isTrG_unique (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N))
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D)
    {TG TG' : ℝ × ℝ → ℝ} (h : IsTrG M E₀ TG) (h' : IsTrG M E₀ TG') : TG = TG' := by
  funext k
  obtain ⟨E, ψ, hEk, -, hψd, hunit, heig, hT⟩ := h k
  obtain ⟨E', χ, hE'k, -, hχd, hunit', heig', hT'⟩ := h' k
  rw [hT, hT']
  exact (trg_eq_of_fields M k D hD (E₀ k) (ψ₀ k) (hiso k) E ψ hEk hψd hunit heig E' χ hE'k hχd
    hunit' heig').symm

/-- **The band's `tr g` function** (main.tex line 115), from the model and the band energy alone:
the unique `IsTrG` function when one exists (`trgBand_spec`), an unspecified function otherwise
(Hilbert choice). -/
def trgBand (M : RangeDHam N d) (E₀ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Classical.epsilon fun TG => IsTrG M E₀ TG

/-- `trgBand` is a pointwise `tr g` of the band (main.tex lines 113 to 115). Hypotheses of
`lem_gradient_sup` (lines 100, 103 to 106). -/
theorem trgBand_spec (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    IsTrG M E₀ (trgBand M E₀) := by
  exact Classical.epsilon_spec (lem_gradient_sup M D hD E₀ ψ₀ hψ₀ hiso).1

/-- **Exactly one `tr g` function** (main.tex lines 113 to 115 and 121). Hypotheses of
`lem_gradient_sup` (lines 100, 103 to 106). -/
theorem band_trg_existsUnique (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    ∃! TG, IsTrG M E₀ TG :=
  ⟨trgBand M E₀, trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso,
    fun _ h => isTrG_unique M D hD E₀ ψ₀ hiso h (trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso)⟩

/-- **Every admissible local field computes `trgBand`** (main.tex line 115, "`ψ` a local unit
eigenvector"): a unit eigenvector field near `k`, differentiable at `k`, whose eigenvalue passes
through `E₀ k` at `k`, has `tr g(k) = trgBand M E₀ k` (any gauge; the eigenvalue need not be
differentiable). Hypotheses of `lem_gradient_sup` (lines 100, 103 to 106). -/
theorem trgBand_eq_field (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (k : ℝ × ℝ)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hEk : E k = E₀ k)
    (hψd : DifferentiableAt ℝ ψ k) (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trgBand M E₀ k = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) := by
  obtain ⟨E', χ, hE'k, -, hχd, hunit', heig', hT⟩ := trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso k
  rw [hT]
  exact trg_eq_of_fields M k D hD (E₀ k) (ψ₀ k) (hiso k) E ψ hEk hψd hunit heig E' χ hE'k hχd
    hunit' heig'

/-! ## 3. `Λ²` is one number -/

/-- `Λ² = sup_k tr g` of the band (main.tex line 121; the paper writes `max`). -/
def LsqBand (M : RangeDHam N d) (E₀ : ℝ × ℝ → ℝ) : ℝ := ⨆ k, trgBand M E₀ k

/-- **`Λ² ≤ d²W²/(2D²)`** for the canonical `tr g` (main.tex line 693, `Λ²` line 121). Hypotheses
of `lem_gradient_sup` (lines 100, 103 to 106). -/
theorem LsqBand_le (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    BddAbove (Set.range (trgBand M E₀)) ∧
      LsqBand M E₀ ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) :=
  (lem_gradient_sup M D hD E₀ ψ₀ hψ₀ hiso).2 _ (trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso)

/-- **`Λ² ≤ d²/(2r²)`**, `r = D/W` (main.tex line 693), for `N ≥ 2`. -/
theorem LsqBand_le_ratio (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (E₀ : ℝ × ℝ → ℝ) (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    LsqBand M E₀ ≤ (d : ℝ) ^ 2 / (2 * (D / M.W) ^ 2) :=
  ((lem_gradient_sup_ratio M hN D hD E₀ ψ₀ hψ₀ hiso).2 _ (trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso)).2

open Qgeo.CorollariesClosed in
/-- **A `Band`'s chosen `TG` is the canonical one** (main.tex lines 113 to 115). -/
theorem Band_TG_eq (b : Band N d) : b.TG = trgBand b.M b.E₀ :=
  isTrG_unique b.M b.D b.hD b.E₀ b.ψ₀ b.hiso b.hTG
    (trgBand_spec b.M b.D b.hD b.E₀ b.ψ₀ b.hψ₀ b.hiso)

open Qgeo.CorollariesClosed in
/-- **A `Band`'s `Λ²` is the canonical one** (main.tex line 121). -/
theorem Band_Lsq_eq (b : Band N d) : b.Lsq = LsqBand b.M b.E₀ := by
  show (⨆ k, b.TG k) = ⨆ k, trgBand b.M b.E₀ k
  rw [Band_TG_eq]

open Qgeo.CorollariesClosed in
/-- **`Λ²` depends only on the model and the band energy** (main.tex line 121): two `Band`s with
the same `M` and the same `E₀` (any `D`, `ψ₀`, `TG`) have the same `Lsq`. -/
theorem Band_Lsq_congr (b₁ b₂ : Band N d) (hM : b₁.M = b₂.M) (hE : b₁.E₀ = b₂.E₀) :
    b₁.Lsq = b₂.Lsq := by
  rw [Band_Lsq_eq, Band_Lsq_eq, hM, hE]

/-! ## 4. Periodicity -/

/-- One exponential of `boxE` is unchanged by `k ↦ k + 2π(p, q)`. -/
theorem exp_shift (m n p q : ℤ) (x y : ℝ) :
    Complex.exp (Complex.I * ((m : ℂ) * ((x + 2 * Real.pi * p : ℝ) : ℂ)
        + (n : ℂ) * ((y + 2 * Real.pi * q : ℝ) : ℂ)))
      = Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) := by
  have h : Complex.I * ((m : ℂ) * ((x + 2 * Real.pi * p : ℝ) : ℂ)
        + (n : ℂ) * ((y + 2 * Real.pi * q : ℝ) : ℂ))
      = Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))
        + ((m * p + n * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `boxE` is `2π` periodic in each variable (main.tex line 102). -/
theorem boxE_add (C : ℤ → ℤ → Ent N) (x y : ℝ) (p q : ℤ) :
    boxE d C (x + 2 * Real.pi * p) (y + 2 * Real.pi * q) = boxE d C x y := by
  simp only [boxE, exp_shift]

/-- `H(k + 2πe_x) = H(k)` (main.tex line 102). -/
theorem Hop_periodic_x (C : ℤ → ℤ → Ent N) (k : ℝ × ℝ) :
    Hop d C (k + (2 * Real.pi, 0)) = Hop d C k := by
  have h := boxE_add (d := d) C k.1 k.2 1 0
  simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero] at h
  unfold Hop
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [h]

/-- `H(k + 2πe_y) = H(k)` (main.tex line 102). -/
theorem Hop_periodic_y (C : ℤ → ℤ → Ent N) (k : ℝ × ℝ) :
    Hop d C (k + (0, 2 * Real.pi)) = Hop d C k := by
  have h := boxE_add (d := d) C k.1 k.2 0 1
  simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, add_zero] at h
  unfold Hop
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [h]

/-- Translating admissible local fields: if `H` and `E₀` are invariant under `k ↦ k + v`, a
pointwise `tr g` composed with the translation is again one. -/
theorem isTrG_translate (M : RangeDHam N d) (E₀ : ℝ × ℝ → ℝ) (v : ℝ × ℝ)
    (hH : ∀ k, Hop d M.C (k + v) = Hop d M.C k) (hE : ∀ k, E₀ (k + v) = E₀ k)
    {TG : ℝ × ℝ → ℝ} (h : IsTrG M E₀ TG) : IsTrG M E₀ (fun k => TG (k + v)) := by
  intro k
  obtain ⟨E, ψ, hEk, hEd, hψd, hunit, heig, hT⟩ := h (k + v)
  have ht : Tendsto (fun x : ℝ × ℝ => x + v) (𝓝 k) (𝓝 (k + v)) :=
    (continuous_id.add continuous_const).tendsto k
  refine ⟨fun x => E (x + v), fun x => ψ (x + v), hEk.trans (hE k),
    (differentiableAt_comp_add_right v).2 hEd, (differentiableAt_comp_add_right v).2 hψd,
    ht.eventually hunit, (ht.eventually heig).mono fun x hx => ?_, ?_⟩
  · show Hop d M.C x (ψ (x + v)) = (E (x + v) : ℂ) • ψ (x + v)
    rw [← hH x]
    exact hx
  · show TG (k + v) = trg (ψ (k + v)) (fderiv ℝ (fun x => ψ (x + v)) k (1, 0))
      (fderiv ℝ (fun x => ψ (x + v)) k (0, 1))
    rw [fderiv_comp_add_right]
    exact hT

/-- **Translation invariance of `trgBand`**: hypotheses of `lem_gradient_sup` (lines 100, 103 to
106), a vector `v` with `H(k + v) = H(k)` and `E₀(k + v) = E₀(k)` for all `k`. -/
theorem trgBand_translate (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (v : ℝ × ℝ)
    (hH : ∀ k, Hop d M.C (k + v) = Hop d M.C k) (hE : ∀ k, E₀ (k + v) = E₀ k) (k : ℝ × ℝ) :
    trgBand M E₀ (k + v) = trgBand M E₀ k := by
  have hs := trgBand_spec M D hD E₀ ψ₀ hψ₀ hiso
  exact congrFun (isTrG_unique M D hD E₀ ψ₀ hiso (isTrG_translate M E₀ v hH hE hs) hs) k

/-- **`tr g` is `2π` periodic in `kₓ`** (main.tex line 102, `H` periodic; line 115). Hypotheses of
`lem_gradient_sup` (lines 100, 103 to 106) and `E₀(k + 2πe_x) = E₀(k)` (true for the paper's sorted
`E_n`; a hypothesis here, see the module docstring). -/
theorem trgBand_periodic_x (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D)
    (hE : ∀ k, E₀ (k + (2 * Real.pi, 0)) = E₀ k) (k : ℝ × ℝ) :
    trgBand M E₀ (k + (2 * Real.pi, 0)) = trgBand M E₀ k :=
  trgBand_translate M D hD E₀ ψ₀ hψ₀ hiso _ (Hop_periodic_x M.C) hE k

/-- **`tr g` is `2π` periodic in `k_y`** (main.tex line 102; line 115). As `trgBand_periodic_x`. -/
theorem trgBand_periodic_y (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D)
    (hE : ∀ k, E₀ (k + (0, 2 * Real.pi)) = E₀ k) (k : ℝ × ℝ) :
    trgBand M E₀ (k + (0, 2 * Real.pi)) = trgBand M E₀ k :=
  trgBand_translate M D hD E₀ ψ₀ hψ₀ hiso _ (Hop_periodic_y M.C) hE k

/-- **Briefed form of (2)**: if `E₀` is `2π` periodic in both variables, `trgBand` is `2π` periodic
in both variables (main.tex line 102; line 115). Hypotheses of `lem_gradient_sup` (lines 100, 103 to
106) and periodicity of `E₀` (an assumption, see the module docstring). -/
theorem trgBand_periodic (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D)
    (hEx : ∀ k, E₀ (k + (2 * Real.pi, 0)) = E₀ k) (hEy : ∀ k, E₀ (k + (0, 2 * Real.pi)) = E₀ k) :
    (∀ k, trgBand M E₀ (k + (2 * Real.pi, 0)) = trgBand M E₀ k) ∧
      ∀ k, trgBand M E₀ (k + (0, 2 * Real.pi)) = trgBand M E₀ k :=
  ⟨trgBand_periodic_x M D hD E₀ ψ₀ hψ₀ hiso hEx, trgBand_periodic_y M D hD E₀ ψ₀ hψ₀ hiso hEy⟩

/-! ## 5. Instances: the rotating model -/

/-- `tr g` of `ψrot` is `1/4` at every `k` (`∂ₓψ ⟂ ψ`, `‖∂ₓψ‖ = 1/2`, `∂ᵧψ = 0`). -/
theorem trg_ψrot (k : ℝ × ℝ) :
    trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1)) = 1 / 4 := by
  have hx : fderiv ℝ ψrot k (1, 0) = ((-Real.sin (k.1 / 2) * (1 / 2) : ℝ) : ℂ) • e 0
      + ((Real.cos (k.1 / 2) * (1 / 2) : ℝ) : ℂ) • e 1 := by
    rw [(ψrot_hasFDerivAt k).fderiv]
    simp
  have hy : fderiv ℝ ψrot k (0, 1) = 0 := by
    rw [(ψrot_hasFDerivAt k).fderiv]
    simp
  have hψ : ψrot k = ((Real.cos (k.1 / 2) : ℝ) : ℂ) • e 0
      + ((Real.sin (k.1 / 2) : ℝ) : ℂ) • e 1 := rfl
  have h0 : ⟪e 0, fderiv ℝ ψrot k (1, 0)⟫_ℂ = ((-Real.sin (k.1 / 2) * (1 / 2) : ℝ) : ℂ) := by
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, e00, e01]
    ring
  have h1 : ⟪e 1, fderiv ℝ ψrot k (1, 0)⟫_ℂ = ((Real.cos (k.1 / 2) * (1 / 2) : ℝ) : ℂ) := by
    rw [hx, inner_add_right, inner_smul_right, inner_smul_right, e10, e11]
    ring
  have hin : ⟪ψrot k, fderiv ℝ ψrot k (1, 0)⟫_ℂ = 0 := by
    rw [hψ, inner_add_left, inner_smul_left, inner_smul_left, h0, h1, Complex.conj_ofReal,
      Complex.conj_ofReal]
    push_cast
    ring
  unfold trg Qp
  rw [hin, hy, zero_smul, sub_zero, inner_zero_right, zero_smul, sub_zero, norm_zero, parseval,
    h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (k.1 / 2)

theorem Mrot_eig' (k : ℝ × ℝ) (v : V2) : Hop 1 Mrot.C k v = Hrot k v := by
  have h : Hop 1 Mrot.C k = Hrot k := Hop_rot k
  rw [h]

/-- **Non-vacuity**: for `Mrot`, `D = 2`, `E₀ = Erot`, `ψ₀ = ψrot` all hypotheses of
`isTrG_unique`, `trgBand_spec`, `band_trg_existsUnique`, `trgBand_eq_field`, `LsqBand_le`,
`LsqBand_le_ratio`, `trgBand_translate` (with `v = (2π, 0)` and `v = (0, 2π)`) and the periodic
forms hold together, and the canonical `tr g` is the constant `1/4`. -/
theorem rot_trgBand :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ (∀ k, ‖ψrot k‖ = 1) ∧
    (∀ k, IsolatedSimple (Hop 1 Mrot.C k) (Erot k) (ψrot k) 2) ∧
    (∀ k, Erot (k + (2 * Real.pi, 0)) = Erot k) ∧ (∀ k, Erot (k + (0, 2 * Real.pi)) = Erot k) ∧
    (∀ k, Hop 1 Mrot.C (k + (2 * Real.pi, 0)) = Hop 1 Mrot.C k) ∧
    (∀ k, Hop 1 Mrot.C (k + (0, 2 * Real.pi)) = Hop 1 Mrot.C k) ∧
    trgBand Mrot Erot = fun _ => 1 / 4 := by
  refine ⟨le_rfl, two_pos, GaugeFree.ψrot_norm, Mrot_isolated, fun _ => rfl, fun _ => rfl,
    Hop_periodic_x Mrot.C, Hop_periodic_y Mrot.C, ?_⟩
  funext k
  rw [trgBand_eq_field Mrot 2 two_pos Erot ψrot GaugeFree.ψrot_norm Mrot_isolated k Erot ψrot rfl
    (ψrot_hasFDerivAt k).differentiableAt (Eventually.of_forall GaugeFree.ψrot_norm)
    (Eventually.of_forall Mrot_eig)]
  exact trg_ψrot k

/-- **`Λ² = 1/4` for `Mrot`, attained at every `k`** (the bound of `LsqBand_le` is `1/2`). The
periodic theorems applied: `trgBand(k + 2πe_x) = trgBand(k)`, same for `e_y`. -/
theorem rot_LsqBand :
    LsqBand Mrot Erot = 1 / 4 ∧ (∀ k, trgBand Mrot Erot k = LsqBand Mrot Erot) ∧
    LsqBand Mrot Erot ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) ∧
    LsqBand Mrot Erot ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / Mrot.W) ^ 2) ∧
    (∀ k, trgBand Mrot Erot (k + (2 * Real.pi, 0)) = trgBand Mrot Erot k) ∧
    (∀ k, trgBand Mrot Erot (k + (0, 2 * Real.pi)) = trgBand Mrot Erot k) := by
  obtain ⟨hN, hD, hψ, hiso, hEx, hEy, -, -, hT⟩ := rot_trgBand
  have hL : LsqBand Mrot Erot = 1 / 4 := by
    unfold LsqBand
    rw [hT]
    exact ciSup_const
  refine ⟨hL, fun k => by rw [hL, hT], (LsqBand_le Mrot 2 hD Erot ψrot hψ hiso).2,
    LsqBand_le_ratio Mrot hN 2 hD Erot ψrot hψ hiso,
    trgBand_periodic_x Mrot 2 hD Erot ψrot hψ hiso hEx,
    trgBand_periodic_y Mrot 2 hD Erot ψrot hψ hiso hEy⟩

/-- `IsTrG` for the other gauge `χrot = e^{ikₓ}ψrot`. -/
theorem χrot_isTrG : IsTrG Mrot Erot (fun k => trg (Qgeo.SimpleNearby.χrot k)
    (fderiv ℝ Qgeo.SimpleNearby.χrot k (1, 0)) (fderiv ℝ Qgeo.SimpleNearby.χrot k (0, 1))) :=
  fun k => ⟨Erot, Qgeo.SimpleNearby.χrot, rfl, differentiableAt_const _,
    Qgeo.SimpleNearby.χrot_diff k, Eventually.of_forall Qgeo.SimpleNearby.χrot_norm,
    Eventually.of_forall fun k' => by
      rw [Mrot_eig']; exact Qgeo.SimpleNearby.χrot_eig k', rfl⟩

open Qgeo.CorollariesClosed in
/-- A second `Band` on `Mrot`, `Erot`, with `tr g` computed in the gauge `χrot`. -/
def rotBand' : Band 2 1 where
  M := Mrot
  D := 2
  hD := two_pos
  E₀ := Erot
  ψ₀ := ψrot
  hψ₀ := GaugeFree.ψrot_norm
  hiso := Mrot_isolated
  TG := fun k => trg (Qgeo.SimpleNearby.χrot k)
    (fderiv ℝ Qgeo.SimpleNearby.χrot k (1, 0)) (fderiv ℝ Qgeo.SimpleNearby.χrot k (0, 1))
  hTG := χrot_isTrG

open Qgeo.CorollariesClosed in
/-- **Non-vacuity of `Band_Lsq_congr`**: `rotBand` (gauge `ψrot`) and `rotBand'` (gauge `χrot`)
have the same model and energy, and both have `Λ² = 1/4` (`CorollariesClosed.rotBand_Lsq` had only
`1/4 ≤ Λ² ≤ 1/2`). -/
theorem rot_Lsq_congr :
    rotBand.M = rotBand'.M ∧ rotBand.E₀ = rotBand'.E₀ ∧ rotBand.Lsq = rotBand'.Lsq ∧
    rotBand.Lsq = 1 / 4 ∧ rotBand'.Lsq = 1 / 4 := by
  have h1 : rotBand.Lsq = 1 / 4 := by
    rw [Band_Lsq_eq]; exact rot_LsqBand.1
  have h2 : rotBand'.Lsq = 1 / 4 := by
    rw [Band_Lsq_eq]; exact rot_LsqBand.1
  exact ⟨rfl, rfl, Band_Lsq_congr _ _ rfl rfl, h1, h2⟩

/-! ## 6. Continuity and the maximum (`Λ² = max_k tr g`, line 121) -/

section Regular

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `trg` is continuous in its three vector arguments. -/
theorem trg_continuous : Continuous (fun p : V × V × V => trg p.1 p.2.1 p.2.2) := by
  have h : (fun p : V × V × V => trg p.1 p.2.1 p.2.2) = fun p =>
      ‖p.2.1 - ⟪p.1, p.2.1⟫_ℂ • p.1‖ ^ 2 + ‖p.2.2 - ⟪p.1, p.2.2⟫_ℂ • p.1‖ ^ 2 := rfl
  rw [h]
  have h1 : Continuous fun p : V × V × V => p.2.1 - ⟪p.1, p.2.1⟫_ℂ • p.1 :=
    continuous_snd.fst.sub ((continuous_fst.inner continuous_snd.fst).smul continuous_fst)
  have h2 : Continuous fun p : V × V × V => p.2.2 - ⟪p.1, p.2.2⟫_ℂ • p.1 :=
    continuous_snd.snd.sub ((continuous_fst.inner continuous_snd.snd).smul continuous_fst)
  exact (h1.norm.pow 2).add (h2.norm.pow 2)

/-- The eigen map `F(k, φ, z) = (H(k)φ − zφ, ⟪ψ₀, φ⟫)` of `EigenField` is `C¹` when `H` is. -/
theorem eigMap_contDiff (H : ℝ × ℝ → V →L[ℂ] V) (hH : ContDiff ℝ 1 H) (ψ₀ : V) :
    ContDiff ℝ 1 (Qgeo.EigenField.eigMap H ψ₀) := by
  set R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have h1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (V × ℂ) => R (H p.1) p.2.1) :=
    (R.contDiff.comp (hH.comp contDiff_fst)).clm_apply contDiff_snd.fst
  have h2 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (V × ℂ) => p.2.2 • p.2.1) :=
    contDiff_snd.snd.smul contDiff_snd.fst
  have h3 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × (V × ℂ) => ⟪ψ₀, p.2.1⟫_ℂ) :=
    contDiff_const.inner ℂ contDiff_snd.fst
  exact (h1.sub h2).prodMk h3

/-- **A `C¹` local unit eigenvector field near a simple eigenvalue** (the regularity the paper's
"`ψ` a local unit eigenvector", line 113, silently carries). `H` of class `C¹` and Hermitian
everywhere, the eigenspace of `H(k₀)` at `E₀` equal to `ℂψ₀`, `‖ψ₀‖ = 1`. Then there are `E`, `ψ`
with `E(k₀) = E₀`, `ψ(k₀) = ψ₀`, and near `k₀`: `ψ` is `C¹` at every point, `Hψ = Eψ`, `‖ψ‖ = 1`.
Proof: Mathlib's `C¹` implicit function theorem (`ContDiffAt.contDiffAt_implicitFunction`) applied to
`EigenField.eigMap`, with the invertibility argument of `EigenField.exists_eigen_field_gauge`. -/
theorem exists_C1_field [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (hC1 : ContDiff ℝ 1 H)
    (hherm : ∀ k, (H k : V →ₗ[ℂ] V).IsSymmetric) (k₀ : ℝ × ℝ) (E₀ : ℝ) (ψ₀ : V)
    (hψ₀ : ‖ψ₀‖ = 1)
    (hsimple : eigenspace (H k₀ : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀}) :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V), E k₀ = E₀ ∧ ψ k₀ = ψ₀ ∧
      (∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 1 ψ k) ∧
      (∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) ∧ (∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have cdf : ContDiffAt ℝ 1 (Qgeo.EigenField.eigMap H ψ₀) (k₀, (ψ₀, (E₀ : ℂ))) :=
    (eigMap_contDiff H hC1 ψ₀).contDiffAt
  have hHs : HasStrictFDerivAt H (fderiv ℝ H k₀) k₀ :=
    hC1.contDiffAt.hasStrictFDerivAt (hC1.differentiable one_ne_zero k₀).hasFDerivAt one_ne_zero
  obtain ⟨f', hf', hform⟩ := Qgeo.EigenField.eigMap_strict H _ k₀ hHs ψ₀ (ψ₀, (E₀ : ℂ))
  have hfd : fderiv ℝ (Qgeo.EigenField.eigMap H ψ₀) (k₀, (ψ₀, (E₀ : ℂ))) = f' :=
    hf'.hasFDerivAt.fderiv
  have hinv : (fderiv ℝ (Qgeo.EigenField.eigMap H ψ₀) (k₀, (ψ₀, (E₀ : ℂ))) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (V × ℂ)).IsInvertible := by
    rw [hfd]
    refine Qgeo.EigenField.isInvertible_of_injective _
      ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hform] at hw
    obtain ⟨hw1, hw2⟩ := Prod.mk_eq_zero.1 hw
    obtain ⟨h1, h2⟩ := Qgeo.EigenField.kernel_trivial (H k₀) (hherm k₀) E₀ ψ₀ hψ₀ hsimple w.1 w.2
      hw1 hw2
    exact Prod.ext h1 h2
  have hg0 : cdf.implicitFunction one_ne_zero hinv k₀ = (ψ₀, (E₀ : ℂ)) :=
    cdf.implicitFunction_apply_self one_ne_zero hinv
  have hgC : ContDiffAt ℝ 1 (cdf.implicitFunction one_ne_zero hinv) k₀ :=
    cdf.contDiffAt_implicitFunction one_ne_zero hinv
  have hgev := cdf.eventually_apply_implicitFunction one_ne_zero hinv
  set g := cdf.implicitFunction one_ne_zero hinv
  have hu : Qgeo.EigenField.eigMap H ψ₀ (k₀, (ψ₀, (E₀ : ℂ))) = (0, 1) := by
    simp only [Qgeo.EigenField.eigMap]
    rw [Qgeo.EigenField.eig_of_span (H k₀) E₀ ψ₀ hsimple, sub_self,
      Qgeo.EigenField.inner_self_one ψ₀ hψ₀]
  have hpair : ∀ᶠ k in 𝓝 k₀, H k (g k).1 = (g k).2 • (g k).1 ∧ ⟪ψ₀, (g k).1⟫_ℂ = 1 := by
    filter_upwards [hgev] with k hk
    rw [hu] at hk
    simp only [Qgeo.EigenField.eigMap, Prod.mk.injEq] at hk
    exact ⟨sub_eq_zero.1 hk.1, hk.2⟩
  have hne : ∀ᶠ k in 𝓝 k₀, (g k).1 ≠ 0 := by
    filter_upwards [hpair] with k hk h0
    have h2 := hk.2
    rw [h0, inner_zero_right] at h2
    exact zero_ne_one h2
  refine ⟨fun k => (g k).2.re, fun k => ‖(g k).1‖⁻¹ • (g k).1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hg0]
  · simp [hg0, hψ₀]
  · filter_upwards [hgC.eventually (by simp), hne] with k hk hk0
    have hφ : ContDiffAt ℝ 1 (fun k => (g k).1) k := hk.fst
    exact ((hφ.norm ℂ hk0).inv (norm_ne_zero_iff.2 hk0)).smul hφ
  · filter_upwards [hpair, hne] with k hk hk0
    show H k (‖(g k).1‖⁻¹ • (g k).1) = (((g k).2.re : ℝ) : ℂ) • (‖(g k).1‖⁻¹ • (g k).1)
    rw [ContinuousLinearMap.map_smul_of_tower,
      Qgeo.EigenField.eig_real (H k) (hherm k) _ _ hk0 hk.1, hk.1, smul_comm]
  · filter_upwards [hne] with k hk
    show ‖‖(g k).1‖⁻¹ • (g k).1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]

/-- **Non-vacuity of `exists_C1_field`**: `H = Hrot` (`C¹`, Hermitian everywhere), `k₀ = 0`,
`E₀ = 1`, `ψ₀ = e₀`; the conclusion follows. -/
theorem C1_field_rot :
    ContDiff ℝ 1 Hrot ∧ (∀ k, (Hrot k : V2 →ₗ[ℂ] V2).IsSymmetric) ∧ ‖e 0‖ = 1 ∧
    eigenspace (Hrot 0 : V2 →ₗ[ℂ] V2) ((1 : ℝ) : ℂ) = Submodule.span ℂ {e 0} ∧
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 1 ψ k) ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψ k) = (E k : ℂ) • ψ k) ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖ψ k‖ = 1) := by
  obtain ⟨-, -, -, hn, hiso⟩ := Qgeo.EigenField.eigen_field_nonvacuous
  exact ⟨Qgeo.EigenField.Hrot_contDiff, Hrot_symm, hn, hiso.1,
    exists_C1_field Hrot Qgeo.EigenField.Hrot_contDiff Hrot_symm 0 1 (e 0) hn hiso.1⟩

end Regular

/-- **`tr g` is continuous at every `k₀`** (main.tex line 115 and line 121). Hypotheses of
`lem_gradient_sup` (lines 100, 103 to 106) and `E₀` continuous: the band energy `E_n(k)` of the paper
(line 102) is continuous; here it is a hypothesis, see the report. Without it the statement is
false: for `N ≥ 3` a pointwise `E₀` may jump between two simple eigenvalues. -/
theorem trgBand_continuousAt (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (hE₀ : Continuous E₀)
    (k₀ : ℝ × ℝ) : ContinuousAt (trgBand M E₀) k₀ := by
  obtain ⟨E, ψ, hE0, hψ0, hC, heig, hunit⟩ := exists_C1_field (Hop d M.C)
    (Qgeo.EigenField.Hop_contDiff d M.C) (Hop_symm M) k₀ (E₀ k₀) (ψ₀ k₀) (hψ₀ k₀) (hiso k₀).1
  have hψc : ContinuousAt ψ k₀ := hC.self_of_nhds.continuousAt
  have hbr := Qgeo.SimpleNearby.branch_unique (Hop d M.C) k₀ (Hop_continuous M).continuousAt
    (Eventually.of_forall (Hop_symm M)) (E₀ k₀) (ψ₀ k₀) D hD (hiso k₀) E ψ hE0 hψ0 hψc heig hunit
    E₀ ψ₀ rfl hE₀.continuousAt
    (Eventually.of_forall fun k => Qgeo.EigenField.eig_of_span _ _ _ (hiso k).1)
    (Eventually.of_forall fun k => ne_zero_of_norm_one (hψ₀ k))
  have heq : (fun k => trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)))
      =ᶠ[𝓝 k₀] trgBand M E₀ := by
    filter_upwards [hbr, hC, heig.eventually_nhds, hunit.eventually_nhds] with k hb hc he hu
    exact (trgBand_eq_field M D hD E₀ ψ₀ hψ₀ hiso k E ψ hb.1.symm
      (hc.differentiableAt one_ne_zero) hu he).symm
  refine ContinuousAt.congr ?_ heq
  have hfd : ContinuousAt (fderiv ℝ ψ) k₀ :=
    (hC.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  exact trg_continuous.continuousAt.comp (f := fun k => (ψ k, fderiv ℝ ψ k (1, 0),
    fderiv ℝ ψ k (0, 1))) (hψc.prodMk ((hfd.clm_apply continuousAt_const).prodMk
      (hfd.clm_apply continuousAt_const)))

/-- **`tr g` is continuous on the torus** (line 115). Hypotheses of `trgBand_continuousAt`. -/
theorem trgBand_continuous (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (hE₀ : Continuous E₀) :
    Continuous (trgBand M E₀) :=
  continuous_iff_continuousAt.2 (trgBand_continuousAt M D hD E₀ ψ₀ hψ₀ hiso hE₀)

/-- **`Λ² = max_k tr g`** (main.tex line 121): the supremum is attained, at a point of
`[0, 2π]²`. Hypotheses of `lem_gradient_sup` (lines 100, 103 to 106), `E₀` continuous and `2π`
periodic in both variables (the paper's `E_n`, line 102; hypotheses here). -/
theorem LsqBand_isMax (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (hE₀ : Continuous E₀)
    (hEx : ∀ k, E₀ (k + (2 * Real.pi, 0)) = E₀ k) (hEy : ∀ k, E₀ (k + (0, 2 * Real.pi)) = E₀ k) :
    ∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand M E₀ k ≤ trgBand M E₀ k₀) ∧ LsqBand M E₀ = trgBand M E₀ k₀ := by
  have hc := trgBand_continuous M D hD E₀ ψ₀ hψ₀ hiso hE₀
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, h2π⟩, ⟨le_rfl, h2π⟩⟩
  obtain ⟨k₀, hk₀, hmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have hred : ∀ k : ℝ × ℝ, ∃ k' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      trgBand M E₀ k = trgBand M E₀ k' := by
    intro k
    have hp1 : Function.Periodic (fun t => trgBand M E₀ (t, k.2)) (2 * Real.pi) := fun t => by
      have h := trgBand_periodic_x M D hD E₀ ψ₀ hψ₀ hiso hEx (t, k.2)
      simpa using h
    obtain ⟨y₁, hy₁, h₁⟩ := hp1.exists_mem_Ico₀ Real.two_pi_pos k.1
    have hp2 : Function.Periodic (fun s => trgBand M E₀ (y₁, s)) (2 * Real.pi) := fun s => by
      have h := trgBand_periodic_y M D hD E₀ ψ₀ hψ₀ hiso hEy (y₁, s)
      simpa using h
    obtain ⟨y₂, hy₂, h₂⟩ := hp2.exists_mem_Ico₀ Real.two_pi_pos k.2
    exact ⟨(y₁, y₂), ⟨Set.Ico_subset_Icc_self hy₁, Set.Ico_subset_Icc_self hy₂⟩, h₁.trans h₂⟩
  have hle : ∀ k, trgBand M E₀ k ≤ trgBand M E₀ k₀ := fun k => by
    obtain ⟨k', hk', h⟩ := hred k
    rw [h]
    exact isMaxOn_iff.1 hmax k' hk'
  refine ⟨k₀, hk₀, hle, ?_⟩
  unfold LsqBand
  refine le_antisymm (ciSup_le hle) (le_ciSup ⟨trgBand M E₀ k₀, ?_⟩ k₀)
  rintro _ ⟨k, rfl⟩
  exact hle k

/-- **Non-vacuity of `trgBand_continuousAt`, `trgBand_continuous`, `LsqBand_isMax`**: for `Mrot`,
`D = 2`, `E₀ = Erot`, `ψ₀ = ψrot` all hypotheses hold together (`Erot` is constant, hence continuous
and periodic); the maximum is `1/4`. -/
theorem rot_isMax :
    Continuous Erot ∧ Continuous (trgBand Mrot Erot) ∧
    ∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand Mrot Erot k ≤ trgBand Mrot Erot k₀) ∧ LsqBand Mrot Erot = trgBand Mrot Erot k₀ ∧
      trgBand Mrot Erot k₀ = 1 / 4 := by
  obtain ⟨hN, hD, hψ, hiso, hEx, hEy, -, -, hT⟩ := rot_trgBand
  have hE : Continuous Erot := continuous_const
  obtain ⟨k₀, hk₀, hle, hL⟩ := LsqBand_isMax Mrot 2 hD Erot ψrot hψ hiso hE hEx hEy
  exact ⟨hE, trgBand_continuous Mrot 2 hD Erot ψrot hψ hiso hE, k₀, hk₀, hle, hL,
    by rw [hT]⟩

end

end Qgeo.BandMetric

#print axioms Qgeo.BandMetric.isTrG_unique
#print axioms Qgeo.BandMetric.trgBand_spec
#print axioms Qgeo.BandMetric.band_trg_existsUnique
#print axioms Qgeo.BandMetric.trgBand_eq_field
#print axioms Qgeo.BandMetric.LsqBand_le
#print axioms Qgeo.BandMetric.LsqBand_le_ratio
#print axioms Qgeo.BandMetric.Band_TG_eq
#print axioms Qgeo.BandMetric.Band_Lsq_eq
#print axioms Qgeo.BandMetric.Band_Lsq_congr
#print axioms Qgeo.BandMetric.Hop_periodic_x
#print axioms Qgeo.BandMetric.Hop_periodic_y
#print axioms Qgeo.BandMetric.trgBand_translate
#print axioms Qgeo.BandMetric.trgBand_periodic_x
#print axioms Qgeo.BandMetric.trgBand_periodic_y
#print axioms Qgeo.BandMetric.trg_ψrot
#print axioms Qgeo.BandMetric.rot_trgBand
#print axioms Qgeo.BandMetric.rot_LsqBand
#print axioms Qgeo.BandMetric.rot_Lsq_congr
#print axioms Qgeo.BandMetric.trg_continuous
#print axioms Qgeo.BandMetric.eigMap_contDiff
#print axioms Qgeo.BandMetric.exists_C1_field
#print axioms Qgeo.BandMetric.trgBand_continuousAt
#print axioms Qgeo.BandMetric.trgBand_continuous
#print axioms Qgeo.BandMetric.LsqBand_isMax
#print axioms Qgeo.BandMetric.rot_isMax
#print axioms Qgeo.BandMetric.trgBand_periodic
#print axioms Qgeo.BandMetric.C1_field_rot
#print axioms Qgeo.BandMetric.exp_shift
#print axioms Qgeo.BandMetric.boxE_add
