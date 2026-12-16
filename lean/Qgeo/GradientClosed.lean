import Qgeo.PaperForm
import Qgeo.EigenField
import Qgeo.GaugeFree

/-!
# Lemma `lem:gradient` in closed form: eigen field constructed, projector form, `D ≤ W`, `Λ²`

Paper: `qgeo/paper/main.tex`. Definitions lines 98 to 121 (model line 100, isolated band and `D`
lines 103 to 105, `W` line 106, `r = D/W ∈ (0, 1]` line 108, `P`, `ψ`, `Q`, `tr g` lines 113 to 115,
`Λ² = max_k tr g` line 121); Lemma `lem:gradient` lines 692 to 697.

This file joins three files that were written separately:
* `PaperForm`: the bundle `RangeDHam N d` (hopping condition line 100, width line 106) and
  `lem_gradient`, which takes a differentiable eigen field as a hypothesis;
* `EigenField`: the field exists at a simple eigenvalue (`lem_gradient_trig_closed`);
* `GaugeFree`: `tr g` equals the projector expression `trgP` (`lem_gradient_trig_proj`).

## Main theorems
* `lem_gradient_closed` (line 693): for `M : RangeDHam N d`, an eigenvalue `E₀` of `H(k)` that is
  simple with unit eigenvector `ψ₀` and at distance `≥ D > 0` from the rest of the spectrum, a local
  differentiable unit eigenvector field through `(E₀, ψ₀)` exists, and every differentiable local
  eigenvector field of `E₀` that is unit at `k` (any gauge) has `tr g(k) ≤ d²W²/(2D²)`.
  `lem_gradient_closed_through` is the corollary for fields through `(E₀, ψ₀)`.
* `lem_gradient_closed_ratio` (line 693, `d²/(2r²)`), for `N ≥ 2`; `0 < W` is derived, not assumed.
* `lem_gradient_proj_closed`, `lem_gradient_proj_closed_ratio`: the same with `½ Σᵢ tr((∂ᵢP)²)`
  (`trgP`) for every local eigenprojector `P` of `E₀` at `k` (`IsBandProj`), and existence of one.
* `gap_le_width`, `W_pos`, `r_mem` (line 108): `D ≤ W`, `0 < W`, `0 < D/W ≤ 1` when `N ≥ 2`.
* `lem_gradient_sup`, `lem_gradient_sup_ratio` (line 693 "Hence `Λ² ≤ d²/(2r²)`", line 121): if at
  every `k` the number `E₀ k` is a simple eigenvalue with gap `≥ D`, then a function `k ↦ tr g(k)`
  given pointwise by local fields exists, and every such function is bounded above with supremum
  `≤ d²W²/(2D²)`. `lem_gradient_sup_proj`: the same for a global projector field `P` that is a local
  eigenprojector at every `k`.

## Instances (all on `PaperForm.Mrot`, `H = cos kₓ σ_z + sin kₓ σ_x`, `d = 1`, `a = −1`, `W = 2`)
* `closed_hyps`, `field_hyps`, `closed_applied`, `closed_through_applied`, `closed_ratio_applied`:
  `k = 0`, `E₀ = 1`, `ψ₀ = e₀`, `D = 2`, field `ψrot`, `Erot`.
* `proj_hyps`/`proj_applied`: `P = GaugeFree.Prot` (there `trgP = 1/4`, `GaugeFree.rot_trgP`).
* `closed_hyps`/`gap_sharp`: `D = 2 = W`, so `D ≤ W` and `r ≤ 1` are attained with equality.
* `Hrot_isolated`: `IsolatedSimple (H(k)) 1 (ψrot k) 2` at every `k` (new here); `sup_hyps`,
  `sup_applied`, `sup_proj_applied` apply the `Λ²` theorems.

## Stays on paper / differences from the printed statements
* `D`: the paper's `D` is the minimum over all `k` of the gaps to the neighbouring bands (line 104);
  here the gap is required only at the point `k` (`IsolatedSimple`, distance from `E₀` to every
  other eigenvalue `≥ D`), which is weaker. In the `Λ²` theorems it is required at every `k`, which
  is the paper's hypothesis (any `D` below the paper's minimum is admissible).
* Band index: the paper's `E_n` is the `n`-th sorted eigenvalue; nothing here uses the index, only
  that `E₀` (or `E₀ k`) is simple with the gap. The theorems are therefore (weakly) stronger.
* `D ≤ W` needs `N ≥ 2`. For `N = 1` there is no other eigenvalue, `IsolatedSimple` holds for every
  `D`, and `D ≤ W` fails (the paper's `D` is then a minimum over no neighbours). The ratio forms
  assume `N ≥ 2` in place of `0 < W`.
* `Λ²`: the paper writes `max_k tr g`; Lean bounds the supremum `⨆ k` (of any pointwise choice of
  local fields, or of `trgP` for a global projector field). That the supremum is attained, and that
  the pointwise value does not depend on the chosen local field away from the gauge freedom of
  `GaugeFree`, are not proved here: two arbitrary local eigen fields of `E₀` need simplicity to
  persist near `k` to span the same line, which `EigenField` does not prove. The bound holds for
  every choice, so it is not needed.
* The global projector field in `lem_gradient_sup_proj` is a hypothesis (the paper's `P(k)` of
  line 113 with its local fields); the paper derives it from isolation, so that theorem is a
  conditional extra. `lem_gradient_sup` is the form of the `Λ²` clause with nothing derived assumed.
* The gradient constant is not claimed sharp (`Mrot`: `tr g = 1/4` against the bound `1/2`).
-/

namespace Qgeo.GradientClosed

open Qgeo.BernsteinMatrix Qgeo.BernsteinFirst Qgeo.GradientFull Qgeo.GradientTrig Qgeo.PaperForm
open Module.End Filter Topology InnerProductSpace
open scoped InnerProductSpace

noncomputable section

variable {N d : ℕ}

/-! ## 1. Helpers -/

/-- An eigenvector of the simple eigenvalue `E₀` may replace `ψ₀` in `IsolatedSimple`. -/
theorem isolated_transfer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {A : V →L[ℂ] V} {E₀ : ℝ} {ψ₀ ψ : V} {D : ℝ}
    (hiso : IsolatedSimple A E₀ ψ₀ D) (hψ : ψ ≠ 0) (heig : A ψ = (E₀ : ℂ) • ψ) :
    IsolatedSimple A E₀ ψ D := by
  refine ⟨?_, hiso.2⟩
  have hmem : ψ ∈ eigenspace (A : V →ₗ[ℂ] V) (E₀ : ℂ) := mem_eigenspace_iff.2 heig
  rw [hiso.1] at hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
  have hc : c ≠ 0 := by
    rintro rfl
    exact hψ (zero_smul ℂ ψ₀)
  rw [hiso.1]
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc) ψ₀).symm

theorem ne_zero_of_norm_one {V : Type*} [NormedAddCommGroup V] {v : V} (h : ‖v‖ = 1) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- `d²W²/(2D²) = d²/(2(D/W)²)`. -/
theorem ratio_eq (d W D : ℝ) (hW : W ≠ 0) (hD : D ≠ 0) :
    d ^ 2 * W ^ 2 / (2 * D ^ 2) = d ^ 2 / (2 * (D / W) ^ 2) := by
  rw [div_pow]
  field_simp

/-- A real eigenvalue of `H(k)` with a unit eigenvector lies in `[a, a + W]` (line 106). -/
theorem eig_in_width (M : RangeDHam N d) (k : ℝ × ℝ) (t : ℝ) (v : EuclideanSpace ℂ (Fin N))
    (hv : ‖v‖ = 1) (h : Hop d M.C k v = (t : ℂ) • v) : M.a ≤ t ∧ t ≤ M.a + M.W := by
  have hf := M.form k.1 k.2 (WithLp.ofLp v)
  have hg : gform (Matrix.of (boxE d M.C k.1 k.2)) (WithLp.ofLp v) = t := by
    rw [← re_inner_toEuclideanCLM]
    change RCLike.re ⟪Hop d M.C k v, v⟫_ℂ = t
    rw [h, inner_smul_left, GaugeFree.inner_self_one hv, mul_one, Complex.conj_ofReal]
    simp
  rw [hg, nsq_ofLp, hv] at hf
  simp only [one_pow, mul_one] at hf
  exact hf

/-! ## 2. Lemma `lem:gradient`, eigen field in the conclusion -/

/-- **Lemma `lem:gradient`** (main.tex lines 692 to 697), first form `tr g ≤ d²W²/(2D²)`, with the
eigen field constructed.
Hypotheses, line by line:
* `M : RangeDHam N d`: the model, line 100 (`c_{−R} = c_R^†`), and the width `W`, line 106;
* `E₀`, `ψ₀`, `‖ψ₀‖ = 1`, `0 < D`, `IsolatedSimple (H(k)) E₀ ψ₀ D`: "for an isolated band"
  (lines 103 to 105) at the point `k`: `E₀` is a simple eigenvalue of `H(k)` with unit eigenvector
  `ψ₀` and every other eigenvalue is at distance `≥ D`.
Conclusion (a): a local unit eigenvector field `ψ` with eigenvalue `E` (line 113, "a local unit
eigenvector"), differentiable at `k`, through `(E₀, ψ₀)`, exists. (b): for every eigenvector field
`ψ` of an eigenvalue function `E` near `k` (`Hψ = Eψ` near `k`), with `E(k) = E₀`, `‖ψ(k)‖ = 1`,
both differentiable at `k`, `tr g(k) = |Q∂ₓψ|² + |Q∂ᵧψ|² ≤ d²W²/(2D²)` (line 115, line 693). The
field in (b) is any gauge; it need not pass through `ψ₀`. Nothing the paper derives is assumed. -/
theorem lem_gradient_closed (M : RangeDHam N d) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) :
    (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ ∧ ψ k = ψ₀ ∧
      DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧
      (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)) ∧
    (∀ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ → ‖ψ k‖ = 1 →
      DifferentiableAt ℝ E k → DifferentiableAt ℝ ψ k →
      (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') →
      trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
        ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E, ψ, hE0, hψk, hEd, hψd, heig, hunit, -⟩ :=
      EigenField.lem_gradient_trig_closed d M.C M.a M.W M.form M.herm k E₀ ψ₀ D hD hψ₀ hiso
    exact ⟨E, ψ, hE0, hψk, hEd, hψd, heig, hunit⟩
  · intro E ψ hEk hψ1 hEd hψd heig
    have hiso' : IsolatedSimple (Hop d M.C k) (E k) (ψ k) D := by
      rw [hEk]
      have h := heig.self_of_nhds
      rw [hEk] at h
      exact isolated_transfer hiso (ne_zero_of_norm_one hψ1) h
    exact lem_gradient M ψ E k D hD hiso' hψ1 hψd hEd heig

/-- **Lemma `lem:gradient`, fields through `(E₀, ψ₀)`** (line 693): the briefed corollary of
`lem_gradient_closed` (b) for fields with `ψ(k) = ψ₀`. Hypotheses `M`, `E₀`, `ψ₀`, `D`,
`IsolatedSimple` as in `lem_gradient_closed` (lines 100, 103 to 106); the field `ψ`, `E` with
`E(k) = E₀`, `ψ(k) = ψ₀`, differentiable at `k`, `Hψ = Eψ` near `k`: "ψ a local unit eigenvector"
(line 113), the object the proof differentiates (line 696). Its existence is part (a) of
`lem_gradient_closed`, so this is not an assumption of something the paper derives. -/
theorem lem_gradient_closed_through (M : RangeDHam N d) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hEk : E k = E₀) (hψk : ψ k = ψ₀)
    (hEd : DifferentiableAt ℝ E k) (hψd : DifferentiableAt ℝ ψ k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) :=
  (lem_gradient_closed M k E₀ ψ₀ D hD hψ₀ hiso).2 E ψ hEk (by rw [hψk]; exact hψ₀) hEd hψd heig

/-! ## 3. `D ≤ W` and `r ∈ (0, 1]` (line 108) -/

/-- **`D ≤ W` for `N ≥ 2`** (main.tex line 108, `r = D/W ≤ 1`, stated there without proof).
Hypotheses: `M` (lines 100, 106); `2 ≤ N`; `E₀` simple with unit eigenvector `ψ₀` and gap `≥ D` at
`k` (lines 103 to 105). Proof: a second eigenvalue `μ ≠ E₀` exists (the eigenspace of `E₀` has
dimension `1 < N`); both lie in `[a, a + W]` and `|μ − E₀| ≥ D`. False for `N = 1` (module
docstring). -/
theorem gap_le_width (M : RangeDHam N d) (hN : 2 ≤ N) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) : D ≤ M.W := by
  have hherm : (Hop d M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Matrix.of (boxE d M.C k.1 k.2))).2
      (M.herm k.1 k.2)
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  have hcard : (Finset.univ.filter
      fun i => ((hherm.eigenvalues hn i : ℝ) : ℂ) = (E₀ : ℂ)).card
      = Module.finrank ℂ
          (eigenspace (Hop d M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))
            (E₀ : ℂ)) :=
    hherm.card_filter_eigenvalues_eq hn (E₀ : ℂ)
  rw [hiso.1, finrank_span_singleton (ne_zero_of_norm_one hψ₀)] at hcard
  obtain ⟨i, hi⟩ : ∃ i, ((hherm.eigenvalues hn i : ℝ) : ℂ) ≠ (E₀ : ℂ) := by
    by_contra hall0
    have hall : ∀ i, ((hherm.eigenvalues hn i : ℝ) : ℂ) = (E₀ : ℂ) :=
      fun i => not_not.1 fun h => hall0 ⟨i, h⟩
    rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin]
      at hcard
    omega
  have hgap : D ≤ ‖((hherm.eigenvalues hn i : ℝ) : ℂ) - (E₀ : ℂ)‖ :=
    hiso.2 _ (hherm.hasEigenvalue_eigenvalues hn i) hi
  have hv1 : ‖hherm.eigenvectorBasis hn i‖ = 1 := (hherm.eigenvectorBasis hn).orthonormal.1 i
  have hμ := eig_in_width M k (hherm.eigenvalues hn i) (hherm.eigenvectorBasis hn i) hv1
    (hherm.apply_eigenvectorBasis hn i)
  have hE := eig_in_width M k E₀ ψ₀ hψ₀ (EigenField.eig_of_span _ E₀ ψ₀ hiso.1)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hgap
  rcases abs_cases (hherm.eigenvalues hn i - E₀) with h | h <;>
    linarith [h.1, hμ.1, hμ.2, hE.1, hE.2]

/-- `0 < W` for `N ≥ 2` and an isolated simple eigenvalue with `D > 0` (line 108). -/
theorem W_pos (M : RangeDHam N d) (hN : 2 ≤ N) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) : 0 < M.W :=
  lt_of_lt_of_le hD (gap_le_width M hN k E₀ ψ₀ D hψ₀ hiso)

/-- **`r = D/W ∈ (0, 1]`** (main.tex line 108), for `N ≥ 2`, `D > 0`, `E₀` simple with gap `≥ D`
at some `k`. -/
theorem r_mem (M : RangeDHam N d) (hN : 2 ≤ N) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) : 0 < D / M.W ∧ D / M.W ≤ 1 := by
  have hW := W_pos M hN k E₀ ψ₀ D hD hψ₀ hiso
  exact ⟨div_pos hD hW, (div_le_one hW).2 (gap_le_width M hN k E₀ ψ₀ D hψ₀ hiso)⟩

/-- **Lemma `lem:gradient`, ratio form** `tr g ≤ d²/(2r²)`, `r = D/W` (line 693), eigen field
constructed. Hypotheses of `lem_gradient_closed` plus `2 ≤ N` (so that `r` is defined: `0 < W` is
derived by `W_pos`, not assumed). -/
theorem lem_gradient_closed_ratio (M : RangeDHam N d) (hN : 2 ≤ N) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) :
    (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ ∧ ψ k = ψ₀ ∧
      DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧
      (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)) ∧
    (∀ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ → ‖ψ k‖ = 1 →
      DifferentiableAt ℝ E k → DifferentiableAt ℝ ψ k →
      (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') →
      trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
        ≤ (d : ℝ) ^ 2 / (2 * (D / M.W) ^ 2)) := by
  obtain ⟨h1, h2⟩ := lem_gradient_closed M k E₀ ψ₀ D hD hψ₀ hiso
  have hW := W_pos M hN k E₀ ψ₀ D hD hψ₀ hiso
  refine ⟨h1, fun E ψ a b c e f => ?_⟩
  rw [← ratio_eq _ _ _ hW.ne' hD.ne']
  exact h2 E ψ a b c e f

/-! ## 4. Projector form -/

/-- `P` is a **local eigenprojector of `E₀` at `k`** (main.tex line 113: "`P(k)` the
eigenprojector of the band, `ψ` a local unit eigenvector"): near `k`, `P = |ψ⟩⟨ψ|` for a field `ψ`
of unit vectors near `k`, eigenvectors of `H` with eigenvalue `E` near `k`, `E(k) = E₀`, both
differentiable at `k`. -/
def IsBandProj (M : RangeDHam N d) (k : ℝ × ℝ) (E₀ : ℝ)
    (P : ℝ × ℝ → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) : Prop :=
  ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ ∧
    DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') ∧
    (∀ᶠ k' in 𝓝 k, P k' = rankOne ℂ (ψ k') (ψ k'))

/-- **Lemma `lem:gradient`, projector form** (main.tex line 693, with `tr g` written through `P`
as in `app_three_band.tex` line 22, `GaugeFree.trg_eq_trgP`).
Hypotheses, line by line: as in `lem_gradient_closed` (`M`: lines 100, 106; `E₀`, `ψ₀`, `D`,
`IsolatedSimple`: lines 103 to 105 at `k`).
Conclusion: (a) a local eigenprojector of `E₀` at `k` exists, with `P(k) = |ψ₀⟩⟨ψ₀|`; (b) for every
local eigenprojector `P` of `E₀` at `k`, `½ Σᵢ tr((∂ᵢP)²)` is real and `≤ d²W²/(2D²)`. No field
appears in (b) beyond the definition of `IsBandProj`. -/
theorem lem_gradient_proj_closed (M : RangeDHam N d) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) :
    (∃ P, IsBandProj M k E₀ P ∧ P k = rankOne ℂ ψ₀ ψ₀) ∧
    (∀ P, IsBandProj M k E₀ P →
      (GaugeFree.trgP P k).im = 0 ∧
        (GaugeFree.trgP P k).re ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨E, ψ, hE0, hψk, hEd, hψd, heig, hunit⟩ :=
      (lem_gradient_closed M k E₀ ψ₀ D hD hψ₀ hiso).1
    refine ⟨fun k' => rankOne ℂ (ψ k') (ψ k'),
      ⟨E, ψ, hE0, hEd, hψd, hunit, heig, Eventually.of_forall fun _ => rfl⟩, ?_⟩
    simp only [hψk]
  · rintro P ⟨E, ψ, hEk, hEd, hψd, hunit, heig, hP⟩
    have hiso' : IsolatedSimple (Hop d M.C k) (E k) (ψ k) D := by
      rw [hEk]
      have h := heig.self_of_nhds
      rw [hEk] at h
      exact isolated_transfer hiso (ne_zero_of_norm_one hunit.self_of_nhds) h
    exact GaugeFree.lem_gradient_trig_proj d M.C M.a M.W M.form M.herm ψ E k D hD hunit hiso'
      hψd hEd heig P hP

/-- **Projector form, ratio** `d²/(2r²)` (line 693), for `N ≥ 2` (`0 < W` derived). -/
theorem lem_gradient_proj_closed_ratio (M : RangeDHam N d) (hN : 2 ≤ N) (k : ℝ × ℝ) (E₀ : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (Hop d M.C k) E₀ ψ₀ D) :
    (∃ P, IsBandProj M k E₀ P ∧ P k = rankOne ℂ ψ₀ ψ₀) ∧
    (∀ P, IsBandProj M k E₀ P →
      (GaugeFree.trgP P k).im = 0 ∧
        (GaugeFree.trgP P k).re ≤ (d : ℝ) ^ 2 / (2 * (D / M.W) ^ 2)) := by
  obtain ⟨h1, h2⟩ := lem_gradient_proj_closed M k E₀ ψ₀ D hD hψ₀ hiso
  have hW := W_pos M hN k E₀ ψ₀ D hD hψ₀ hiso
  refine ⟨h1, fun P hP => ?_⟩
  rw [← ratio_eq _ _ _ hW.ne' hD.ne']
  exact h2 P hP

/-! ## 5. "Hence `Λ² ≤ d²/(2r²)`" (line 693, `Λ²` line 121) -/

/-- `TG` is a **pointwise `tr g` of the band `E₀`**: at every `k`, `TG k = tr g(k)` computed with
some local unit eigenvector field of the eigenvalue function `E` near `k`, `E(k) = E₀ k`, both
differentiable at `k` (lines 113 to 115). -/
def IsTrG (M : RangeDHam N d) (E₀ : ℝ × ℝ → ℝ) (TG : ℝ × ℝ → ℝ) : Prop :=
  ∀ k, ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ k ∧
    DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 k, Hop d M.C k' (ψ k') = (E k' : ℂ) • ψ k') ∧
    TG k = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))

/-- **Lemma `lem:gradient`, "Hence `Λ² ≤ d²W²/(2D²)`"** (main.tex line 693; `Λ² = max_k tr g`,
line 121).
Hypotheses, line by line:
* `M : RangeDHam N d`: lines 100, 106;
* `0 < D`, and for every `k`: `E₀ k` a simple eigenvalue of `H(k)` with unit eigenvector `ψ₀ k`
  and every other eigenvalue at distance `≥ D`: "isolated band" with direct gap `D` (lines 103 to
  105; the paper's `D` is the minimum over `k`, so any smaller positive `D` is admissible).
  `E₀` and `ψ₀` are arbitrary pointwise choices: no continuity in `k` is assumed (a band with
  `C ≠ 0` has no global continuous frame), only the spectral data at each `k` separately.
Conclusion: a pointwise `tr g` function exists (`IsTrG`, fields from `lem_gradient_closed`), and
every pointwise `tr g` function is bounded above with `⨆ k, tr g(k) ≤ d²W²/(2D²)`. The paper's
`max` is the supremum here; attainment is not claimed. -/
theorem lem_gradient_sup (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    (∃ TG, IsTrG M E₀ TG) ∧
    (∀ TG, IsTrG M E₀ TG →
      BddAbove (Set.range TG) ∧ (⨆ k, TG k) ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have h := fun k => (lem_gradient_closed M k (E₀ k) (ψ₀ k) D hD (hψ₀ k) (hiso k)).1
    choose Ef ψf hE hψk hEd hψd heig hunit using h
    exact ⟨fun k => trg (ψf k k) (fderiv ℝ (ψf k) k (1, 0)) (fderiv ℝ (ψf k) k (0, 1)),
      fun k => ⟨Ef k, ψf k, hE k, hEd k, hψd k, hunit k, heig k, rfl⟩⟩
  · intro TG hTG
    have hk : ∀ k, TG k ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) := by
      intro k
      obtain ⟨E, ψ, hEk, hEd, hψd, hunit, heig, hTGk⟩ := hTG k
      rw [hTGk]
      exact (lem_gradient_closed M k (E₀ k) (ψ₀ k) D hD (hψ₀ k) (hiso k)).2 E ψ hEk
        hunit.self_of_nhds hEd hψd heig
    refine ⟨⟨(d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2), ?_⟩, ciSup_le hk⟩
    rintro _ ⟨k, rfl⟩
    exact hk k

/-- **"Hence `Λ² ≤ d²/(2r²)`"** (main.tex line 693), ratio form, for `N ≥ 2` (`0 < W` derived).
Hypotheses as in `lem_gradient_sup` plus `2 ≤ N`. -/
theorem lem_gradient_sup_ratio (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (E₀ : ℝ × ℝ → ℝ) (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) :
    (∃ TG, IsTrG M E₀ TG) ∧
    (∀ TG, IsTrG M E₀ TG →
      BddAbove (Set.range TG) ∧ (⨆ k, TG k) ≤ (d : ℝ) ^ 2 / (2 * (D / M.W) ^ 2)) := by
  obtain ⟨h1, h2⟩ := lem_gradient_sup M D hD E₀ ψ₀ hψ₀ hiso
  have hW := W_pos M hN 0 (E₀ 0) (ψ₀ 0) D hD (hψ₀ 0) (hiso 0)
  refine ⟨h1, fun TG hTG => ?_⟩
  rw [← ratio_eq _ _ _ hW.ne' hD.ne']
  exact h2 TG hTG

/-- **"Hence `Λ² ≤ d²W²/(2D²)`", projector form** (main.tex lines 113, 121, 693). Hypotheses as in
`lem_gradient_sup`, plus a global operator field `P` (the paper's `P(k)`, line 113) that is a local
eigenprojector of `E₀ k` at every `k` (`IsBandProj`, a hypothesis: see the module docstring).
Conclusion: `k ↦ ½ Σᵢ tr((∂ᵢP)²)(k)` is real, bounded above, with supremum `≤ d²W²/(2D²)`. -/
theorem lem_gradient_sup_proj (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D)
    (P : ℝ × ℝ → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hP : ∀ k, IsBandProj M k (E₀ k) P) :
    (∀ k, (GaugeFree.trgP P k).im = 0) ∧
    BddAbove (Set.range fun k => (GaugeFree.trgP P k).re) ∧
    (⨆ k, (GaugeFree.trgP P k).re) ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) := by
  have h := fun k => (lem_gradient_proj_closed M k (E₀ k) (ψ₀ k) D hD (hψ₀ k) (hiso k)).2 P (hP k)
  refine ⟨fun k => (h k).1, ⟨(d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2), ?_⟩,
    ciSup_le fun k => (h k).2⟩
  rintro _ ⟨k, rfl⟩
  exact (h k).2

/-! ## 6. The rotating model at every `k` -/

/-- **`H(k) = cos kₓ σ_z + sin kₓ σ_x` has the simple eigenvalue `1` with eigenvector `ψrot k` and
gap `2` at every `k`** (the files had only `k = 0`). -/
theorem Hrot_isolated (k : ℝ × ℝ) : IsolatedSimple (Hrot k) (Erot k) (ψrot k) 2 := by
  have hk : k.1 = 2 * (k.1 / 2) := by ring
  have hC : Real.cos k.1 = 2 * Real.cos (k.1 / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (k.1 / 2)
    rw [← hk] at h
    exact h
  have hS : Real.sin k.1 = 2 * Real.sin (k.1 / 2) * Real.cos (k.1 / 2) := by
    have h := Real.sin_two_mul (k.1 / 2)
    rw [← hk] at h
    exact h
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ((Real.cos (k.1 / 2) : ℝ) : ℂ) = c := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ((Real.sin (k.1 / 2) : ℝ) : ℂ) = s := ⟨_, rfl⟩
  have hC' : ((Real.cos k.1 : ℝ) : ℂ) = 2 * c ^ 2 - 1 := by
    rw [hC, ← hc]; push_cast; ring
  have hS' : ((Real.sin k.1 : ℝ) : ℂ) = 2 * s * c := by
    rw [hS, ← hc, ← hs]; push_cast; ring
  have hcs : s ^ 2 + c ^ 2 = 1 := by
    rw [← hc, ← hs]; exact_mod_cast Real.sin_sq_add_cos_sq (k.1 / 2)
  have hcs2 : ((Real.cos k.1 : ℝ) : ℂ) ^ 2 + ((Real.sin k.1 : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq k.1
  have hψ : ψrot k = c • e 0 + s • e 1 := by
    rw [← hc, ← hs]; rfl
  constructor
  · ext v
    rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
    change Hrot k v = ((1 : ℝ) : ℂ) • v ↔ _
    rw [Complex.ofReal_one, one_smul]
    constructor
    · intro h
      have h0 := congrArg (fun x => ⟪e 0, x⟫_ℂ) h
      have h1 := congrArg (fun x => ⟪e 1, x⟫_ℂ) h
      simp only [Hrot_apply, inner_add_right, inner_smul_right, inner_e0_Z, inner_e0_X,
        inner_e1_Z, inner_e1_X] at h0 h1
      have ha : ⟪e 0, v⟫_ℂ = (c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ) * c := by
        linear_combination (-1 / 2 : ℂ) * h0 + (⟪e 0, v⟫_ℂ / 2) * hC' + (⟪e 1, v⟫_ℂ / 2) * hS'
      have hb : ⟪e 1, v⟫_ℂ = (c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ) * s := by
        linear_combination (-1 / 2 : ℂ) * h1 + (⟪e 0, v⟫_ℂ / 2) * hS' - (⟪e 1, v⟫_ℂ / 2) * hC'
          - ⟪e 1, v⟫_ℂ * hcs
      refine ⟨c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ, ?_⟩
      rw [hψ]
      conv_rhs => rw [decomp v]
      calc (c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ) • (c • e 0 + s • e 1)
          = ((c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ) * c) • e 0
            + ((c * ⟪e 0, v⟫_ℂ + s * ⟪e 1, v⟫_ℂ) * s) • e 1 := by module
        _ = ⟪e 0, v⟫_ℂ • e 0 + ⟪e 1, v⟫_ℂ • e 1 := by rw [← ha, ← hb]
    · rintro ⟨t, rfl⟩
      rw [map_smul, Hrot_eig]
      simp [Erot]
  · intro μ hμ hne
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    rw [mem_eigenspace_iff] at hv
    change Hrot k v = μ • v at hv
    have h0 := congrArg (fun x => ⟪e 0, x⟫_ℂ) hv
    have h1 := congrArg (fun x => ⟪e 1, x⟫_ℂ) hv
    simp only [Hrot_apply, inner_add_right, inner_smul_right, inner_e0_Z, inner_e0_X,
      inner_e1_Z, inner_e1_X] at h0 h1
    have ha : (μ ^ 2 - 1) * ⟪e 0, v⟫_ℂ = 0 := by
      linear_combination (-(μ + ((Real.cos k.1 : ℝ) : ℂ))) * h0
        - ((Real.sin k.1 : ℝ) : ℂ) * h1 + ⟪e 0, v⟫_ℂ * hcs2
    have hb : (μ ^ 2 - 1) * ⟪e 1, v⟫_ℂ = 0 := by
      linear_combination (-(μ - ((Real.cos k.1 : ℝ) : ℂ))) * h1
        - ((Real.sin k.1 : ℝ) : ℂ) * h0 + ⟪e 1, v⟫_ℂ * hcs2
    have hμ2 : μ ^ 2 - 1 = 0 := by
      by_contra hne2
      apply hv0
      rw [decomp v, (mul_eq_zero.1 ha).resolve_left hne2, (mul_eq_zero.1 hb).resolve_left hne2,
        zero_smul, zero_smul, add_zero]
    have hne' : μ - 1 ≠ 0 := sub_ne_zero.2 (by simpa [Erot] using hne)
    have hμ1 : μ = -1 := by
      have h2 : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ2
      have h3 := (mul_eq_zero.1 h2).resolve_left hne'
      linear_combination h3
    rw [hμ1]
    simp only [Erot, Complex.ofReal_one]
    norm_num

theorem Mrot_isolated (k : ℝ × ℝ) : IsolatedSimple (Hop 1 Mrot.C k) (Erot k) (ψrot k) 2 := by
  have h : Hop 1 Mrot.C k = Hrot k := Hop_rot k
  rw [h]
  exact Hrot_isolated k

theorem Mrot_eig (k : ℝ × ℝ) : Hop 1 Mrot.C k (ψrot k) = (Erot k : ℂ) • ψrot k := by
  have h : Hop 1 Mrot.C k = Hrot k := Hop_rot k
  rw [h]
  exact Hrot_eig k

/-! ## 7. Instances -/

/-- **Non-vacuity of `lem_gradient_closed`, `lem_gradient_proj_closed`, `gap_le_width`, `W_pos`,
`r_mem` and their ratio forms**: `Mrot`, `N = 2`, `k = 0`, `E₀ = 1`, `ψ₀ = e₀`, `D = 2`. All
hypotheses hold together. -/
theorem closed_hyps :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ ‖e 0‖ = 1 ∧ IsolatedSimple (Hop 1 Mrot.C 0) 1 (e 0) 2 := by
  obtain ⟨-, -, -, h1, hiso⟩ := EigenField.trig_closed_nonvacuous
  exact ⟨le_rfl, two_pos, h1, hiso⟩

/-- The field `ψrot`, `Erot` satisfies every hypothesis of part (b) of `lem_gradient_closed` for
this instance (any gauge: here `ψrot 0 = e₀`). -/
theorem field_hyps :
    Erot 0 = 1 ∧ ‖ψrot 0‖ = 1 ∧ DifferentiableAt ℝ Erot 0 ∧ DifferentiableAt ℝ ψrot 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Mrot.C k' (ψrot k') = (Erot k' : ℂ) • ψrot k') := by
  obtain ⟨-, -, -, h1, h3, h4, h5⟩ := gradient_instance
  exact ⟨rfl, h1, h4, h3, h5⟩

/-- `lem_gradient_closed` applied: a field exists, and `tr g(0) ≤ 1²·2²/(2·2²) = 1/2` for
`ψrot` (actual value `1/4`, `GaugeFree.rot_trgP`). -/
theorem closed_applied :
    (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 2)), E 0 = 1 ∧ ψ 0 = e 0 ∧
      DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Mrot.C k' (ψ k') = (E k' : ℂ) • ψ k') ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψ k'‖ = 1)) ∧
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hD, h1, hiso⟩ := closed_hyps
  obtain ⟨hE, hψ, hEd, hψd, heig⟩ := field_hyps
  have h := lem_gradient_closed Mrot 0 1 (e 0) 2 hD h1 hiso
  exact ⟨h.1, h.2 Erot ψrot hE hψ hEd hψd heig⟩

/-- `lem_gradient_closed_through` applied (`ψrot 0 = e₀`). -/
theorem closed_through_applied :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hD, h1, hiso⟩ := closed_hyps
  obtain ⟨hE, -, hEd, hψd, heig⟩ := field_hyps
  exact lem_gradient_closed_through Mrot 0 1 (e 0) 2 hD h1 hiso Erot ψrot hE ψrot_zero hEd hψd heig

/-- `lem_gradient_closed_ratio` applied: `tr g(0) ≤ 1/(2 (2/2)²)`. -/
theorem closed_ratio_applied :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / Mrot.W) ^ 2) := by
  obtain ⟨hN, hD, h1, hiso⟩ := closed_hyps
  obtain ⟨hE, hψ, hEd, hψd, heig⟩ := field_hyps
  exact (lem_gradient_closed_ratio Mrot hN 0 1 (e 0) 2 hD h1 hiso).2 Erot ψrot hE hψ hEd hψd heig

/-- `GaugeFree.Prot = |ψrot⟩⟨ψrot|` is a local eigenprojector of `1` at `0` for `Mrot`. -/
theorem proj_hyps : IsBandProj Mrot 0 1 GaugeFree.Prot := by
  obtain ⟨-, -, h3, -, h5, h6, h7, h8⟩ := GaugeFree.trig_proj_hyps
  exact ⟨Erot, ψrot, rfl, h6, h5, h3, h7, h8⟩

/-- `lem_gradient_proj_closed` and its ratio form applied to `Prot` (value `1/4`,
`GaugeFree.rot_trgP`). -/
theorem proj_applied :
    (GaugeFree.trgP GaugeFree.Prot 0).im = 0 ∧
      (GaugeFree.trgP GaugeFree.Prot 0).re ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) ∧
      (GaugeFree.trgP GaugeFree.Prot 0).re ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / Mrot.W) ^ 2) := by
  obtain ⟨hN, hD, h1, hiso⟩ := closed_hyps
  have h := (lem_gradient_proj_closed Mrot 0 1 (e 0) 2 hD h1 hiso).2 _ proj_hyps
  have h' := (lem_gradient_proj_closed_ratio Mrot hN 0 1 (e 0) 2 hD h1 hiso).2 _ proj_hyps
  exact ⟨h.1, h.2, h'.2⟩

/-- **`D ≤ W` and `r ≤ 1` are sharp**: for `Mrot` at `k = 0`, `D = 2 = W`, so `D/W = 1`. -/
theorem gap_sharp : (2 : ℝ) ≤ Mrot.W ∧ (2 : ℝ) = Mrot.W ∧ 0 < Mrot.W ∧
    (0 < (2 : ℝ) / Mrot.W ∧ (2 : ℝ) / Mrot.W ≤ 1) ∧ (2 : ℝ) / Mrot.W = 1 := by
  obtain ⟨hN, hD, h1, hiso⟩ := closed_hyps
  refine ⟨gap_le_width Mrot hN 0 1 (e 0) 2 h1 hiso, rfl, W_pos Mrot hN 0 1 (e 0) 2 hD h1 hiso,
    r_mem Mrot hN 0 1 (e 0) 2 hD h1 hiso, ?_⟩
  norm_num

/-- **Non-vacuity of the `Λ²` theorems**: for `Mrot`, `E₀ = Erot`, `ψ₀ = ψrot`, `D = 2`, every
hypothesis of `lem_gradient_sup`, `lem_gradient_sup_ratio` and `lem_gradient_sup_proj` holds
(with `P = Prot`), and `k ↦ tr g(ψrot)(k)` is a pointwise `tr g`. -/
theorem sup_hyps :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ (∀ k, ‖ψrot k‖ = 1) ∧
    (∀ k, IsolatedSimple (Hop 1 Mrot.C k) (Erot k) (ψrot k) 2) ∧
    (∀ k, IsBandProj Mrot k (Erot k) GaugeFree.Prot) ∧
    IsTrG Mrot Erot (fun k => trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1))) := by
  refine ⟨le_rfl, two_pos, GaugeFree.ψrot_norm, Mrot_isolated, fun k => ?_, fun k => ?_⟩
  · exact ⟨Erot, ψrot, rfl, differentiableAt_const _, (ψrot_hasFDerivAt k).differentiableAt,
      Eventually.of_forall GaugeFree.ψrot_norm, Eventually.of_forall Mrot_eig,
      Eventually.of_forall fun _ => rfl⟩
  · exact ⟨Erot, ψrot, rfl, differentiableAt_const _, (ψrot_hasFDerivAt k).differentiableAt,
      Eventually.of_forall GaugeFree.ψrot_norm, Eventually.of_forall Mrot_eig, rfl⟩

/-- `lem_gradient_sup` and `lem_gradient_sup_ratio` applied: `⨆ₖ tr g(k) ≤ 1/2` for `Mrot`. -/
theorem sup_applied :
    (⨆ k, trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1)))
        ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) ∧
      (⨆ k, trg (ψrot k) (fderiv ℝ ψrot k (1, 0)) (fderiv ℝ ψrot k (0, 1)))
        ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / Mrot.W) ^ 2) := by
  obtain ⟨hN, hD, hψ, hiso, -, hTG⟩ := sup_hyps
  exact ⟨((lem_gradient_sup Mrot 2 hD Erot ψrot hψ hiso).2 _ hTG).2,
    ((lem_gradient_sup_ratio Mrot hN 2 hD Erot ψrot hψ hiso).2 _ hTG).2⟩

/-- `lem_gradient_sup_proj` applied to `P = Prot`. -/
theorem sup_proj_applied :
    (∀ k, (GaugeFree.trgP GaugeFree.Prot k).im = 0) ∧
    BddAbove (Set.range fun k => (GaugeFree.trgP GaugeFree.Prot k).re) ∧
    (⨆ k, (GaugeFree.trgP GaugeFree.Prot k).re) ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hD, hψ, hiso, hP, -⟩ := sup_hyps
  exact lem_gradient_sup_proj Mrot 2 hD Erot ψrot hψ hiso GaugeFree.Prot hP

end

end Qgeo.GradientClosed

#print axioms Qgeo.GradientClosed.Hrot_isolated
#print axioms Qgeo.GradientClosed.closed_applied
#print axioms Qgeo.GradientClosed.closed_through_applied
#print axioms Qgeo.GradientClosed.closed_ratio_applied
#print axioms Qgeo.GradientClosed.proj_applied
#print axioms Qgeo.GradientClosed.gap_sharp
#print axioms Qgeo.GradientClosed.sup_applied
#print axioms Qgeo.GradientClosed.sup_proj_applied
#print axioms Qgeo.GradientClosed.lem_gradient_closed
#print axioms Qgeo.GradientClosed.lem_gradient_closed_through
#print axioms Qgeo.GradientClosed.lem_gradient_closed_ratio
#print axioms Qgeo.GradientClosed.gap_le_width
#print axioms Qgeo.GradientClosed.W_pos
#print axioms Qgeo.GradientClosed.r_mem
#print axioms Qgeo.GradientClosed.lem_gradient_proj_closed
#print axioms Qgeo.GradientClosed.lem_gradient_proj_closed_ratio
#print axioms Qgeo.GradientClosed.lem_gradient_sup
#print axioms Qgeo.GradientClosed.lem_gradient_sup_ratio
#print axioms Qgeo.GradientClosed.lem_gradient_sup_proj
