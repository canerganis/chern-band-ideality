import Qgeo.EigenField
import Qgeo.GaugeFree

/-!
# A simple eigenvalue stays simple nearby; the band's `tr g` is well defined

Paper: `qgeo/paper/main.tex`, Section `Setting and definitions` (lines 100 to 124): "Band `n` is
isolated if `D = min_k min(E_n − E_{n−1}, E_{n+1} − E_n) > 0`" (lines 102 to 105) and "`P(k)` is the
eigenprojector of the band, `ψ` a local unit eigenvector, `Q = 1 − P`. Then `tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²`"
(lines 113 to 115).

`EigenField.exists_eigen_field` gives, from spectral data at the single point `k₀`, a differentiable
eigenpair `(E, ψ)` near `k₀`. This file proves what that report left open: the eigenvalue stays simple
and gapped near `k₀`, the branch through `(E₀, ψ₀)` is unique, and hence `tr g(k₀)` does not depend on
which local unit eigenvector field is used.

## Results

* `gap_perturb` (the one estimate): if `Aψ₀ = E₀ψ₀`, `‖ψ₀‖ = 1` and `c‖w‖ ≤ ‖(A − E₀)w‖` on `ψ₀^⊥`
  (`c ≥ 0`), then for any operator `B`, real `E`, vector `ψ` and `w ⟂ ψ`,
  `(c − c‖ψ₀ − ψ‖ − ‖B − A‖ − |E − E₀|)‖w‖ ≤ ‖(B − E)w‖`. No Hermiticity at all; at `k₀` the gap
  inequality comes from `GradientFull.gap_of_isolated`, which uses Hermiticity of `H(k₀)`.
* `local_gap`: for a pair `(E, ψ)` continuous at `k₀` through `(E₀, ψ₀)` and every `D' < D`,
  eventually `D'‖w‖ ≤ ‖(H(k) − E(k))w‖` on `ψ(k)^⊥`. Hermitian only at `k₀`.
* `stable_isolated` (briefed (1)): eventually `IsolatedSimple (H k) (E k) (ψ k) D'`, every `D' < D`;
  `stable_simple`, `stable_dist` split it into the two briefed clauses.
* `stable_simple_of_simple`: the simplicity clause from simplicity at `k₀` alone: no gap hypothesis
  and Hermiticity only at `k₀` (Lean check of the remark below).
* `branch_unique` (briefed (2), strengthened): the second pair only needs `E'(k₀) = E₀`, continuity of
  `E'` and `χ ≠ 0` near `k₀` (any phase at `k₀`); `branch_unique_briefed` is the briefed form.
* `trg_unique` (briefed (3), strengthened like (2); `trg_unique_briefed` is the briefed form) and `band_trg_well_defined` (one theorem): there is a number `t` that is
  the `trg` at `k₀` of a differentiable unit eigenvector field (it exists), and of every such field
  whose eigenvalue passes through `E₀`. `band_trg_well_defined_simple`: same with simplicity at `k₀`
  instead of `IsolatedSimple … D` with `D > 0`.
* Non-vacuity (rotating family of `GradientFull`): `rot_hyps`, `rot_second_hyps`, `rot_stable`,
  `rot_branch`, `rot_trg_briefed`, `rot_band_defined`, `rot_simple_of_simple`, `rot_band_value`
  (every admissible field gives `tr g(0) = 1/4`).

## Remarks (what is needed)
* `D > 0`: not needed. In finite dimension a simple eigenvalue has a positive gap
  (`exists_pos_gap`, from finiteness of the spectrum); `stable_simple_of_simple` and
  `band_trg_well_defined_simple` are checked in Lean without it.
* Hermiticity at `k₀`: used (for the gap inequality at `k₀`). `IsolatedSimple` is geometric
  simplicity; Hermiticity at `k₀` is what makes it algebraic. It cannot be dropped entirely (on
  paper, not formalised; both examples are non-Hermitian at and near `k₀`):
  `H(k) = [[0, 1], [−2kₓ², 3kₓ]]` has `IsolatedSimple (H 0) 0 e₀ D` for every `D` (the only
  eigenvalue of `H(0)` is `0`, eigenspace `ℂe₀`), and two real differentiable branches
  `(kₓ, (1, kₓ))`, `(2kₓ, (1, 2kₓ))` (normalised) through `(0, e₀)`, with `trg = 1` and `trg = 4` at
  `0`: (2) and (3) both fail. `[[0, 1], [kₓ², 0]]` (branches `±kₓ`) refutes (2) and the distance
  clause of (1) but not (3) (both branches give `trg = 1`).
* Hermiticity at `k ≠ k₀`: not used for the simplicity clause (`stable_simple_of_simple`); used for the
  distance clause and hence for (2), (3), to get `⟪ψ(k), v⟫ = 0` for eigenvectors `v` of other
  eigenvalues. Whether it is needed there is not shown (on paper: the Bauer and Fike bound plus
  continuity of the roots of the characteristic polynomial suggest it is not).
  `exists_eigen_field` uses it anyway to make `E` real.
* Continuity of `E` is not a hypothesis where it is derived (`E_continuousAt`: `E = ⟪ψ, Hψ⟫`).

## Stays on paper
* No size of the neighbourhood is given (the proof is quantitative: it is where
  `D‖ψ(k) − ψ₀‖ + ‖H(k) − H(k₀)‖ + |E(k) − E₀| < D − D'`, but no radius in terms of `‖∂H‖` is stated).
* The link with the paper's ordered eigenvalues `E_n(k)`: with the paper's global `D` the band is
  simple at every `k` by definition; that the branch here is `E_n` near `k₀` is not stated.
-/

namespace Qgeo.SimpleNearby

open Qgeo.BernsteinMatrix Qgeo.GradientFull Module.End Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem inner_one {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ha]; simp

/-! ## 1. The perturbation estimate -/

/-- **The gap moves with the eigenpair.** If `A ψ₀ = E₀ψ₀`, `‖ψ₀‖ = 1` and `c‖w‖ ≤ ‖(A − E₀)w‖` on
`ψ₀^⊥` with `c ≥ 0`, then for any operator `B`, real `E`, vector `ψ` and `w ⟂ ψ`:
`(c − c‖ψ₀ − ψ‖ − (‖B − A‖ + |E − E₀|))‖w‖ ≤ ‖(B − E)w‖`. -/
theorem gap_perturb (A B : V →L[ℂ] V) (E₀ E : ℝ) (ψ₀ ψ : V) (c : ℝ) (hc : 0 ≤ c)
    (hψ₀ : ‖ψ₀‖ = 1) (hAψ : A ψ₀ = (E₀ : ℂ) • ψ₀)
    (hgap : ∀ w : V, ⟪ψ₀, w⟫_ℂ = 0 → c * ‖w‖ ≤ ‖A w - (E₀ : ℂ) • w‖)
    (w : V) (hw : ⟪ψ, w⟫_ℂ = 0) :
    (c - c * ‖ψ₀ - ψ‖ - (‖B - A‖ + ‖E - E₀‖)) * ‖w‖ ≤ ‖B w - (E : ℂ) • w‖ := by
  set a := ⟪ψ₀, w⟫_ℂ with ha
  set u := w - a • ψ₀ with hu
  have hu0 : ⟪ψ₀, u⟫_ℂ = 0 := by
    rw [hu, inner_sub_right, inner_smul_right, inner_one hψ₀, mul_one, sub_self]
  have h1 := hgap u hu0
  have hAu : A u - (E₀ : ℂ) • u = A w - (E₀ : ℂ) • w := by
    rw [hu, map_sub, map_smul, hAψ, smul_sub, smul_comm (E₀ : ℂ) a ψ₀]
    abel
  have hsplit : A w - (E₀ : ℂ) • w
      = (B w - (E : ℂ) • w) - ((B - A) w - ((E - E₀ : ℝ) : ℂ) • w) := by
    rw [ContinuousLinearMap.sub_apply, Complex.ofReal_sub, sub_smul]
    abel
  have hR : ‖(B - A) w - ((E - E₀ : ℝ) : ℂ) • w‖ ≤ (‖B - A‖ + ‖E - E₀‖) * ‖w‖ := by
    calc ‖(B - A) w - ((E - E₀ : ℝ) : ℂ) • w‖
        ≤ ‖(B - A) w‖ + ‖((E - E₀ : ℝ) : ℂ) • w‖ := norm_sub_le _ _
      _ ≤ ‖B - A‖ * ‖w‖ + ‖E - E₀‖ * ‖w‖ := by
          refine add_le_add ((B - A).le_opNorm w) (le_of_eq ?_)
          rw [norm_smul, Complex.norm_real]
      _ = (‖B - A‖ + ‖E - E₀‖) * ‖w‖ := by ring
  have ha_le : ‖a‖ ≤ ‖ψ₀ - ψ‖ * ‖w‖ := by
    have hae : a = ⟪ψ₀ - ψ, w⟫_ℂ := by rw [inner_sub_left, hw, sub_zero]
    rw [hae]
    exact norm_inner_le_norm _ _
  have hu_ge : ‖w‖ - ‖a‖ ≤ ‖u‖ := by
    have hle : ‖w‖ ≤ ‖u‖ + ‖a • ψ₀‖ := by
      calc ‖w‖ = ‖u + a • ψ₀‖ := by rw [hu, sub_add_cancel]
        _ ≤ ‖u‖ + ‖a • ψ₀‖ := norm_add_le _ _
    rw [norm_smul, hψ₀, mul_one] at hle
    linarith
  have h2 : ‖A w - (E₀ : ℂ) • w‖ ≤ ‖B w - (E : ℂ) • w‖ + (‖B - A‖ + ‖E - E₀‖) * ‖w‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 : c * (‖w‖ - ‖a‖) ≤ c * ‖u‖ := mul_le_mul_of_nonneg_left hu_ge hc
  have h4 : c * ‖a‖ ≤ c * (‖ψ₀ - ψ‖ * ‖w‖) := mul_le_mul_of_nonneg_left ha_le hc
  rw [hAu] at h1
  nlinarith [h1, h2, h3, h4]

/-! ## 2. From a gap inequality on `ψ^⊥` to `IsolatedSimple` -/

/-- A gap inequality on `ψ^⊥` with `c > 0` forces the eigenspace to be `ℂψ`. No Hermiticity. -/
theorem simple_of_gap (B : V →L[ℂ] V) (E : ℝ) (ψ : V) (hψ : ‖ψ‖ = 1)
    (heig : B ψ = (E : ℂ) • ψ) (c : ℝ) (hc : 0 < c)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → c * ‖w‖ ≤ ‖B w - (E : ℂ) • w‖) :
    eigenspace (B : V →ₗ[ℂ] V) (E : ℂ) = Submodule.span ℂ {ψ} := by
  ext v
  rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
  change B v = (E : ℂ) • v ↔ _
  constructor
  · intro hv
    set w := v - ⟪ψ, v⟫_ℂ • ψ with hw
    have hw0 : ⟪ψ, w⟫_ℂ = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_one hψ, mul_one, sub_self]
    have hBw : B w - (E : ℂ) • w = 0 := by
      rw [hw, map_sub, map_smul, hv, heig, smul_sub, smul_comm (E : ℂ) (⟪ψ, v⟫_ℂ) ψ, sub_self]
    have h := hgap w hw0
    rw [hBw, norm_zero] at h
    have hle : ‖w‖ ≤ 0 := by
      by_contra hcon
      have := mul_pos hc (not_le.1 hcon)
      linarith
    have hw00 : w = 0 := norm_eq_zero.1 (le_antisymm hle (norm_nonneg w))
    rw [hw, sub_eq_zero] at hw00
    exact ⟨⟪ψ, v⟫_ℂ, hw00.symm⟩
  · rintro ⟨a, rfl⟩
    rw [map_smul, heig, smul_comm]

/-- A gap inequality on `ψ^⊥` bounds the distance from `E` of every other eigenvalue, when `B` is
Hermitian (eigenvectors of other eigenvalues are then orthogonal to `ψ`). -/
theorem dist_of_gap (B : V →L[ℂ] V) (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (E : ℝ) (ψ : V)
    (heig : B ψ = (E : ℂ) • ψ) (c : ℝ)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → c * ‖w‖ ≤ ‖B w - (E : ℂ) • w‖)
    (μ : ℂ) (v : V) (hv : B v = μ • v) (hv0 : v ≠ 0) (hμ : μ ≠ (E : ℂ)) :
    c ≤ ‖μ - (E : ℂ)‖ := by
  have horth : ⟪ψ, v⟫_ℂ = 0 := by
    have h1 : ⟪B ψ, v⟫_ℂ = ⟪ψ, B v⟫_ℂ := hB ψ v
    rw [heig, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : (μ - (E : ℂ)) * ⟪ψ, v⟫_ℂ = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hμ)
  have h := hgap v horth
  rw [hv, ← sub_smul, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hv0)

theorem isolated_of_gap (B : V →L[ℂ] V) (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (E : ℝ) (ψ : V)
    (hψ : ‖ψ‖ = 1) (heig : B ψ = (E : ℂ) • ψ) (c : ℝ) (hc : 0 < c)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → c * ‖w‖ ≤ ‖B w - (E : ℂ) • w‖)
    (D' : ℝ) (hD' : D' ≤ c) : IsolatedSimple B E ψ D' := by
  refine ⟨simple_of_gap B E ψ hψ heig c hc hgap, fun μ hμ hne => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv' := hasEigenvector_iff.1 hv
  exact hD'.trans (dist_of_gap B hB E ψ heig c hgap μ v (mem_eigenspace_iff.1 hv'.1) hv'.2 hne)

/-! ## 3. Stability near `k₀` -/

/-- **Local gap.** `H` continuous at `k₀`, `H(k₀)` Hermitian with `IsolatedSimple (H k₀) E₀ ψ₀ D`,
`D > 0`, `‖ψ₀‖ = 1`, and `(E, ψ)` continuous at `k₀` with `E(k₀) = E₀`, `ψ(k₀) = ψ₀`. Then for every
`D' < D`, for `k` near `k₀`: `D'‖w‖ ≤ ‖(H(k) − E(k))w‖` for all `w ⟂ ψ(k)`. The eigen equation and
Hermiticity away from `k₀` are not used. -/
theorem local_gap [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm0 : (H k₀ : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (hψ₀ : ‖ψ₀‖ = 1)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hEc : ContinuousAt E k₀) (hψc : ContinuousAt ψ k₀) (D' : ℝ) (hD' : D' < D) :
    ∀ᶠ k in 𝓝 k₀, ∀ w : V, ⟪ψ k, w⟫_ℂ = 0 → D' * ‖w‖ ≤ ‖H k w - (E k : ℂ) • w‖ := by
  have hlim : Tendsto (fun k => D * ‖ψ₀ - ψ k‖ + (‖H k - H k₀‖ + ‖E k - E₀‖)) (𝓝 k₀)
      (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := ψ₀)).sub hψc).norm.const_mul D).add
      (((hcont.sub (tendsto_const_nhds (x := H k₀))).norm).add
        ((hEc.sub (tendsto_const_nhds (x := E₀))).norm))
    simpa [hψ0, hE0] using h
  filter_upwards [hlim.eventually (eventually_lt_nhds (sub_pos.2 hD'))] with k hk w hw
  have h := gap_perturb (H k₀) (H k) E₀ (E k) ψ₀ (ψ k) D hD.le hψ₀
    (Qgeo.EigenField.eig_of_span (H k₀) E₀ ψ₀ hiso.1)
    (gap_of_isolated (H k₀) hherm0 E₀ ψ₀ D hiso) w hw
  have hm : D' * ‖w‖
      ≤ (D - D * ‖ψ₀ - ψ k‖ - (‖H k - H k₀‖ + ‖E k - E₀‖)) * ‖w‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
  linarith

/-- **(1) Stability of simplicity and of the gap** (main.tex lines 102 to 105 and 113: the
eigenprojector of the band near `k₀` is the projector on a simple eigenvalue). `H` continuous at
`k₀`, Hermitian near `k₀`; `IsolatedSimple (H k₀) E₀ ψ₀ D` with `D > 0`; `(E, ψ)` continuous at `k₀`,
through `(E₀, ψ₀)`, `H(k)ψ(k) = E(k)ψ(k)` and `‖ψ(k)‖ = 1` near `k₀`. Then for every `D' < D`, for
`k` near `k₀`: the eigenspace of `H(k)` at `E(k)` is `ℂψ(k)` and every other eigenvalue is at distance
`≥ D'` from `E(k)`. No uniform gap is assumed. Stays on paper: the size of the neighbourhood. -/
theorem stable_isolated [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hEc : ContinuousAt E k₀) (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (D' : ℝ) (hD' : D' < D) :
    ∀ᶠ k in 𝓝 k₀, IsolatedSimple (H k) (E k) (ψ k) D' := by
  have hψ₀ : ‖ψ₀‖ = 1 := by rw [← hψ0]; exact hunit.self_of_nhds
  have hpos : 0 < max D' (D / 2) := lt_of_lt_of_le (half_pos hD) (le_max_right _ _)
  have hlt : max D' (D / 2) < D := max_lt hD' (by linarith)
  filter_upwards [local_gap H k₀ hcont hherm.self_of_nhds E₀ ψ₀ D hD hiso hψ₀ E ψ hE0 hψ0 hEc hψc
    _ hlt, hherm, heig, hunit] with k hg hh he hu
  exact isolated_of_gap (H k) hh (E k) (ψ k) hu he _ hpos hg D' (le_max_left _ _)

/-- (1), first clause in the briefed form: near `k₀` the eigenspace of `H(k)` at `E(k)` is
`span{ψ(k)}`. -/
theorem stable_simple [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hEc : ContinuousAt E k₀) (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) :
    ∀ᶠ k in 𝓝 k₀, eigenspace (H k : V →ₗ[ℂ] V) (E k : ℂ) = Submodule.span ℂ {ψ k} :=
  (stable_isolated H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hEc hψc heig hunit (D / 2)
    (by linarith)).mono fun _ h => h.1

/-- (1), second clause in the briefed form: for every `D' < D`, near `k₀` every eigenvalue of `H(k)`
other than `E(k)` is at distance `≥ D'` from `E(k)`. -/
theorem stable_dist [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hEc : ContinuousAt E k₀) (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (D' : ℝ) (hD' : D' < D) :
    ∀ᶠ k in 𝓝 k₀, ∀ μ : ℂ, HasEigenvalue (H k : V →ₗ[ℂ] V) μ → μ ≠ (E k : ℂ) →
      D' ≤ ‖μ - (E k : ℂ)‖ :=
  (stable_isolated H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hEc hψc heig hunit D'
    hD').mono fun _ h => h.2

/-! ## 4. `D > 0` is not needed: a simple eigenvalue has a positive gap -/

/-- In finite dimension a simple eigenvalue is isolated: some `D > 0` works. No Hermiticity. -/
theorem exists_pos_gap [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (E : ℝ) (ψ : V)
    (hs : eigenspace (A : V →ₗ[ℂ] V) (E : ℂ) = Submodule.span ℂ {ψ}) :
    ∃ D : ℝ, 0 < D ∧ IsolatedSimple A E ψ D := by
  set s : Set ℂ := {μ | HasEigenvalue (A : V →ₗ[ℂ] V) μ ∧ μ ≠ (E : ℂ)}
  have hfin : s.Finite := (finite_hasEigenvalue (A : V →ₗ[ℂ] V)).subset fun μ hμ => hμ.1
  rcases s.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, hs, fun μ hμ hμE => ?_⟩
    have hmem : μ ∈ s := ⟨hμ, hμE⟩
    rw [h0] at hmem
    exact hmem.elim
  · obtain ⟨μ₀, hμ₀, hmin⟩ := Set.exists_min_image s (fun μ => ‖μ - (E : ℂ)‖) hfin hne
    exact ⟨‖μ₀ - (E : ℂ)‖, norm_pos_iff.2 (sub_ne_zero.2 hμ₀.2), hs,
      fun μ hμ hμE => hmin μ ⟨hμ, hμE⟩⟩

/-- `E = ⟪ψ, Hψ⟫` for a unit eigenvector field, so `E` is continuous where `H` and `ψ` are. -/
theorem E_continuousAt (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ) (hcont : ContinuousAt H k₀)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) :
    ContinuousAt E k₀ := by
  have h : (fun k => ⟪ψ k, H k (ψ k)⟫_ℂ) =ᶠ[𝓝 k₀] fun k => ((E k : ℝ) : ℂ) := by
    filter_upwards [heig, hunit] with k h1 h2
    rw [h1, inner_smul_right, inner_one h2, mul_one]
  have hc : ContinuousAt (fun k => ((E k : ℝ) : ℂ)) k₀ :=
    (hψc.inner (hcont.clm_apply hψc)).congr h
  have h2 := Complex.continuous_re.continuousAt.comp hc
  simpa [Function.comp_def] using h2

/-- **Simplicity stays, from simplicity alone** (Lean check of the remark): `H` continuous at `k₀`,
`H(k₀)` Hermitian (only at `k₀`), the eigenspace of `H(k₀)` at `E₀` is `ℂψ₀`; `(E, ψ)` through
`(E₀, ψ₀)`, `ψ` continuous at `k₀`, eigenpair and unit near `k₀`. Then near `k₀` the eigenspace of
`H(k)` at `E(k)` is `ℂψ(k)`. No gap hypothesis, no Hermiticity at `k ≠ k₀`. -/
theorem stable_simple_of_simple [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm0 : (H k₀ : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V)
    (hsimple : eigenspace (H k₀ : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀})
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) :
    ∀ᶠ k in 𝓝 k₀, eigenspace (H k : V →ₗ[ℂ] V) (E k : ℂ) = Submodule.span ℂ {ψ k} := by
  obtain ⟨D, hD, hiso⟩ := exists_pos_gap (H k₀) E₀ ψ₀ hsimple
  have hψ₀ : ‖ψ₀‖ = 1 := by rw [← hψ0]; exact hunit.self_of_nhds
  have hEc := E_continuousAt H k₀ hcont E ψ hψc heig hunit
  filter_upwards [local_gap H k₀ hcont hherm0 E₀ ψ₀ D hD hiso hψ₀ E ψ hE0 hψ0 hEc hψc (D / 2)
    (by linarith), heig, hunit] with k hg he hu
  exact simple_of_gap (H k) (E k) (ψ k) hu he (D / 2) (half_pos hD) hg

/-! ## 5. Uniqueness of the branch -/

/-- **(2) Uniqueness of the branch, strengthened.** Hypotheses of (1) on `(E, ψ)` (continuity of `E`
is derived). A second pair `(E', χ)` needs only `E'(k₀) = E₀`, `E'` continuous at `k₀`,
`H(k)χ(k) = E'(k)χ(k)` and `χ(k) ≠ 0` near `k₀` (any phase, any norm, no regularity of `χ`). Then near
`k₀`: `E' = E` and `χ(k) ∈ ℂψ(k)`. -/
theorem branch_unique [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V) (hE'0 : E' k₀ = E₀) (hE'c : ContinuousAt E' k₀)
    (heig' : ∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) (hne' : ∀ᶠ k in 𝓝 k₀, χ k ≠ 0) :
    ∀ᶠ k in 𝓝 k₀, E' k = E k ∧ ∃ u : ℂ, χ k = u • ψ k := by
  have hEc := E_continuousAt H k₀ hcont E ψ hψc heig hunit
  have hiso' := stable_isolated H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hEc hψc heig hunit
    (D / 2) (by linarith)
  have hlim : Tendsto (fun k => ‖E' k - E k‖) (𝓝 k₀) (𝓝 0) := by
    have h := ((hE'c.sub hEc).norm).tendsto
    simpa [hE0, hE'0] using h
  filter_upwards [hiso', heig', hne', hlim.eventually (eventually_lt_nhds (half_pos hD))]
    with k hi he hn hl
  have hEq : E' k = E k := by
    by_contra hne
    have hμ : HasEigenvalue (H k : V →ₗ[ℂ] V) (E' k : ℂ) :=
      hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 he, hn⟩)
    have h1 := hi.2 _ hμ (by exact_mod_cast hne)
    rw [← Complex.ofReal_sub, Complex.norm_real] at h1
    linarith
  refine ⟨hEq, ?_⟩
  have hmem : χ k ∈ eigenspace (H k : V →ₗ[ℂ] V) (E k : ℂ) := by
    rw [mem_eigenspace_iff, ← hEq]
    exact he
  rw [hi.1, Submodule.mem_span_singleton] at hmem
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, hu.symm⟩

/-- **(2), briefed form**: two continuous unit eigenpairs through the same `(E₀, ψ₀)` have the same
eigenvalue near `k₀` and span the same line near `k₀`. -/
theorem branch_unique_briefed [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (_hEc : ContinuousAt E k₀) (hψc : ContinuousAt ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V) (hE'0 : E' k₀ = E₀) (_hχ0 : χ k₀ = ψ₀)
    (hE'c : ContinuousAt E' k₀) (_hχc : ContinuousAt χ k₀)
    (heig' : ∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) (hunit' : ∀ᶠ k in 𝓝 k₀, ‖χ k‖ = 1) :
    (∀ᶠ k in 𝓝 k₀, E' k = E k) ∧ ∀ᶠ k in 𝓝 k₀, ∃ u : ℂ, χ k = u • ψ k := by
  have h := branch_unique H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hψc heig hunit E' χ hE'0
    hE'c heig' (hunit'.mono fun k hk h0 => by rw [h0, norm_zero] at hk; exact zero_ne_one hk)
  exact ⟨h.mono fun _ hk => hk.1, h.mono fun _ hk => hk.2⟩

/-! ## 6. The band's `tr g` at `k₀` is well defined -/

/-- **(3) Two differentiable unit eigenvector fields give the same `tr g` at `k₀`** (main.tex
line 115: `tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²` with "`ψ` a local unit eigenvector"). `(E, ψ)` through
`(E₀, ψ₀)`; the second field `χ` only needs its eigenvalue `E'` to pass through `E₀` (any phase at
`k₀`). -/
theorem trg_unique [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hψd : DifferentiableAt ℝ ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V) (hE'0 : E' k₀ = E₀) (hχd : DifferentiableAt ℝ χ k₀)
    (heig' : ∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) (hunit' : ∀ᶠ k in 𝓝 k₀, ‖χ k‖ = 1) :
    trg (χ k₀) (fderiv ℝ χ k₀ (1, 0)) (fderiv ℝ χ k₀ (0, 1))
      = trg (ψ k₀) (fderiv ℝ ψ k₀ (1, 0)) (fderiv ℝ ψ k₀ (0, 1)) := by
  have hE'c := E_continuousAt H k₀ hcont E' χ hχd.continuousAt heig' hunit'
  have h := branch_unique H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hψd.continuousAt heig hunit
    E' χ hE'0 hE'c heig' (hunit'.mono fun k hk h0 => by rw [h0, norm_zero] at hk; exact zero_ne_one hk)
  exact GaugeFree.trg_same_line ψ χ k₀ hψd hχd hunit hunit' (h.mono fun _ hk => hk.2)

/-- **(3), briefed form**: two differentiable unit eigenvector fields through the same `(E₀, ψ₀)`
give the same `trg` at `k₀`. -/
theorem trg_unique_briefed [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hcont : ContinuousAt H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V) (hE0 : E k₀ = E₀) (hψ0 : ψ k₀ = ψ₀)
    (hψd : DifferentiableAt ℝ ψ k₀)
    (heig : ∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) (hunit : ∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1)
    (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V) (hE'0 : E' k₀ = E₀) (_hχ0 : χ k₀ = ψ₀)
    (hχd : DifferentiableAt ℝ χ k₀)
    (heig' : ∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) (hunit' : ∀ᶠ k in 𝓝 k₀, ‖χ k‖ = 1) :
    trg (χ k₀) (fderiv ℝ χ k₀ (1, 0)) (fderiv ℝ χ k₀ (0, 1))
      = trg (ψ k₀) (fderiv ℝ ψ k₀ (1, 0)) (fderiv ℝ ψ k₀ (0, 1)) :=
  trg_unique H k₀ hcont hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hψd heig hunit E' χ hE'0 hχd heig' hunit'

/-- **The number `tr g(k₀)` of the band is well defined** (main.tex lines 113 to 115). `H` of class
`C¹` at `k₀`, Hermitian near `k₀`, `IsolatedSimple (H k₀) E₀ ψ₀ D` with `D > 0`, `‖ψ₀‖ = 1`. Then there
is `t` such that (a) some unit eigenvector field through `(E₀, ψ₀)`, with eigenvalue differentiable at
`k₀`, is differentiable at `k₀` and has `trg = t` at `k₀` (existence, `exists_eigen_field`), and
(b) every unit eigenvector field differentiable at `k₀` whose eigenvalue passes through `E₀` has
`trg = t` at `k₀`. Stays on paper: identification of this branch with the paper's ordered `E_n`. -/
theorem band_trg_well_defined [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hC1 : ContDiffAt ℝ 1 H k₀) (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hD : 0 < D) (hψ₀ : ‖ψ₀‖ = 1)
    (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D) :
    ∃ t : ℝ,
      (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V), E k₀ = E₀ ∧ ψ k₀ = ψ₀ ∧
        DifferentiableAt ℝ E k₀ ∧ DifferentiableAt ℝ ψ k₀ ∧
        (∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) ∧ (∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) ∧
        trg (ψ k₀) (fderiv ℝ ψ k₀ (1, 0)) (fderiv ℝ ψ k₀ (0, 1)) = t) ∧
      ∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V), E' k₀ = E₀ → DifferentiableAt ℝ χ k₀ →
        (∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) → (∀ᶠ k in 𝓝 k₀, ‖χ k‖ = 1) →
        trg (χ k₀) (fderiv ℝ χ k₀ (1, 0)) (fderiv ℝ χ k₀ (0, 1)) = t := by
  obtain ⟨E, ψ, hE0, hψ0, -, hEd, hψd, heig, hunit⟩ :=
    Qgeo.EigenField.exists_eigen_field H k₀ hC1 hherm E₀ ψ₀ D hψ₀ hiso
  refine ⟨trg (ψ k₀) (fderiv ℝ ψ k₀ (1, 0)) (fderiv ℝ ψ k₀ (0, 1)),
    ⟨E, ψ, hE0, hψ0, hEd, hψd, heig, hunit, rfl⟩, fun E' χ hE'0 hχd heig' hunit' => ?_⟩
  exact trg_unique H k₀ hC1.continuousAt hherm E₀ ψ₀ D hD hiso E ψ hE0 hψ0 hψd heig hunit E' χ
    hE'0 hχd heig' hunit'

/-- **Same, from simplicity alone**: the gap hypothesis `IsolatedSimple … D`, `D > 0` is replaced by
"the eigenspace of `H(k₀)` at `E₀` is `ℂψ₀`" (a positive gap then exists, `exists_pos_gap`). -/
theorem band_trg_well_defined_simple [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V)
    (k₀ : ℝ × ℝ) (hC1 : ContDiffAt ℝ 1 H k₀)
    (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (hψ₀ : ‖ψ₀‖ = 1)
    (hsimple : eigenspace (H k₀ : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀}) :
    ∃ t : ℝ,
      (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V), E k₀ = E₀ ∧ ψ k₀ = ψ₀ ∧
        DifferentiableAt ℝ E k₀ ∧ DifferentiableAt ℝ ψ k₀ ∧
        (∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) ∧ (∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) ∧
        trg (ψ k₀) (fderiv ℝ ψ k₀ (1, 0)) (fderiv ℝ ψ k₀ (0, 1)) = t) ∧
      ∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V), E' k₀ = E₀ → DifferentiableAt ℝ χ k₀ →
        (∀ᶠ k in 𝓝 k₀, H k (χ k) = (E' k : ℂ) • χ k) → (∀ᶠ k in 𝓝 k₀, ‖χ k‖ = 1) →
        trg (χ k₀) (fderiv ℝ χ k₀ (1, 0)) (fderiv ℝ χ k₀ (0, 1)) = t := by
  obtain ⟨D, hD, hiso⟩ := exists_pos_gap (H k₀) E₀ ψ₀ hsimple
  exact band_trg_well_defined H k₀ hC1 hherm E₀ ψ₀ D hD hψ₀ hiso

/-! ## 7. Non-vacuity: the rotating family -/

/-- A second eigenvector field of the rotating family: `χ(k) = e^{ikₓ} ψrot(k)`. -/
def χrot (k : ℝ × ℝ) : V2 := Complex.exp ((k.1 : ℂ) * Complex.I) • ψrot k

theorem χrot_diff (k : ℝ × ℝ) : DifferentiableAt ℝ χrot k := by
  have hc : DifferentiableAt ℝ (fun k : ℝ × ℝ => Complex.exp ((k.1 : ℂ) * Complex.I)) k :=
    ((Complex.ofRealCLM.differentiableAt.comp k differentiableAt_fst).mul_const Complex.I).cexp
  exact hc.smul (ψrot_hasFDerivAt k).differentiableAt

theorem χrot_norm (k : ℝ × ℝ) : ‖χrot k‖ = 1 := by
  rw [χrot, norm_smul, Complex.norm_exp_ofReal_mul_I, GaugeFree.ψrot_norm, one_mul]

theorem χrot_eig (k : ℝ × ℝ) : Hrot k (χrot k) = ((Erot k : ℝ) : ℂ) • χrot k := by
  rw [χrot, map_smul, Hrot_eig, smul_comm]

theorem χrot_zero : χrot 0 = e 0 := by
  simp [χrot, ψrot_zero]

/-- **All hypotheses of `stable_isolated`, `local_gap`, `trg_unique`, `band_trg_well_defined` on the
first pair hold together** for `H = Hrot`, `(E, ψ) = (Erot, ψrot)`, `k₀ = 0`, `E₀ = 1`, `ψ₀ = e₀`,
`D = 2` (the family is not constant). -/
theorem rot_hyps :
    Hrot 0 ≠ Hrot (Real.pi, 0) ∧ ContDiffAt ℝ 1 Hrot 0 ∧ ContinuousAt Hrot 0 ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), (Hrot k : V2 →ₗ[ℂ] V2).IsSymmetric) ∧
    (Hrot 0 : V2 →ₗ[ℂ] V2).IsSymmetric ∧ (0 : ℝ) < 2 ∧ ‖e 0‖ = 1 ∧
    IsolatedSimple (Hrot 0) 1 (e 0) 2 ∧ Erot 0 = 1 ∧ ψrot 0 = e 0 ∧
    ContinuousAt Erot 0 ∧ ContinuousAt ψrot 0 ∧ DifferentiableAt ℝ ψrot 0 ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψrot k) = (Erot k : ℂ) • ψrot k) ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖ψrot k‖ = 1) := by
  obtain ⟨hne, hC1, hherm, hn, hiso⟩ := Qgeo.EigenField.eigen_field_nonvacuous
  have hd : DifferentiableAt ℝ ψrot 0 := (ψrot_hasFDerivAt 0).differentiableAt
  exact ⟨hne, hC1, hC1.continuousAt, hherm, hherm.self_of_nhds, two_pos, hn, hiso, rfl, ψrot_zero,
    (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)).continuousAt, hd.continuousAt, hd,
    Eventually.of_forall Hrot_eig, Eventually.of_forall GaugeFree.ψrot_norm⟩

/-- **The second pair `(Erot, χrot)` satisfies all hypotheses of `branch_unique_briefed` and
`trg_unique`**, and differs from `ψrot` away from `kₓ ∈ 2πℤ`. -/
theorem rot_second_hyps :
    Erot 0 = 1 ∧ χrot 0 = e 0 ∧ ContinuousAt Erot 0 ∧ ContinuousAt χrot 0 ∧
    DifferentiableAt ℝ χrot 0 ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (χrot k) = (Erot k : ℂ) • χrot k) ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖χrot k‖ = 1) ∧ (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), χrot k ≠ 0) := by
  refine ⟨rfl, χrot_zero, (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ)).continuousAt,
    (χrot_diff 0).continuousAt, χrot_diff 0, Eventually.of_forall χrot_eig,
    Eventually.of_forall χrot_norm, Eventually.of_forall fun k h0 => ?_⟩
  have h := χrot_norm k
  rw [h0, norm_zero] at h
  exact zero_ne_one h

/-- The conclusion of (1) for the rotating family. -/
theorem rot_stable (D' : ℝ) (hD' : D' < 2) :
    ∀ᶠ k in 𝓝 (0 : ℝ × ℝ), IsolatedSimple (Hrot k) (Erot k) (ψrot k) D' := by
  obtain ⟨-, -, hc, hherm, -, h2, -, hiso, hE, hψ, hEc, hψc, -, heig, hunit⟩ := rot_hyps
  exact stable_isolated Hrot 0 hc hherm 1 (e 0) 2 h2 hiso Erot ψrot hE hψ hEc hψc heig hunit D' hD'

/-- The conclusion of (2) for the rotating family. -/
theorem rot_branch :
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Erot k = Erot k) ∧
      ∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ∃ u : ℂ, χrot k = u • ψrot k := by
  obtain ⟨-, -, hc, hherm, -, h2, -, hiso, hE, hψ, hEc, hψc, -, heig, hunit⟩ := rot_hyps
  obtain ⟨hE', hχ, hE'c, hχc, -, heig', hunit', -⟩ := rot_second_hyps
  exact branch_unique_briefed Hrot 0 hc hherm 1 (e 0) 2 h2 hiso Erot ψrot hE hψ hEc hψc heig hunit
    Erot χrot hE' hχ hE'c hχc heig' hunit'

/-- **(3) for the rotating family, with the value**: every unit eigenvector field of `Hrot`,
differentiable at `0`, whose eigenvalue passes through `1`, has `tr g(0) = 1/4` (the value of
`GaugeFree.rot_trgP`; main.tex line 124 gives `|∇n|²/4 = 1/4`). In particular `χrot` does. -/
theorem rot_band_value :
    (∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V2), E' 0 = 1 → DifferentiableAt ℝ χ 0 →
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (χ k) = (E' k : ℂ) • χ k) →
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖χ k‖ = 1) →
      trg (χ 0) (fderiv ℝ χ 0 (1, 0)) (fderiv ℝ χ 0 (0, 1)) = 1 / 4) ∧
    trg (χrot 0) (fderiv ℝ χrot 0 (1, 0)) (fderiv ℝ χrot 0 (0, 1)) = 1 / 4 := by
  obtain ⟨-, -, hc, hherm, -, h2, -, hiso, hE, hψ, -, -, hψd, heig, hunit⟩ := rot_hyps
  have hall : ∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V2), E' 0 = 1 → DifferentiableAt ℝ χ 0 →
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (χ k) = (E' k : ℂ) • χ k) →
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖χ k‖ = 1) →
      trg (χ 0) (fderiv ℝ χ 0 (1, 0)) (fderiv ℝ χ 0 (0, 1)) = 1 / 4 := by
    intro E' χ hE' hχd heig' hunit'
    rw [trg_unique Hrot 0 hc hherm 1 (e 0) 2 h2 hiso Erot ψrot hE hψ hψd heig hunit E' χ hE' hχd
      heig' hunit']
    exact GaugeFree.rot_trgP.2
  exact ⟨hall, hall Erot χrot rfl (χrot_diff 0) (Eventually.of_forall χrot_eig)
    (Eventually.of_forall χrot_norm)⟩

/-- `trg_unique_briefed` applied to the rotating family, `ψrot` against `χrot`. -/
theorem rot_trg_briefed :
    trg (χrot 0) (fderiv ℝ χrot 0 (1, 0)) (fderiv ℝ χrot 0 (0, 1))
      = trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) := by
  obtain ⟨-, -, hc, hherm, -, h2, -, hiso, hE, hψ, -, -, hψd, heig, hunit⟩ := rot_hyps
  obtain ⟨hE', hχ, -, -, hχd, heig', hunit', -⟩ := rot_second_hyps
  exact trg_unique_briefed Hrot 0 hc hherm 1 (e 0) 2 h2 hiso Erot ψrot hE hψ hψd heig hunit Erot
    χrot hE' hχ hχd heig' hunit'

/-- `band_trg_well_defined_simple` and `band_trg_well_defined` applied to the rotating family. -/
theorem rot_band_defined :
    (∃ t : ℝ,
      (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧
        DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψ k) = (E k : ℂ) • ψ k) ∧
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖ψ k‖ = 1) ∧
        trg (ψ 0) (fderiv ℝ ψ 0 (1, 0)) (fderiv ℝ ψ 0 (0, 1)) = t) ∧
      ∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V2), E' 0 = 1 → DifferentiableAt ℝ χ 0 →
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (χ k) = (E' k : ℂ) • χ k) →
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖χ k‖ = 1) →
        trg (χ 0) (fderiv ℝ χ 0 (1, 0)) (fderiv ℝ χ 0 (0, 1)) = t) ∧
    (∃ t : ℝ,
      (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧
        DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψ k) = (E k : ℂ) • ψ k) ∧
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖ψ k‖ = 1) ∧
        trg (ψ 0) (fderiv ℝ ψ 0 (1, 0)) (fderiv ℝ ψ 0 (0, 1)) = t) ∧
      ∀ (E' : ℝ × ℝ → ℝ) (χ : ℝ × ℝ → V2), E' 0 = 1 → DifferentiableAt ℝ χ 0 →
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (χ k) = (E' k : ℂ) • χ k) →
        (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖χ k‖ = 1) →
        trg (χ 0) (fderiv ℝ χ 0 (1, 0)) (fderiv ℝ χ 0 (0, 1)) = t) := by
  obtain ⟨-, hC1, -, hherm, -, h2, hn, hiso, -⟩ := rot_hyps
  exact ⟨band_trg_well_defined_simple Hrot 0 hC1 hherm 1 (e 0) hn hiso.1,
    band_trg_well_defined Hrot 0 hC1 hherm 1 (e 0) 2 h2 hn hiso⟩

/-- `stable_simple_of_simple` applied to the rotating family (Hermiticity used only at `0`). -/
theorem rot_simple_of_simple :
    ∀ᶠ k in 𝓝 (0 : ℝ × ℝ),
      eigenspace (Hrot k : V2 →ₗ[ℂ] V2) (Erot k : ℂ) = Submodule.span ℂ {ψrot k} := by
  obtain ⟨-, -, hc, -, hherm0, -, -, hiso, hE, hψ, -, hψc, -, heig, hunit⟩ := rot_hyps
  exact stable_simple_of_simple Hrot 0 hc hherm0 1 (e 0) hiso.1 Erot ψrot hE hψ hψc heig hunit

end

end Qgeo.SimpleNearby

#print axioms Qgeo.SimpleNearby.simple_of_gap
#print axioms Qgeo.SimpleNearby.dist_of_gap
#print axioms Qgeo.SimpleNearby.isolated_of_gap
#print axioms Qgeo.SimpleNearby.E_continuousAt
#print axioms Qgeo.SimpleNearby.exists_pos_gap
#print axioms Qgeo.SimpleNearby.rot_hyps
#print axioms Qgeo.SimpleNearby.rot_second_hyps
#print axioms Qgeo.SimpleNearby.rot_stable
#print axioms Qgeo.SimpleNearby.rot_branch
#print axioms Qgeo.SimpleNearby.rot_band_value
#print axioms Qgeo.SimpleNearby.rot_trg_briefed
#print axioms Qgeo.SimpleNearby.rot_band_defined
#print axioms Qgeo.SimpleNearby.rot_simple_of_simple
#print axioms Qgeo.SimpleNearby.gap_perturb
#print axioms Qgeo.SimpleNearby.local_gap
#print axioms Qgeo.SimpleNearby.stable_isolated
#print axioms Qgeo.SimpleNearby.stable_simple
#print axioms Qgeo.SimpleNearby.stable_dist
#print axioms Qgeo.SimpleNearby.stable_simple_of_simple
#print axioms Qgeo.SimpleNearby.branch_unique
#print axioms Qgeo.SimpleNearby.branch_unique_briefed
#print axioms Qgeo.SimpleNearby.trg_unique
#print axioms Qgeo.SimpleNearby.trg_unique_briefed
#print axioms Qgeo.SimpleNearby.band_trg_well_defined
#print axioms Qgeo.SimpleNearby.band_trg_well_defined_simple
