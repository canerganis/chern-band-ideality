import Qgeo.BernsteinMatrix

/-!
# Lemma `lem:gradient` from spectral data and differentiability

Paper: `qgeo/paper/main.tex`, Lemma `lem:gradient` (lines 692 to 697).

`BernsteinMatrix.trace_g_le_bernstein` proves the lemma pointwise from three hypotheses:
(i) the gap inequality `D‖w‖ ≤ ‖(H − E)w‖` on `ψ^⊥`, (ii) the differentiated eigen equation,
(iii) the first order bound `‖∂ᵢH‖ ≤ dW/2`. Here (i) and (ii) are derived.

## Results

* `IsolatedSimple A E ψ D`: the spectral notion of an isolated band at one `k`. The eigenspace of
  `A` at `E` is the line `ℂψ` (so `E` is a simple eigenvalue with eigenvector `ψ`), and every other
  eigenvalue `μ` of `A` has `|μ − E| ≥ D`.
* `gap_of_isolated` (derives (i)): `A` Hermitian on a finite dimensional space and
  `IsolatedSimple A E ψ D` imply `D‖w‖ ≤ ‖(A − E)w‖` for `w ⟂ ψ` (spectral theorem, Parseval).
* `diff_eigen` (derives (ii)): if `k ↦ H(k)`, `k ↦ E(k)`, `k ↦ ψ(k)` are differentiable at `k`
  and `H(k')ψ(k') = E(k')ψ(k')` near `k`, then for every direction `v`,
  `(∂ᵥH)ψ + H∂ᵥψ = (∂ᵥE)ψ + E∂ᵥψ` at `k`.
* `gradient_family`: `D‖Q∂ᵥψ‖ ≤ ‖(∂ᵥH)ψ‖` at `k`, every direction `v`.
* `lem_gradient_family` (Lemma `lem:gradient`, main.tex line 693): `tr g ≤ d²W²/(2D²)` at `k`,
  with hypotheses only spectral isolation at `k`, differentiability at `k`, and (iii).
* `rot_nonvacuous`: all hypotheses of `lem_gradient_family` hold together for the non constant
  family `H(k) = cos kₓ σ_z + sin kₓ σ_x` on `ℂ²`, `ψ(k) = (cos(kₓ/2), sin(kₓ/2))`, `E = 1`,
  `D = 2`, `d = 1`, `W = 2`, at `k = 0`.
* `rot_sharp`: for the same family at `k = 0`, `D‖Q∂ₓψ‖ = ‖(∂ₓH)ψ‖ = 1`, so the bound of
  `gradient_family` (the paper's `|Q∂ᵢψ| ≤ ‖∂ᵢH‖/D`) is attained.
* `simple_needed`: without simplicity the gap inequality (i) is false: `A = 0` on `ℂ²`, `E = 0`,
  `ψ = e₀` satisfies "every eigenvalue other than `E` is at distance `≥ D`" for every `D`, yet
  `D‖e₁‖ > ‖(A − E)e₁‖ = 0` for `D > 0`.

## Stays on paper
* (iii) `‖∂ᵢH‖ ≤ dW/2`: a hypothesis here (being proved elsewhere).
* That the eigenvector field of an isolated band can be chosen differentiable near `k`
  (locally, up to a phase): a hypothesis here, as in the paper's proof.
-/

namespace Qgeo.GradientFull

open Qgeo.BernsteinMatrix Module.End Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## 1. Isolated simple eigenvalue and the gap inequality -/

/-- **Isolated simple eigenvalue with direct gap `D`**, a statement about the spectrum of `A`:
the eigenspace of `A` at `E` is exactly the line spanned by `ψ` (so `E` is an eigenvalue, it is
simple, and `ψ` is its eigenvector when `ψ ≠ 0`), and every eigenvalue `μ ≠ E` of `A` satisfies
`D ≤ |μ − E|`. -/
def IsolatedSimple (A : V →L[ℂ] V) (E : ℝ) (ψ : V) (D : ℝ) : Prop :=
  eigenspace (A : V →ₗ[ℂ] V) (E : ℂ) = Submodule.span ℂ {ψ} ∧
    ∀ μ : ℂ, HasEigenvalue (A : V →ₗ[ℂ] V) μ → μ ≠ (E : ℂ) → D ≤ ‖μ - (E : ℂ)‖

/-- **(i) from the spectrum, distance clause only**: for Hermitian `A` on a finite dimensional
space, if every eigenvalue `μ ≠ E` satisfies `D ≤ |μ − E|`, then `D‖w‖ ≤ ‖(A − E)w‖` for every
`w` orthogonal to the whole eigenspace of `E`. No simplicity is used here. Proof: expand `w` in an
orthonormal eigenbasis of `A`; coefficients on eigenvectors with eigenvalue `E` vanish, the others
are multiplied by `|λᵢ − E| ≥ D` (Parseval). -/
theorem gap_of_dist [FiniteDimensional ℂ V] (A : V →L[ℂ] V)
    (hA : (A : V →ₗ[ℂ] V).IsSymmetric) (E : ℝ) (D : ℝ)
    (hdist : ∀ μ : ℂ, HasEigenvalue (A : V →ₗ[ℂ] V) μ → μ ≠ (E : ℂ) → D ≤ ‖μ - (E : ℂ)‖)
    (w : V) (hw : ∀ u ∈ eigenspace (A : V →ₗ[ℂ] V) (E : ℂ), ⟪u, w⟫_ℂ = 0) :
    D * ‖w‖ ≤ ‖A w - (E : ℂ) • w‖ := by
  rcases le_or_gt D 0 with hD | hD
  · exact (mul_nonpos_of_nonpos_of_nonneg hD (norm_nonneg w)).trans (norm_nonneg _)
  set b := hA.eigenvectorBasis (n := Module.finrank ℂ V) rfl with hb
  set lam := hA.eigenvalues (n := Module.finrank ℂ V) rfl with hlam
  have hc : ∀ i, ⟪b i, A w - (E : ℂ) • w⟫_ℂ = ((lam i : ℂ) - E) * ⟪b i, w⟫_ℂ := by
    intro i
    rw [inner_sub_right, inner_smul_right]
    have h1 : ⟪b i, A w⟫_ℂ = ⟪A (b i), w⟫_ℂ := (hA (b i) w).symm
    have he : A (b i) = ((lam i : ℝ) : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
    rw [h1, he, inner_smul_left, Complex.conj_ofReal]
    ring
  have hterm : ∀ i, D ^ 2 * ‖⟪b i, w⟫_ℂ‖ ^ 2 ≤ ‖⟪b i, A w - (E : ℂ) • w⟫_ℂ‖ ^ 2 := by
    intro i
    rw [hc i, norm_mul, mul_pow]
    by_cases hli : ((lam i : ℝ) : ℂ) = (E : ℂ)
    · have hmem : b i ∈ eigenspace (A : V →ₗ[ℂ] V) (E : ℂ) := by
        rw [mem_eigenspace_iff, ← hli]
        exact hA.apply_eigenvectorBasis rfl i
      have h0 : ⟪b i, w⟫_ℂ = 0 := hw _ hmem
      simp [h0]
    · have hev : HasEigenvalue (A : V →ₗ[ℂ] V) ((lam i : ℝ) : ℂ) :=
        hA.hasEigenvalue_eigenvalues rfl i
      have h1 := hdist _ hev hli
      have h2 : D ^ 2 ≤ ‖((lam i : ℝ) : ℂ) - (E : ℂ)‖ ^ 2 := pow_le_pow_left₀ hD.le h1 2
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hsum : D ^ 2 * ‖w‖ ^ 2 ≤ ‖A w - (E : ℂ) • w‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right w, ← b.sum_sq_norm_inner_right (A w - (E : ℂ) • w),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have h3 : (D * ‖w‖) ^ 2 ≤ ‖A w - (E : ℂ) • w‖ ^ 2 := by rw [mul_pow]; exact hsum
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h3

/-- **(i) from the spectrum** (main.tex line 696, "on the range of `Q`, `H − E_n` is invertible
with inverse of norm at most `1/D`"): for Hermitian `A` on a finite dimensional space with an
isolated simple eigenvalue `E` (eigenvector `ψ`, gap `D`), `D‖w‖ ≤ ‖(A − E)w‖` for all `w ⟂ ψ`.
Simplicity enters only here, to identify `ψ^⊥` (the range of `Q`) with the orthogonal complement
of the whole eigenspace of `E`. -/
theorem gap_of_isolated [FiniteDimensional ℂ V] (A : V →L[ℂ] V)
    (hA : (A : V →ₗ[ℂ] V).IsSymmetric) (E : ℝ) (ψ : V) (D : ℝ)
    (hiso : IsolatedSimple A E ψ D) :
    ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → D * ‖w‖ ≤ ‖A w - (E : ℂ) • w‖ := by
  intro w hw
  refine gap_of_dist A hA E D hiso.2 w fun u hu => ?_
  rw [hiso.1, Submodule.mem_span_singleton] at hu
  obtain ⟨a, rfl⟩ := hu
  rw [inner_smul_left, hw, mul_zero]

/-! ## 2. The differentiated eigen equation from differentiability -/

/-- **(ii) from differentiability** (main.tex line 696, "Differentiate `(H − E_n)ψ = 0`"):
if `H`, `E`, `ψ` are differentiable at `k` and `H(k')ψ(k') = E(k')ψ(k')` for `k'` near `k`, then
`(∂ᵥH)ψ + H∂ᵥψ = (∂ᵥE)ψ + E∂ᵥψ` at `k` for every direction `v`. -/
theorem diff_eigen (H : ℝ × ℝ → V →L[ℂ] V) (ψ : ℝ × ℝ → V) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ)
    (hHd : DifferentiableAt ℝ H k) (hψd : DifferentiableAt ℝ ψ k)
    (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, H k' (ψ k') = (E k' : ℂ) • ψ k') (v : ℝ × ℝ) :
    fderiv ℝ H k v (ψ k) + H k (fderiv ℝ ψ k v)
      = ((fderiv ℝ E k v : ℝ) : ℂ) • ψ k + (E k : ℂ) • fderiv ℝ ψ k v := by
  set R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ with hR
  have hRH : HasFDerivAt (fun k' => R (H k')) (R.comp (fderiv ℝ H k)) k :=
    R.hasFDerivAt.comp k hHd.hasFDerivAt
  have hL := hRH.clm_apply hψd.hasFDerivAt
  have hS : HasFDerivAt (fun k' => E k' • ψ k')
      (E k • fderiv ℝ ψ k + (fderiv ℝ E k).smulRight (ψ k)) k :=
    hEd.hasFDerivAt.smul hψd.hasFDerivAt
  have hL' : HasFDerivAt (fun k' => E k' • ψ k')
      ((R (H k)).comp (fderiv ℝ ψ k) + (R.comp (fderiv ℝ H k)).flip (ψ k)) k := by
    refine hL.congr_of_eventuallyEq (heig.mono fun k' h => ?_)
    simp only [hR, ContinuousLinearMap.coe_restrict_scalarsL',
      ContinuousLinearMap.coe_restrictScalars']
    rw [h, Complex.coe_smul]
  have huniq := congrArg (fun L => L v) (hL'.unique hS)
  simp only [hR, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply] at huniq
  rw [Complex.coe_smul, Complex.coe_smul, add_comm]
  rw [add_comm (E k • _)] at huniq
  exact huniq

/-! ## 3. Lemma `lem:gradient` for a family -/

/-- **`|Q∂ᵥψ| ≤ ‖(∂ᵥH)ψ‖/D`** (main.tex line 696) for a differentiable family at a point where
the band is isolated and simple, every direction `v`. Also returns Hellmann–Feynman. -/
theorem gradient_family [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (ψ : ℝ × ℝ → V)
    (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ)
    (hherm : (H k : V →ₗ[ℂ] V).IsSymmetric) (hψ1 : ‖ψ k‖ = 1)
    (hiso : IsolatedSimple (H k) (E k) (ψ k) D)
    (hHd : DifferentiableAt ℝ H k) (hψd : DifferentiableAt ℝ ψ k)
    (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, H k' (ψ k') = (E k' : ℂ) • ψ k') (v : ℝ × ℝ) :
    ((fderiv ℝ E k v : ℝ) : ℂ) = ⟪ψ k, fderiv ℝ H k v (ψ k)⟫_ℂ ∧
      D * ‖Qp (ψ k) (fderiv ℝ ψ k v)‖ ≤ ‖fderiv ℝ H k v (ψ k)‖ := by
  have h := gradient_core (H k) (fderiv ℝ H k v) (fun a b => hherm a b) (ψ k)
    (fderiv ℝ ψ k v) (E k) ((fderiv ℝ E k v : ℝ) : ℂ) hψ1 heig.self_of_nhds
    (diff_eigen H ψ E k hHd hψd hEd heig v) D
    (gap_of_isolated (H k) hherm (E k) (ψ k) D hiso)
  exact ⟨h.1, h.2.2⟩

/-- **Lemma `lem:gradient`** (main.tex line 693) at a point `k` of a family: `tr g ≤ d²W²/(2D²)`,
where `tr g = ‖Q∂ₓψ‖² + ‖Q∂ᵧψ‖²`. Hypotheses: `H(k)` Hermitian with an isolated simple eigenvalue
`E(k)` of gap `D > 0` and unit eigenvector `ψ(k)` (spectral data at `k` only); `H`, `E`, `ψ`
differentiable at `k` with `H ψ = E ψ` near `k`; and the first order Bernstein bound (iii)
`‖∂ᵢH(k)‖ ≤ dW/2`, which stays a hypothesis. -/
theorem lem_gradient_family [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (ψ : ℝ × ℝ → V)
    (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hherm : (H k : V →ₗ[ℂ] V).IsSymmetric) (hψ1 : ‖ψ k‖ = 1)
    (hiso : IsolatedSimple (H k) (E k) (ψ k) D)
    (hHd : DifferentiableAt ℝ H k) (hψd : DifferentiableAt ℝ ψ k)
    (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, H k' (ψ k') = (E k' : ℂ) • ψ k')
    (d W : ℝ) (hBx : ‖fderiv ℝ H k (1, 0)‖ ≤ d * W / 2)
    (hBy : ‖fderiv ℝ H k (0, 1)‖ ≤ d * W / 2) :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤ d ^ 2 * W ^ 2 / (2 * D ^ 2) :=
  trace_g_le_bernstein (H k) (fderiv ℝ H k (1, 0)) (fderiv ℝ H k (0, 1)) (fun a b => hherm a b)
    (ψ k) _ _ (E k) _ _ hψ1 heig.self_of_nhds
    (diff_eigen H ψ E k hHd hψd hEd heig (1, 0)) (diff_eigen H ψ E k hHd hψd hEd heig (0, 1))
    D hD (gap_of_isolated (H k) hherm (E k) (ψ k) D hiso) d W hBx hBy

/-! ## 4. The rotating two level family: non-vacuity and sharpness -/

/-- `ℂ²` with its standard inner product. -/
abbrev V2 := EuclideanSpace ℂ (Fin 2)

/-- Standard basis vectors. -/
def e (i : Fin 2) : V2 := EuclideanSpace.basisFun (Fin 2) ℂ i

theorem e_inner (i j : Fin 2) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal i j

@[simp] theorem e00 : ⟪e 0, e 0⟫_ℂ = 1 := by rw [e_inner]; simp
@[simp] theorem e01 : ⟪e 0, e 1⟫_ℂ = 0 := by rw [e_inner]; simp
@[simp] theorem e10 : ⟪e 1, e 0⟫_ℂ = 0 := by rw [e_inner]; simp
@[simp] theorem e11 : ⟪e 1, e 1⟫_ℂ = 1 := by rw [e_inner]; simp

@[simp] theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 i

/-- Every `v` is `⟨e₀,v⟩e₀ + ⟨e₁,v⟩e₁`. -/
theorem decomp (v : V2) : v = ⟪e 0, v⟫_ℂ • e 0 + ⟪e 1, v⟫_ℂ • e 1 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' v
  rw [Fin.sum_univ_two] at h
  exact h.symm

/-- `‖v‖² = |⟨e₀,v⟩|² + |⟨e₁,v⟩|²`. -/
theorem parseval (v : V2) : ‖v‖ ^ 2 = ‖⟪e 0, v⟫_ℂ‖ ^ 2 + ‖⟪e 1, v⟫_ℂ‖ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_sq_norm_inner_right v
  rw [Fin.sum_univ_two] at h
  exact h.symm

/-- Rank one map `v ↦ ⟨u, v⟩ w`. -/
def rk (u w : V2) : V2 →L[ℂ] V2 := (innerSL ℂ u).smulRight w

theorem rk_apply (u w v : V2) : rk u w v = ⟪u, v⟫_ℂ • w := by
  simp [rk]

/-- `σ_z`. -/
def Z : V2 →L[ℂ] V2 := rk (e 0) (e 0) - rk (e 1) (e 1)

/-- `σ_x`. -/
def X : V2 →L[ℂ] V2 := rk (e 0) (e 1) + rk (e 1) (e 0)

theorem Z_apply (v : V2) : Z v = ⟪e 0, v⟫_ℂ • e 0 - ⟪e 1, v⟫_ℂ • e 1 := by
  simp [Z, rk_apply]

theorem X_apply (v : V2) : X v = ⟪e 1, v⟫_ℂ • e 0 + ⟪e 0, v⟫_ℂ • e 1 := by
  simp [X, rk_apply, add_comm]

theorem inner_e0_Z (v : V2) : ⟪e 0, Z v⟫_ℂ = ⟪e 0, v⟫_ℂ := by
  simp [Z_apply, inner_sub_right, inner_smul_right]

theorem inner_e1_Z (v : V2) : ⟪e 1, Z v⟫_ℂ = -⟪e 1, v⟫_ℂ := by
  simp [Z_apply, inner_sub_right, inner_smul_right]

theorem inner_e0_X (v : V2) : ⟪e 0, X v⟫_ℂ = ⟪e 1, v⟫_ℂ := by
  simp [X_apply, inner_add_right, inner_smul_right]

theorem inner_e1_X (v : V2) : ⟪e 1, X v⟫_ℂ = ⟪e 0, v⟫_ℂ := by
  simp [X_apply, inner_add_right, inner_smul_right]

theorem Z_symm : (Z : V2 →ₗ[ℂ] V2).IsSymmetric := by
  intro v w
  change ⟪Z v, w⟫_ℂ = ⟪v, Z w⟫_ℂ
  rw [Z_apply, Z_apply]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

/-- `‖σ_x‖ ≤ 1`. -/
theorem X_norm_le : ‖X‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h : ‖X v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [parseval (X v), parseval v, inner_e0_X, inner_e1_X]
    ring
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)

/-- The family `H(k) = cos kₓ σ_z + sin kₓ σ_x` (range `d = 1`, eigenvalues `±1`, `W = 2`). -/
def Hrot (k : ℝ × ℝ) : V2 →L[ℂ] V2 :=
  ((Real.cos k.1 : ℝ) : ℂ) • Z + ((Real.sin k.1 : ℝ) : ℂ) • X

/-- Its eigenvector field for the eigenvalue `1`: `ψ(k) = cos(kₓ/2) e₀ + sin(kₓ/2) e₁`. -/
def ψrot (k : ℝ × ℝ) : V2 :=
  ((Real.cos (k.1 / 2) : ℝ) : ℂ) • e 0 + ((Real.sin (k.1 / 2) : ℝ) : ℂ) • e 1

/-- The eigenvalue `E = 1`. -/
def Erot (_k : ℝ × ℝ) : ℝ := 1

theorem Hrot_apply (k : ℝ × ℝ) (v : V2) :
    Hrot k v = ((Real.cos k.1 : ℝ) : ℂ) • Z v + ((Real.sin k.1 : ℝ) : ℂ) • X v := by
  simp [Hrot]

theorem Hrot_eig (k : ℝ × ℝ) : Hrot k (ψrot k) = ((Erot k : ℝ) : ℂ) • ψrot k := by
  set c := Real.cos (k.1 / 2)
  set s := Real.sin (k.1 / 2)
  have hk : k.1 = 2 * (k.1 / 2) := by ring
  have hC : Real.cos k.1 = 2 * c ^ 2 - 1 := by
    have h := Real.cos_two_mul (k.1 / 2)
    rw [← hk] at h
    exact h
  have hS : Real.sin k.1 = 2 * s * c := by
    have h := Real.sin_two_mul (k.1 / 2)
    rw [← hk] at h
    exact h
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h0 : ⟪e 0, ψrot k⟫_ℂ = (c : ℂ) := by
    simp [ψrot, inner_add_right, inner_smul_right, c]
  have h1 : ⟪e 1, ψrot k⟫_ℂ = (s : ℂ) := by
    simp [ψrot, inner_add_right, inner_smul_right, s]
  rw [Hrot_apply, Z_apply, X_apply, h0, h1, hC, hS]
  simp only [Erot, Complex.ofReal_one, one_smul, ψrot]
  have hcs' : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have ea : ((2 * c ^ 2 - 1 : ℝ) : ℂ) * c + ((2 * s * c : ℝ) : ℂ) * s = c := by
    push_cast; linear_combination (2 * (c : ℂ)) * hcs'
  have eb : -(((2 * c ^ 2 - 1 : ℝ) : ℂ) * s) + ((2 * s * c : ℝ) : ℂ) * c = s := by
    push_cast; ring
  calc ((2 * c ^ 2 - 1 : ℝ) : ℂ) • ((c : ℂ) • e 0 - (s : ℂ) • e 1)
        + ((2 * s * c : ℝ) : ℂ) • ((s : ℂ) • e 0 + (c : ℂ) • e 1)
      = (((2 * c ^ 2 - 1 : ℝ) : ℂ) * c + ((2 * s * c : ℝ) : ℂ) * s) • e 0
        + (-(((2 * c ^ 2 - 1 : ℝ) : ℂ) * s) + ((2 * s * c : ℝ) : ℂ) * c) • e 1 := by module
    _ = (c : ℂ) • e 0 + (s : ℂ) • e 1 := by rw [ea, eb]

/-- Derivative along `kₓ` of a function of `kₓ` only. -/
theorem hasFDerivAt_of_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {g' : F} (k : ℝ × ℝ) (h : HasDerivAt g g' k.1) :
    HasFDerivAt (fun k' : ℝ × ℝ => g k'.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) k :=
  h.hasFDerivAt.comp k hasFDerivAt_fst

theorem hasDerivAt_ofReal_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
  (Real.hasDerivAt_cos t).ofReal_comp

theorem hasDerivAt_ofReal_sin (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.sin s : ℝ) : ℂ)) ((Real.cos t : ℝ) : ℂ) t :=
  (Real.hasDerivAt_sin t).ofReal_comp

theorem hasDerivAt_ofReal_cos_half (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cos (s / 2) : ℝ) : ℂ))
      ((-Real.sin (t / 2) * (1 / 2) : ℝ) : ℂ) t :=
  (((hasDerivAt_id' t).div_const 2).cos).ofReal_comp

theorem hasDerivAt_ofReal_sin_half (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.sin (s / 2) : ℝ) : ℂ))
      ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ) t :=
  (((hasDerivAt_id' t).div_const 2).sin).ofReal_comp

theorem hasDerivAt_Hline (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cos s : ℝ) : ℂ) • Z + ((Real.sin s : ℝ) : ℂ) • X)
      (((-Real.sin t : ℝ) : ℂ) • Z + ((Real.cos t : ℝ) : ℂ) • X) t :=
  ((hasDerivAt_ofReal_cos t).smul_const Z).add ((hasDerivAt_ofReal_sin t).smul_const X)

theorem hasDerivAt_ψline (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.cos (s / 2) : ℝ) : ℂ) • e 0 + ((Real.sin (s / 2) : ℝ) : ℂ) • e 1)
      (((-Real.sin (t / 2) * (1 / 2) : ℝ) : ℂ) • e 0
        + ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ) • e 1) t :=
  ((hasDerivAt_ofReal_cos_half t).smul_const (e 0)).add
    ((hasDerivAt_ofReal_sin_half t).smul_const (e 1))

theorem Hrot_hasFDerivAt (k : ℝ × ℝ) :
    HasFDerivAt Hrot ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (((-Real.sin k.1 : ℝ) : ℂ) • Z + ((Real.cos k.1 : ℝ) : ℂ) • X)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) k :=
  hasFDerivAt_of_fst k (hasDerivAt_Hline k.1)

theorem ψrot_hasFDerivAt (k : ℝ × ℝ) :
    HasFDerivAt ψrot ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (((-Real.sin (k.1 / 2) * (1 / 2) : ℝ) : ℂ) • e 0
        + ((Real.cos (k.1 / 2) * (1 / 2) : ℝ) : ℂ) • e 1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) k :=
  hasFDerivAt_of_fst k (hasDerivAt_ψline k.1)

theorem fderiv_Hrot_x : fderiv ℝ Hrot 0 (1, 0) = X := by
  rw [(Hrot_hasFDerivAt 0).fderiv]
  ext v
  simp

theorem fderiv_Hrot_y : fderiv ℝ Hrot 0 (0, 1) = 0 := by
  rw [(Hrot_hasFDerivAt 0).fderiv]
  ext v
  simp

theorem fderiv_ψrot_x : fderiv ℝ ψrot 0 (1, 0) = ((1 / 2 : ℝ) : ℂ) • e 1 := by
  rw [(ψrot_hasFDerivAt 0).fderiv]
  simp

theorem ψrot_zero : ψrot 0 = e 0 := by simp [ψrot]

theorem Hrot_zero : Hrot 0 = Z := by
  ext v
  simp [Hrot_apply]

/-- Spectral data of `σ_z` at the eigenvalue `1`: simple, the only other eigenvalue `-1` is at
distance `2`. -/
theorem Z_isolated : IsolatedSimple Z 1 (e 0) 2 := by
  constructor
  · ext v
    rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
    change Z v = ((1 : ℝ) : ℂ) • v ↔ _
    rw [Complex.ofReal_one, one_smul]
    constructor
    · intro h
      have h1 := congrArg (fun x => ⟪e 1, x⟫_ℂ) h
      simp only [inner_e1_Z] at h1
      have hb : ⟪e 1, v⟫_ℂ = 0 := by linear_combination -h1 / 2
      refine ⟨⟪e 0, v⟫_ℂ, ?_⟩
      conv_rhs => rw [decomp v]
      rw [hb, zero_smul, add_zero]
    · rintro ⟨a, rfl⟩
      rw [Z_apply]
      simp
  · intro μ hμ hne
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    rw [mem_eigenspace_iff] at hv
    change Z v = μ • v at hv
    have h0 := congrArg (fun x => ⟪e 0, x⟫_ℂ) hv
    have h1 := congrArg (fun x => ⟪e 1, x⟫_ℂ) hv
    simp only [inner_e0_Z, inner_e1_Z, inner_smul_right] at h0 h1
    have hne' : μ - 1 ≠ 0 := sub_ne_zero.2 (by simpa using hne)
    have ha : ⟪e 0, v⟫_ℂ = 0 := by
      have : (μ - 1) * ⟪e 0, v⟫_ℂ = 0 := by linear_combination -h0
      exact (mul_eq_zero.1 this).resolve_left hne'
    have hb : ⟪e 1, v⟫_ℂ ≠ 0 := by
      intro hb
      apply hv0
      rw [decomp v, ha, hb, zero_smul, zero_smul, add_zero]
    have hμ1 : μ = -1 := by
      have : (μ + 1) * ⟪e 1, v⟫_ℂ = 0 := by linear_combination -h1
      have := (mul_eq_zero.1 this).resolve_right hb
      linear_combination this
    rw [hμ1]
    norm_num

/-- **Non-vacuity of `lem_gradient_family`**: for the non constant family
`H(k) = cos kₓ σ_z + sin kₓ σ_x`, `ψ(k) = (cos(kₓ/2), sin(kₓ/2))`, `E = 1`, at `k = 0` with
`D = 2`, `d = 1`, `W = 2`, every hypothesis holds; the conclusion is then
`tr g ≤ 1/2`. (This instance does not attain the final constant; `rot_sharp` shows the
one direction bound is attained.) -/
theorem rot_nonvacuous :
    Hrot 0 ≠ Hrot (Real.pi, 0) ∧
    (Hrot 0 : V2 →ₗ[ℂ] V2).IsSymmetric ∧ ‖ψrot 0‖ = 1 ∧
    IsolatedSimple (Hrot 0) (Erot 0) (ψrot 0) 2 ∧
    DifferentiableAt ℝ Hrot 0 ∧ DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hrot k' (ψrot k') = (Erot k' : ℂ) • ψrot k') ∧
    ‖fderiv ℝ Hrot 0 (1, 0)‖ ≤ 1 * 2 / 2 ∧ ‖fderiv ℝ Hrot 0 (0, 1)‖ ≤ 1 * 2 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, (Hrot_hasFDerivAt 0).differentiableAt,
    (ψrot_hasFDerivAt 0).differentiableAt, differentiableAt_const _,
    Filter.Eventually.of_forall Hrot_eig, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun A : V2 →L[ℂ] V2 => ⟪e 0, A (e 0)⟫_ℂ) h
    norm_num [Hrot_apply, inner_e0_Z, inner_e0_X, inner_add_right, inner_smul_right] at h1
  · rw [Hrot_zero]; exact Z_symm
  · rw [ψrot_zero]; exact norm_e 0
  · rw [Hrot_zero, ψrot_zero]
    simpa [Erot] using Z_isolated
  · rw [fderiv_Hrot_x]; norm_num; exact X_norm_le
  · rw [fderiv_Hrot_y]; norm_num

/-- The conclusion of `lem_gradient_family` for the rotating family. -/
theorem rot_trace_g :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ (1 : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := rot_nonvacuous
  exact lem_gradient_family Hrot ψrot Erot 0 2 two_pos h1 h2 h3 h4 h5 h6 h7 1 2 h8 h9

/-- **Sharpness of `|Q∂ᵢψ| ≤ ‖(∂ᵢH)ψ‖/D`**: for the rotating family at `k = 0` in the `x`
direction, `D‖Q∂ₓψ‖ = ‖(∂ₓH)ψ‖ = 1` with `D = 2` (`H = σ_z`, `∂ₓH = σ_x`, `∂ₓψ = e₁/2`). -/
theorem rot_sharp :
    (2 : ℝ) * ‖Qp (ψrot 0) (fderiv ℝ ψrot 0 (1, 0))‖ = ‖fderiv ℝ Hrot 0 (1, 0) (ψrot 0)‖ ∧
      ‖fderiv ℝ Hrot 0 (1, 0) (ψrot 0)‖ = 1 := by
  have hQ : Qp (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) = ((1 / 2 : ℝ) : ℂ) • e 1 := by
    rw [ψrot_zero, fderiv_ψrot_x]
    simp [Qp]
  have hH : fderiv ℝ Hrot 0 (1, 0) (ψrot 0) = e 1 := by
    rw [fderiv_Hrot_x, ψrot_zero, X_apply]
    simp
  rw [hQ, hH, norm_smul, norm_e]
  norm_num

/-! ## 5. Simplicity is needed for (i) -/

/-- **Simplicity cannot be dropped from `gap_of_isolated`.** `A = 0` on `ℂ²`, `E = 0`, `ψ = e₀`:
every eigenvalue of `A` other than `E` is at distance `≥ D` (vacuously: `0` is the only eigenvalue),
for every `D`, yet the gap inequality fails at `w = e₁ ⟂ ψ` for every `D > 0`. -/
theorem simple_needed (D : ℝ) (hD : 0 < D) :
    (∀ μ : ℂ, HasEigenvalue ((0 : V2 →L[ℂ] V2) : V2 →ₗ[ℂ] V2) μ → μ ≠ ((0 : ℝ) : ℂ) →
        D ≤ ‖μ - ((0 : ℝ) : ℂ)‖) ∧
      ⟪e 0, e 1⟫_ℂ = 0 ∧
      ¬ (D * ‖e 1‖ ≤ ‖(0 : V2 →L[ℂ] V2) (e 1) - ((0 : ℝ) : ℂ) • e 1‖) := by
  refine ⟨fun μ hμ hne => ?_, e01, ?_⟩
  · exfalso
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    rw [mem_eigenspace_iff] at hv
    change (0 : V2) = μ • v at hv
    rcases smul_eq_zero.1 hv.symm with h | h
    · exact hne (by simpa using h)
    · exact hv0 h
  · rw [norm_e]
    simp
    exact hD

end

end Qgeo.GradientFull

#print axioms Qgeo.GradientFull.gap_of_dist
#print axioms Qgeo.GradientFull.gap_of_isolated
#print axioms Qgeo.GradientFull.diff_eigen
#print axioms Qgeo.GradientFull.gradient_family
#print axioms Qgeo.GradientFull.lem_gradient_family
#print axioms Qgeo.GradientFull.rot_nonvacuous
#print axioms Qgeo.GradientFull.rot_trace_g
#print axioms Qgeo.GradientFull.rot_sharp
#print axioms Qgeo.GradientFull.simple_needed
