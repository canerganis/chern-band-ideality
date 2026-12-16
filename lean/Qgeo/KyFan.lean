import Mathlib

/-!
# Ky Fan's principle for Step 1 of Lemma `lem:G` (`qgeo/paper/main.tex`, l.801 to l.815)

For a self adjoint operator `T` on an `N` dimensional complex inner product space (or a Hermitian
`N × N` matrix `H`) with eigenvalues `E₁ ≤ … ≤ E_N` and `S_m = E₁ + … + E_m`, every orthogonal
projector `Π` of rank `m` satisfies `Re tr(Π T) ≥ S_m` (`kyFan`, `kyFan_matrix`), with equality for
every spectral projector onto orthonormal eigenvectors of `E₁, …, E_m` (`kyFan_eq`,
`kyFan_matrix_eq`). `tr(Π T)` is real (`im_trace_comp`).

The paper calls this "Ky Fan's maximum principle"; what is used (and proved here) is the minimum
form `tr(Π H) ≥ S_m`.

Modelling.
* Eigenvalues. Mathlib's `LinearMap.IsSymmetric.eigenvalues hT hn : Fin N → ℝ` are sorted
  decreasingly (`eigenvalues_antitone`). We set `eigAsc hT hn i = eigenvalues (Fin.rev i)`, which is
  increasing (`eigAsc_monotone`), so `eigAsc i = E_{i+1}` in the paper's notation. For matrices,
  `matEigAsc hH rfl i = hH.eigenvalues₀ (Fin.rev i)` (`matEigAsc_eq_eigenvalues₀`); note that
  `Matrix.IsHermitian.eigenvalues : n → ℝ` is *not* sorted (it is reindexed through an arbitrary
  equivalence), so it is not used.
* `S_m = lowSum eigAsc m = ∑_{i < m} eigAsc i`.
* Projector of rank `m`: `IsOrthProj P m` is `P ∘ P = P`, `P` symmetric, `tr P = m`
  (matrices: `IsOrthProjMat Q m` is `Q * Q = Q`, `Qᴴ = Q`, `tr Q = m`). The spectral projector onto
  orthonormal vectors `v₁ … v_m` is `specProj v = ∑ⱼ |vⱼ⟩⟨vⱼ|`, and `specProj_isOrthProj` shows that it
  is an `IsOrthProj` of rank `m`.
* Degenerate spectrum: the equality theorems hold for *every* orthonormal family `v` with
  `T vⱼ = E_j vⱼ`, not only for Mathlib's chosen eigenbasis (`degenerate_instance` shows two different
  choices for `diag(1,1,2)`).
-/

open scoped InnerProductSpace
open Finset

namespace Qgeo.KyFan

/-! ## 1. Scalar part -/

/-- `lowSum μ m = ∑_{i < m} μ i` (indices of `Fin N` below `m`). -/
noncomputable def lowSum {N : ℕ} (μ : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin N => i.val < m), μ i

lemma sum_filter_lt {M : Type*} [AddCommMonoid M] {N m : ℕ} (h : m ≤ N) (f : Fin N → M) :
    ∑ i ∈ univ.filter (fun i : Fin N => i.val < m), f i = ∑ j : Fin m, f (Fin.castLE h j) := by
  symm
  refine Finset.sum_bij' (fun j _ => Fin.castLE h j) (fun i hi => ⟨i.val, by simpa using hi⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro i _; simp
  · intro j _; rfl
  · intro i _; rfl
  · intro j _; rfl

lemma lowSum_eq {N m : ℕ} (h : m ≤ N) (μ : Fin N → ℝ) :
    lowSum μ m = ∑ j : Fin m, μ (Fin.castLE h j) :=
  sum_filter_lt h μ

lemma lowSum_succ {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    lowSum μ (i.val + 1) = lowSum μ i.val + μ i := by
  unfold lowSum
  rw [Finset.sum_filter, Finset.sum_filter]
  have key : ∀ j : Fin N, (if j.val < i.val + 1 then μ j else 0) =
      (if j.val < i.val then μ j else 0) + (if j = i then μ j else 0) := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp
    · have hne : j.val ≠ i.val := fun h => h1 (Fin.ext h)
      by_cases h2 : j.val < i.val
      · simp [h1, h2, show j.val < i.val + 1 by omega]
      · simp [h1, h2, show ¬ j.val < i.val + 1 by omega]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Threshold form of the scalar inequality. -/
lemma scalar_threshold {N m : ℕ} (μ d : Fin N → ℝ) (c : ℝ)
    (hlo : ∀ i : Fin N, i.val < m → μ i ≤ c) (hhi : ∀ i : Fin N, ¬ i.val < m → c ≤ μ i)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (hmN : m ≤ N) (hsum : ∑ i, d i = m) :
    lowSum μ m ≤ ∑ i, μ i * d i := by
  set ind : Fin N → ℝ := fun i => if i.val < m then 1 else 0 with hind_def
  have hind : ∑ i, ind i = m := by
    have h := sum_filter_lt hmN (fun _ : Fin N => (1 : ℝ))
    rw [Finset.sum_filter] at h
    simpa [ind] using h
  have hlow : lowSum μ m = ∑ i, μ i * ind i := by
    unfold lowSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ind]
    split_ifs <;> simp
  have hterm : ∀ i, 0 ≤ (μ i - c) * (d i - ind i) := by
    intro i
    simp only [ind]
    split_ifs with h
    · have := hlo i h
      nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 (hd1 i))]
    · have := hhi i h
      nlinarith [mul_nonneg (sub_nonneg.2 this) (hd0 i)]
  have e : ∑ i, (μ i - c) * (d i - ind i) =
      (∑ i, μ i * d i - ∑ i, μ i * ind i) - c * (∑ i, d i - ∑ i, ind i) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have hpos : 0 ≤ ∑ i, (μ i - c) * (d i - ind i) := Finset.sum_nonneg fun i _ => hterm i
  rw [e, hsum, hind] at hpos
  rw [hlow]
  linarith

/-- **Scalar Ky Fan.** If `μ` is increasing, `0 ≤ dᵢ ≤ 1` and `∑ dᵢ = m`, then
`μ₀ + … + μ_{m-1} ≤ ∑ μᵢ dᵢ`. -/
theorem scalar_kyFan {N m : ℕ} (μ d : Fin N → ℝ) (hμ : Monotone μ) (hd0 : ∀ i, 0 ≤ d i)
    (hd1 : ∀ i, d i ≤ 1) (hsum : ∑ i, d i = m) : lowSum μ m ≤ ∑ i, μ i * d i := by
  have hmN : m ≤ N := by
    have h1 : ∑ i, d i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hd1 i
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [lowSum]
  refine scalar_threshold μ d (μ ⟨min (m - 1) (N - 1), by omega⟩) ?_ ?_ hd0 hd1 hmN hsum
  · intro i hi
    exact hμ (Fin.le_def.mpr (show i.val ≤ min (m - 1) (N - 1) by have := i.isLt; omega))
  · intro i hi
    exact hμ (Fin.le_def.mpr (show min (m - 1) (N - 1) ≤ i.val by omega))

/-! ## 2. Operators: projectors and traces -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Orthogonal projector of rank `m`: `P² = P`, `P` self adjoint, `tr P = m`. -/
structure IsOrthProj (P : E →ₗ[ℂ] E) (m : ℕ) : Prop where
  idem : P ∘ₗ P = P
  symm : P.IsSymmetric
  trace : LinearMap.trace ℂ E P = m

lemma inner_self_proj {P : E →ₗ[ℂ] E} (hPP : P ∘ₗ P = P) (hP : P.IsSymmetric) (x : E) :
    ⟪x, P x⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : P (P x) = P x := by rw [← LinearMap.comp_apply, hPP]
  calc ⟪x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ := by rw [h1]
    _ = ⟪P x, P x⟫_ℂ := (hP x (P x)).symm
    _ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

lemma norm_proj_sq_le_one {P : E →ₗ[ℂ] E} (hPP : P ∘ₗ P = P) (hP : P.IsSymmetric) {x : E}
    (hx : ‖x‖ = 1) : ‖P x‖ ^ 2 ≤ 1 := by
  have h := re_inner_le_norm (𝕜 := ℂ) x (P x)
  change (⟪x, P x⟫_ℂ).re ≤ ‖x‖ * ‖P x‖ at h
  rw [inner_self_proj hPP hP, Complex.ofReal_re, hx, one_mul] at h
  nlinarith [norm_nonneg (P x), sq_nonneg (‖P x‖ - 1)]

variable {N : ℕ}

lemma trace_comp_eigen (b : OrthonormalBasis (Fin N) ℂ E) (μ : Fin N → ℝ) {T : E →ₗ[ℂ] E}
    (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) {P : E →ₗ[ℂ] E} (hPP : P ∘ₗ P = P)
    (hP : P.IsSymmetric) :
    LinearMap.trace ℂ E (P ∘ₗ T) = ((∑ i, μ i * ‖P (b i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, hb, map_smul, inner_smul_right, inner_self_proj hPP hP,
    Complex.ofReal_mul]

lemma trace_eq_sum_normsq (b : OrthonormalBasis (Fin N) ℂ E) {P : E →ₗ[ℂ] E}
    (hPP : P ∘ₗ P = P) (hP : P.IsSymmetric) :
    LinearMap.trace ℂ E P = ((∑ i, ‖P (b i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_proj hPP hP _

/-- **Ky Fan, basis form.** For any orthonormal eigenbasis `b` of `T` whose eigenvalues `μ` are
increasing and any orthogonal projector `P` of rank `m`: `μ₀ + … + μ_{m-1} ≤ Re tr(P T)`. -/
theorem kyFan_of_basis (b : OrthonormalBasis (Fin N) ℂ E) (μ : Fin N → ℝ) (hμ : Monotone μ)
    {T : E →ₗ[ℂ] E} (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) {P : E →ₗ[ℂ] E} {m : ℕ}
    (hP : IsOrthProj P m) : lowSum μ m ≤ (LinearMap.trace ℂ E (P ∘ₗ T)).re := by
  rw [trace_comp_eigen b μ hb hP.idem hP.symm, Complex.ofReal_re]
  refine scalar_kyFan μ _ hμ (fun i => by positivity)
    (fun i => norm_proj_sq_le_one hP.idem hP.symm (b.orthonormal.1 i)) ?_
  have h := hP.trace
  rw [trace_eq_sum_normsq b hP.idem hP.symm] at h
  exact_mod_cast h

/-! ## 3. Spectral projectors onto orthonormal vectors -/

/-- `specProj v = ∑ⱼ |vⱼ⟩⟨vⱼ|`, the orthogonal projector onto the span of orthonormal `v₁ … v_m`. -/
noncomputable def specProj {m : ℕ} (v : Fin m → E) : E →ₗ[ℂ] E :=
  ∑ j, (innerₛₗ ℂ (v j)).smulRight (v j)

lemma specProj_apply {m : ℕ} (v : Fin m → E) (x : E) :
    specProj v x = ∑ j, ⟪v j, x⟫_ℂ • v j := by
  simp [specProj, LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply]

lemma inner_self_of_orthonormal {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℂ v) (j : Fin m) :
    ⟪v j, v j⟫_ℂ = 1 := by
  rw [orthonormal_iff_ite.mp hv j j, if_pos rfl]

/-- The projector onto `m` orthonormal vectors is an orthogonal projector of rank `m`. -/
theorem specProj_isOrthProj {m : ℕ} {v : Fin m → E} (hv : Orthonormal ℂ v) :
    IsOrthProj (specProj v) m where
  idem := by
    ext x
    simp only [LinearMap.comp_apply, specProj_apply, inner_sum, inner_smul_right,
      orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  symm := by
    intro x y
    simp only [specProj_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  trace := by
    simp [specProj, map_sum, LinearMap.trace_smulRight, hv.1]

lemma trace_specProj_comp {m : ℕ} (v : Fin m → E) (T : E →ₗ[ℂ] E) :
    LinearMap.trace ℂ E (specProj v ∘ₗ T) = ∑ j, ⟪v j, T (v j)⟫_ℂ := by
  have h : specProj v ∘ₗ T = ∑ j, ((innerₛₗ ℂ (v j)) ∘ₗ T).smulRight (v j) := by
    ext x
    simp [specProj_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rw [h, map_sum]
  simp [LinearMap.trace_smulRight]

lemma re_trace_specProj_comp {m : ℕ} {T : E →ₗ[ℂ] E} {v : Fin m → E} (hv : Orthonormal ℂ v)
    (f : Fin m → ℝ) (hvf : ∀ j, T (v j) = (f j : ℂ) • v j) :
    (LinearMap.trace ℂ E (specProj v ∘ₗ T)).re = ∑ j, f j := by
  rw [trace_specProj_comp]
  simp [hvf, hv.1]

/-! ## 4. Increasing eigenvalues and Ky Fan -/

/-- Eigenvalues in increasing order: `eigAsc i = E_{i+1}`. Mathlib's `eigenvalues` are decreasing;
we read them backwards. -/
noncomputable def eigAsc {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    (i : Fin N) : ℝ :=
  hT.eigenvalues hn i.rev

lemma eigAsc_monotone {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N) :
    Monotone (eigAsc hT hn) :=
  fun _ _ hij => hT.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

/-- Mathlib's eigenbasis, reindexed so that `ascBasis i` belongs to `eigAsc i`. -/
noncomputable def ascBasis {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N) :
    OrthonormalBasis (Fin N) ℂ E :=
  (hT.eigenvectorBasis hn).reindex Fin.revPerm

lemma apply_ascBasis {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    (i : Fin N) : T (ascBasis hT hn i) = (eigAsc hT hn i : ℂ) • ascBasis hT hn i := by
  simp only [ascBasis, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  exact hT.apply_eigenvectorBasis hn i.rev

/-- `S_m = E₁ + … + E_m`. -/
noncomputable def S {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    (m : ℕ) : ℝ :=
  lowSum (eigAsc hT hn) m

/-- **Ky Fan's principle** (main.tex l.815, "Ky Fan's maximum principle", used in its minimum
form): for self adjoint `T` with eigenvalues `E₁ ≤ … ≤ E_N` and any orthogonal projector `P` of
rank `m`, `S_m ≤ Re tr(P T)`. -/
theorem kyFan {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    {P : E →ₗ[ℂ] E} {m : ℕ} (hP : IsOrthProj P m) :
    S hT hn m ≤ (LinearMap.trace ℂ E (P ∘ₗ T)).re :=
  kyFan_of_basis (ascBasis hT hn) _ (eigAsc_monotone hT hn) (apply_ascBasis hT hn) hP

/-- `tr(P T)` is real for an orthogonal projector `P` and self adjoint `T`. -/
theorem im_trace_comp {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    {P : E →ₗ[ℂ] E} {m : ℕ} (hP : IsOrthProj P m) :
    (LinearMap.trace ℂ E (P ∘ₗ T)).im = 0 := by
  rw [trace_comp_eigen (ascBasis hT hn) _ (apply_ascBasis hT hn) hP.idem hP.symm,
    Complex.ofReal_im]

/-- **Equality case** (main.tex l.815, "with equality at `k = x`"): for *any* orthonormal
`v₁ … v_m` with `T vⱼ = E_j vⱼ` (any choice when eigenvalues repeat), the spectral projector
`specProj v` is an orthogonal projector of rank `m` and `Re tr(specProj v · T) = S_m`. -/
theorem kyFan_eq {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N) {m : ℕ}
    (hmN : m ≤ N) {v : Fin m → E} (hv : Orthonormal ℂ v)
    (hve : ∀ j, T (v j) = (eigAsc hT hn (Fin.castLE hmN j) : ℂ) • v j) :
    IsOrthProj (specProj v) m ∧ (LinearMap.trace ℂ E (specProj v ∘ₗ T)).re = S hT hn m := by
  refine ⟨specProj_isOrthProj hv, ?_⟩
  rw [re_trace_specProj_comp hv _ hve, S, lowSum_eq hmN]

/-- Spectral projectors exist: Mathlib's eigenbasis satisfies the hypotheses of `kyFan_eq`. -/
theorem spectral_choice_exists {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = N) {m : ℕ} (hmN : m ≤ N) :
    ∃ v : Fin m → E, Orthonormal ℂ v ∧
      ∀ j, T (v j) = (eigAsc hT hn (Fin.castLE hmN j) : ℂ) • v j :=
  ⟨fun j => ascBasis hT hn (Fin.castLE hmN j),
    (ascBasis hT hn).orthonormal.comp _ (Fin.castLE_injective hmN),
    fun j => apply_ascBasis hT hn _⟩

/-- **`m = 1` (Rayleigh)**: `E₁ ≤ Re⟨u, T u⟩` for every unit vector `u`. -/
theorem rayleigh {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    (h1N : 1 ≤ N) {u : E} (hu : ‖u‖ = 1) : eigAsc hT hn ⟨0, h1N⟩ ≤ (⟪u, T u⟫_ℂ).re := by
  have hv : Orthonormal ℂ (fun _ : Fin 1 => u) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [Subsingleton.elim i j, inner_self_eq_norm_sq_to_K, hu]
  have h := kyFan hT hn (specProj_isOrthProj hv)
  rw [trace_specProj_comp, Fin.sum_univ_one, S, lowSum_eq h1N, Fin.sum_univ_one] at h
  exact h

/-- **`m = N`**: `S_N = Re tr T`, and the identity is the rank `N` projector attaining it. -/
theorem kyFan_top {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N) :
    IsOrthProj (LinearMap.id : E →ₗ[ℂ] E) N ∧
      (LinearMap.trace ℂ E (LinearMap.id ∘ₗ T)).re = S hT hn N := by
  refine ⟨⟨by ext; rfl, fun x y => rfl, by rw [LinearMap.trace_id, hn]⟩, ?_⟩
  rw [LinearMap.id_comp, S, lowSum, Finset.filter_true_of_mem (fun i _ => i.isLt)]
  have h := hT.re_trace_eq_sum_eigenvalues hn
  change RCLike.re (LinearMap.trace ℂ E T) = _
  rw [h]
  exact (Equiv.sum_comp Fin.revPerm (hT.eigenvalues hn)).symm

/-- The increasing eigenvalues are determined by any orthonormal eigenbasis with increasing
eigenvalues (proved from Ky Fan applied both ways). -/
theorem eigAsc_eq_of_basis {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hn : Module.finrank ℂ E = N)
    (b : OrthonormalBasis (Fin N) ℂ E) (μ : Fin N → ℝ) (hμ : Monotone μ)
    (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) : eigAsc hT hn = μ := by
  have hS : ∀ m, m ≤ N → S hT hn m = lowSum μ m := by
    intro m hmN
    have hvb : Orthonormal ℂ (fun j : Fin m => b (Fin.castLE hmN j)) :=
      b.orthonormal.comp _ (Fin.castLE_injective hmN)
    have hva : Orthonormal ℂ (fun j : Fin m => ascBasis hT hn (Fin.castLE hmN j)) :=
      (ascBasis hT hn).orthonormal.comp _ (Fin.castLE_injective hmN)
    apply le_antisymm
    · have h := kyFan hT hn (specProj_isOrthProj hvb)
      rw [re_trace_specProj_comp hvb (fun j => μ (Fin.castLE hmN j)) (fun j => hb _),
        ← lowSum_eq hmN] at h
      exact h
    · have h := kyFan_of_basis b μ hμ hb (specProj_isOrthProj hva)
      rw [re_trace_specProj_comp hva (fun j => eigAsc hT hn (Fin.castLE hmN j))
        (fun j => apply_ascBasis hT hn _), ← lowSum_eq hmN] at h
      exact h
  funext i
  have h1 := hS (i.val + 1) i.isLt
  have h0 := hS i.val i.isLt.le
  simp only [S] at h1 h0
  rw [lowSum_succ, lowSum_succ] at h1
  linarith

/-! ## 5. The family consequences (main.tex l.812 to l.815) -/

/-- Step 1 of Lemma `lem:G` (main.tex l.815): for a family `H(k)` of self adjoint operators (any
index type, no regularity), `x` fixed, `Π₁(x) = specProj v₁`, `Π_m(x) = specProj v` spectral
projectors of `H(x)` (any choice): `tr(Π₁(x)H(k)) ≥ S₁(k)`, `tr(Π_m(x)H(k)) ≥ S_m(k)` for all `k`,
with equality at `k = x`. -/
theorem family_touch {ι : Type*} (H : ι → E →ₗ[ℂ] E) (hH : ∀ k, (H k).IsSymmetric)
    (hn : Module.finrank ℂ E = N) {m : ℕ} (hmN : m ≤ N) (h1N : 1 ≤ N) (x : ι)
    {v₁ : Fin 1 → E} (hv₁ : Orthonormal ℂ v₁)
    (hv₁e : ∀ j, H x (v₁ j) = (eigAsc (hH x) hn (Fin.castLE h1N j) : ℂ) • v₁ j)
    {v : Fin m → E} (hv : Orthonormal ℂ v)
    (hve : ∀ j, H x (v j) = (eigAsc (hH x) hn (Fin.castLE hmN j) : ℂ) • v j) :
    (∀ k, S (hH k) hn 1 ≤ (LinearMap.trace ℂ E (specProj v₁ ∘ₗ H k)).re ∧
      S (hH k) hn m ≤ (LinearMap.trace ℂ E (specProj v ∘ₗ H k)).re) ∧
    (LinearMap.trace ℂ E (specProj v₁ ∘ₗ H x)).re = S (hH x) hn 1 ∧
    (LinearMap.trace ℂ E (specProj v ∘ₗ H x)).re = S (hH x) hn m :=
  ⟨fun k => ⟨kyFan (hH k) hn (specProj_isOrthProj hv₁), kyFan (hH k) hn (specProj_isOrthProj hv)⟩,
    (kyFan_eq (hH x) hn h1N hv₁ hv₁e).2, (kyFan_eq (hH x) hn hmN hv hve).2⟩

/-- The combination of Step 1 (main.tex l.814 to l.815): for `c₁, c_m ≥ 0` the function
`k ↦ c₁ tr(Π₁(x)H(k)) + c_m tr(Π_m(x)H(k))` lies above `c₁S₁ + c_mS_m` and touches it at `x`. -/
theorem family_combination {ι : Type*} (H : ι → E →ₗ[ℂ] E) (hH : ∀ k, (H k).IsSymmetric)
    (hn : Module.finrank ℂ E = N) {m : ℕ} (hmN : m ≤ N) (h1N : 1 ≤ N) (x : ι)
    {v₁ : Fin 1 → E} (hv₁ : Orthonormal ℂ v₁)
    (hv₁e : ∀ j, H x (v₁ j) = (eigAsc (hH x) hn (Fin.castLE h1N j) : ℂ) • v₁ j)
    {v : Fin m → E} (hv : Orthonormal ℂ v)
    (hve : ∀ j, H x (v j) = (eigAsc (hH x) hn (Fin.castLE hmN j) : ℂ) • v j)
    (c₁ cm : ℝ) (hc₁ : 0 ≤ c₁) (hcm : 0 ≤ cm) :
    (∀ k, c₁ * S (hH k) hn 1 + cm * S (hH k) hn m ≤
      c₁ * (LinearMap.trace ℂ E (specProj v₁ ∘ₗ H k)).re +
        cm * (LinearMap.trace ℂ E (specProj v ∘ₗ H k)).re) ∧
    c₁ * (LinearMap.trace ℂ E (specProj v₁ ∘ₗ H x)).re +
        cm * (LinearMap.trace ℂ E (specProj v ∘ₗ H x)).re =
      c₁ * S (hH x) hn 1 + cm * S (hH x) hn m := by
  obtain ⟨hall, h1, hm⟩ := family_touch H hH hn hmN h1N x hv₁ hv₁e hv hve
  refine ⟨fun k => ?_, by rw [h1, hm]⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hall k).1 hc₁)
    (mul_le_mul_of_nonneg_left (hall k).2 hcm)

/-! ## 6. Hermitian matrices -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal projector matrix of rank `m`: `Q * Q = Q`, `Qᴴ = Q`, `tr Q = m`. -/
structure IsOrthProjMat (Q : Matrix n n ℂ) (m : ℕ) : Prop where
  idem : Q * Q = Q
  herm : Q.IsHermitian
  trace : Q.trace = m

lemma trace_toEuclideanLin (A : Matrix n n ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ n) (Matrix.toEuclideanLin A) = A.trace := by
  show LinearMap.trace ℂ _ (Matrix.toLpLin 2 2 A) = A.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (PiLp.basisFun 2 ℂ n), Matrix.toLpLin_eq_toLin,
    LinearMap.toMatrix_toLin]

lemma toEuclideanLin_mul (A B : Matrix n n ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B :=
  Matrix.toLpLin_mul_same (p := 2) A B

lemma trace_mul_eq (Q H : Matrix n n ℂ) :
    (Q * H).trace =
      LinearMap.trace ℂ _ (Matrix.toEuclideanLin Q ∘ₗ Matrix.toEuclideanLin H) := by
  rw [← toEuclideanLin_mul, trace_toEuclideanLin]

lemma isOrthProj_of_mat {Q : Matrix n n ℂ} {m : ℕ} (hQ : IsOrthProjMat Q m) :
    IsOrthProj (Matrix.toEuclideanLin Q) m where
  idem := by rw [← toEuclideanLin_mul, hQ.idem]
  symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.herm
  trace := by rw [trace_toEuclideanLin, hQ.trace]

lemma isOrthProjMat_of_lin {Q : Matrix n n ℂ} {m : ℕ}
    (h : IsOrthProj (Matrix.toEuclideanLin Q) m) : IsOrthProjMat Q m where
  idem := Matrix.toEuclideanLin.injective (by rw [toEuclideanLin_mul]; exact h.idem)
  herm := Matrix.isSymmetric_toEuclideanLin_iff.mp h.symm
  trace := by rw [← trace_toEuclideanLin]; exact h.trace

/-- Increasing eigenvalues of a Hermitian matrix (`N = card n`). -/
noncomputable def matEigAsc {H : Matrix n n ℂ} (hH : H.IsHermitian) (hN : Fintype.card n = N) :
    Fin N → ℝ :=
  eigAsc (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (finrank_euclideanSpace.trans hN)

/-- Relation with Mathlib: `matEigAsc i = eigenvalues₀ (rev i)` (`eigenvalues₀` is decreasing). -/
lemma matEigAsc_eq_eigenvalues₀ {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (i : Fin (Fintype.card n)) : matEigAsc hH rfl i = hH.eigenvalues₀ i.rev :=
  rfl

/-- `S_m` for a Hermitian matrix. -/
noncomputable def matS {H : Matrix n n ℂ} (hH : H.IsHermitian) (hN : Fintype.card n = N)
    (m : ℕ) : ℝ :=
  lowSum (matEigAsc hH hN) m

/-- **Ky Fan for Hermitian matrices** (main.tex l.815): `S_m ≤ Re tr(Q H)` for every orthogonal
projector matrix `Q` of rank `m`. -/
theorem kyFan_matrix {H : Matrix n n ℂ} (hH : H.IsHermitian) (hN : Fintype.card n = N)
    {Q : Matrix n n ℂ} {m : ℕ} (hQ : IsOrthProjMat Q m) : matS hH hN m ≤ (Q * H).trace.re := by
  rw [trace_mul_eq]
  exact kyFan _ _ (isOrthProj_of_mat hQ)

/-- **Equality for Hermitian matrices**: for any orthonormal eigenvectors `v₁ … v_m` of
`E₁ … E_m` (`H vⱼ = E_j vⱼ`, any choice), the matrix `Q = ∑ⱼ vⱼ vⱼᴴ` of `specProj v` is an
orthogonal projector of rank `m` with `Re tr(Q H) = S_m`. -/
theorem kyFan_matrix_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (hN : Fintype.card n = N)
    {m : ℕ} (hmN : m ≤ N) {v : Fin m → EuclideanSpace ℂ n} (hv : Orthonormal ℂ v)
    (hve : ∀ j, Matrix.toEuclideanLin H (v j) = (matEigAsc hH hN (Fin.castLE hmN j) : ℂ) • v j) :
    IsOrthProjMat (Matrix.toEuclideanLin.symm (specProj v)) m ∧
      ((Matrix.toEuclideanLin.symm (specProj v)) * H).trace.re = matS hH hN m := by
  have hL : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (specProj v)) = specProj v :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨isOrthProjMat_of_lin (by rw [hL]; exact specProj_isOrthProj hv), ?_⟩
  rw [trace_mul_eq, hL]
  exact (kyFan_eq (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH)
    (finrank_euclideanSpace.trans hN) hmN hv hve).2

end Matrix

/-! ## 7. Concrete instances -/

lemma isHermitian_diag_real {N : ℕ} (d : Fin N → ℝ) :
    (Matrix.diagonal (fun j => (d j : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1

lemma toEuclideanLin_diag_basisFun {N : ℕ} (d : Fin N → ℝ) (i : Fin N) :
    Matrix.toEuclideanLin (Matrix.diagonal (fun j => (d j : ℂ)))
        (EuclideanSpace.basisFun (Fin N) ℂ i) =
      (d i : ℂ) • EuclideanSpace.basisFun (Fin N) ℂ i := by
  ext k
  by_cases h : k = i
  · subst h
    simp [Matrix.toLpLin_apply]
  · simp [Matrix.toLpLin_apply, h]

/-- For a real diagonal matrix with increasing diagonal `d`, the increasing eigenvalues are `d`. -/
theorem matEigAsc_diag {N : ℕ} (d : Fin N → ℝ) (hd : Monotone d)
    (hH : (Matrix.diagonal (fun j => (d j : ℂ))).IsHermitian) (hN : Fintype.card (Fin N) = N) :
    matEigAsc hH hN = d :=
  eigAsc_eq_of_basis _ _ (EuclideanSpace.basisFun (Fin N) ℂ) d hd (toEuclideanLin_diag_basisFun d)

lemma isOrthProjMat_diag {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, p i = 0 ∨ p i = 1) {m : ℕ}
    (hm : ∑ i, p i = m) : IsOrthProjMat (Matrix.diagonal (fun i => (p i : ℂ))) m where
  idem := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hp i with h | h <;> simp [h]
  herm := isHermitian_diag_real p
  trace := by
    rw [Matrix.trace_diagonal]
    exact_mod_cast hm

lemma re_trace_diag_mul {N : ℕ} (p d : Fin N → ℝ) :
    ((Matrix.diagonal (fun i => (p i : ℂ))) * Matrix.diagonal (fun i => (d i : ℂ))).trace.re =
      ∑ i, p i * d i := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp

/-- Diagonal of `H₀ = diag(1, 2, 3)`. -/
noncomputable def d₀ : Fin 3 → ℝ := fun i => (i.val : ℝ) + 1

lemma d₀_mono : Monotone d₀ := by
  intro i j h
  have h' : i.val ≤ j.val := h
  simp only [d₀]
  have : (i.val : ℝ) ≤ j.val := by exact_mod_cast h'
  linarith

/-- `H₀ = diag(1, 2, 3)`. -/
noncomputable def H₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun j => (d₀ j : ℂ))

/-- Projector onto `span(e₀, e₂)` (not spectral). -/
noncomputable def p₁ : Fin 3 → ℝ := fun i => if i.val = 1 then 0 else 1
/-- Projector onto `span(e₀, e₁)` (spectral). -/
noncomputable def p₂ : Fin 3 → ℝ := fun i => if i.val < 2 then 1 else 0

/-- **Non-vacuity, `3 × 3`, `m = 2`.** `H₀ = diag(1,2,3)` is Hermitian with `E = (1,2,3)` and
`S₂ = 3`; `Q₁ = diag(1,0,1)` is a rank 2 orthogonal projector with `tr(Q₁H₀) = 4 > S₂` (strict);
`Q₂ = diag(1,1,0)` is one with `tr(Q₂H₀) = 3 = S₂` (equality); and `e₀, e₁` satisfy all hypotheses
of `kyFan_matrix_eq`. -/
theorem instance_3x3 :
    ∃ hH : H₀.IsHermitian,
      matEigAsc hH (Fintype.card_fin 3) = d₀ ∧ matS hH (Fintype.card_fin 3) 2 = 3 ∧
      IsOrthProjMat (Matrix.diagonal (fun i => (p₁ i : ℂ))) 2 ∧
      ((Matrix.diagonal (fun i => (p₁ i : ℂ))) * H₀).trace.re = 4 ∧
      matS hH (Fintype.card_fin 3) 2 < ((Matrix.diagonal (fun i => (p₁ i : ℂ))) * H₀).trace.re ∧
      IsOrthProjMat (Matrix.diagonal (fun i => (p₂ i : ℂ))) 2 ∧
      ((Matrix.diagonal (fun i => (p₂ i : ℂ))) * H₀).trace.re = matS hH (Fintype.card_fin 3) 2 ∧
      ∃ v : Fin 2 → EuclideanSpace ℂ (Fin 3), Orthonormal ℂ v ∧
        ∀ j, Matrix.toEuclideanLin H₀ (v j) =
          (matEigAsc hH (Fintype.card_fin 3) (Fin.castLE (by norm_num) j) : ℂ) • v j := by
  have hH : H₀.IsHermitian := isHermitian_diag_real d₀
  have hE : matEigAsc hH (Fintype.card_fin 3) = d₀ := matEigAsc_diag d₀ d₀_mono hH _
  have hS : matS hH (Fintype.card_fin 3) 2 = 3 := by
    rw [matS, hE, lowSum_eq (by norm_num : 2 ≤ 3), Fin.sum_univ_two]
    norm_num [d₀]
  have h1 : ((Matrix.diagonal (fun i => (p₁ i : ℂ))) * H₀).trace.re = 4 := by
    rw [H₀, re_trace_diag_mul, Fin.sum_univ_three]
    norm_num [p₁, d₀]
  have h2 : ((Matrix.diagonal (fun i => (p₂ i : ℂ))) * H₀).trace.re = 3 := by
    rw [H₀, re_trace_diag_mul, Fin.sum_univ_three]
    norm_num [p₂, d₀]
  refine ⟨hH, hE, hS, isOrthProjMat_diag p₁ ?_ ?_, h1, by rw [hS, h1]; norm_num,
    isOrthProjMat_diag p₂ ?_ ?_, by rw [hS, h2], ?_⟩
  · intro i; simp only [p₁]; split_ifs <;> simp
  · rw [Fin.sum_univ_three]; norm_num [p₁]
  · intro i; simp only [p₂]; split_ifs <;> simp
  · rw [Fin.sum_univ_three]; norm_num [p₂]
  · refine ⟨fun j => EuclideanSpace.basisFun (Fin 3) ℂ (Fin.castLE (by norm_num) j),
      (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.comp _
        (Fin.castLE_injective (by norm_num : 2 ≤ 3)), ?_⟩
    intro j
    rw [hE]
    exact toEuclideanLin_diag_basisFun d₀ _

/-- Diagonal of `H₁ = diag(1, 1, 2)` (degenerate lowest eigenvalue). -/
noncomputable def d₁ : Fin 3 → ℝ := fun i => if i.val < 2 then 1 else 2

lemma d₁_mono : Monotone d₁ := by
  intro i j h
  have h' : i.val ≤ j.val := h
  simp only [d₁]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- **Degenerate case.** For `H₁ = diag(1,1,2)` and `m = 1`, both `e₀` and `e₁` satisfy the
hypotheses of `kyFan_matrix_eq` (two different spectral projectors), so equality holds for both. -/
theorem degenerate_instance :
    ∃ hH : (Matrix.diagonal (fun j => (d₁ j : ℂ))).IsHermitian,
      ∀ i : Fin 3, i.val < 2 →
        Orthonormal ℂ (fun _ : Fin 1 => EuclideanSpace.basisFun (Fin 3) ℂ i) ∧
        ∀ j : Fin 1, Matrix.toEuclideanLin (Matrix.diagonal (fun j => (d₁ j : ℂ)))
            (EuclideanSpace.basisFun (Fin 3) ℂ i) =
          (matEigAsc hH (Fintype.card_fin 3) (Fin.castLE (by norm_num) j) : ℂ) •
            EuclideanSpace.basisFun (Fin 3) ℂ i := by
  have hH := isHermitian_diag_real d₁
  refine ⟨hH, fun i hi => ⟨?_, fun j => ?_⟩⟩
  · exact (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.comp (fun _ : Fin 1 => i)
      (Function.injective_of_subsingleton _)
  · rw [matEigAsc_diag d₁ d₁_mono hH, toEuclideanLin_diag_basisFun]
    simp [d₁, hi]

/-- A family `H(k) = diag(k, 2, 3)`, `k ∈ ℝ`. -/
noncomputable def dfam (k : ℝ) : Fin 3 → ℝ := fun i => if i.val = 0 then k else (i.val : ℝ) + 1

lemma dfam0_mono : Monotone (dfam 0) := by
  intro i j h
  have h' : i.val ≤ j.val := h
  simp only [dfam]
  have : (i.val : ℝ) ≤ j.val := by exact_mod_cast h'
  split_ifs <;> first | linarith | positivity | (exfalso; omega)

/-- **Non-vacuity of `family_touch` and `family_combination`**: `H(k) = diag(k,2,3)`, `x = 0`,
`Π₁(0)` onto `e₀`, `Π₂(0)` onto `e₀, e₁`, `c₁ = c₂ = 1/2`; all hypotheses hold. -/
theorem family_instance :
    let H : ℝ → EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) :=
      fun k => Matrix.toEuclideanLin (Matrix.diagonal (fun j => (dfam k j : ℂ)))
    let hH : ∀ k, (H k).IsSymmetric :=
      fun k => Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diag_real (dfam k))
    let v₁ : Fin 1 → EuclideanSpace ℂ (Fin 3) :=
      fun j => EuclideanSpace.basisFun (Fin 3) ℂ (Fin.castLE (by norm_num) j)
    let v : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
      fun j => EuclideanSpace.basisFun (Fin 3) ℂ (Fin.castLE (by norm_num) j)
    (∀ k, (1 / 2 : ℝ) * S (hH k) finrank_euclideanSpace_fin 1 +
        (1 / 2 : ℝ) * S (hH k) finrank_euclideanSpace_fin 2 ≤
      (1 / 2 : ℝ) * (LinearMap.trace ℂ _ (specProj v₁ ∘ₗ H k)).re +
        (1 / 2 : ℝ) * (LinearMap.trace ℂ _ (specProj v ∘ₗ H k)).re) ∧
    (1 / 2 : ℝ) * (LinearMap.trace ℂ _ (specProj v₁ ∘ₗ H 0)).re +
        (1 / 2 : ℝ) * (LinearMap.trace ℂ _ (specProj v ∘ₗ H 0)).re =
      (1 / 2 : ℝ) * S (hH 0) finrank_euclideanSpace_fin 1 +
        (1 / 2 : ℝ) * S (hH 0) finrank_euclideanSpace_fin 2 := by
  intro H hH v₁ v
  have hE : eigAsc (hH 0) finrank_euclideanSpace_fin = dfam 0 :=
    eigAsc_eq_of_basis _ _ (EuclideanSpace.basisFun (Fin 3) ℂ) _ dfam0_mono
      (toEuclideanLin_diag_basisFun (dfam 0))
  refine family_combination H hH finrank_euclideanSpace_fin (by norm_num : 2 ≤ 3)
    (by norm_num : 1 ≤ 3) 0
    ((EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.comp _
      (Fin.castLE_injective (by norm_num : 1 ≤ 3))) ?_
    ((EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.comp _
      (Fin.castLE_injective (by norm_num : 2 ≤ 3))) ?_
    _ _ (by norm_num) (by norm_num)
  · intro j; rw [hE]; exact toEuclideanLin_diag_basisFun (dfam 0) _
  · intro j; rw [hE]; exact toEuclideanLin_diag_basisFun (dfam 0) _

end Qgeo.KyFan

#print axioms Qgeo.KyFan.scalar_kyFan
#print axioms Qgeo.KyFan.kyFan_of_basis
#print axioms Qgeo.KyFan.kyFan
#print axioms Qgeo.KyFan.im_trace_comp
#print axioms Qgeo.KyFan.kyFan_eq
#print axioms Qgeo.KyFan.spectral_choice_exists
#print axioms Qgeo.KyFan.rayleigh
#print axioms Qgeo.KyFan.kyFan_top
#print axioms Qgeo.KyFan.eigAsc_eq_of_basis
#print axioms Qgeo.KyFan.family_touch
#print axioms Qgeo.KyFan.family_combination
#print axioms Qgeo.KyFan.kyFan_matrix
#print axioms Qgeo.KyFan.kyFan_matrix_eq
#print axioms Qgeo.KyFan.instance_3x3
#print axioms Qgeo.KyFan.degenerate_instance
#print axioms Qgeo.KyFan.family_instance
