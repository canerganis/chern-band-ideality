import Mathlib

/-!
# Theorem S: the algebraic, measure theoretic and conditional parts of the proof

Paper: `qgeo/paper/app_rigidity.tex`, "Proof of Theorem thm:S", lines 438 to 503, with
Lemma `appR:P` (lines 181 to 191, display `appR:eq:projmean`).

Setting: a finite dimensional complex inner product space `E` (the paper's `ℂ^N`), inner product
conjugate linear in the first slot (Mathlib's convention, the paper's `⟨·,·⟩`).
`â, b̂` are orthonormal (`a b` below), `e_∞` is `e`, the plane `Π*` is `span ℂ {u¹, u²}` and
`p_{Π*}` is Mathlib's orthogonal projection `starProjection` onto it.

What is proved here:
* Step 1 (lines 442 to 450): the four identities after the display of `Θ` (`step1`).
* Step 4 (lines 495 to 501): the decomposition of `e_∞`, the trichotomy, the three data with the
  stated values of `κ̄₀, ⟨u²,b̂⟩, B, ⟨u²,e_∞⟩, |p_{Π*} e_∞|², Θ` (`case1`, `case2`, `case3`), and
  `Θ → ∞` as `|t| → ∞` in Cases 2 and 3 (`case2_unbounded`, `case3_unbounded`).
* The selection (lines 469 to 473) on a probability space (`selection`), with the paper's `K`.
* The conclusion of the proof as a conditional statement (`conclusion`, line 503) and the last
  line `liminf T Λ² ≥ 1/π` (`final_line`), with sharpness witnesses.
* The Beta fact of line 475 (`beta_integrable`).
* Extra: for `e_∞ = x b̂`, `|x| = 1`, every datum has `Θ ≤ 1` (`theta_le_one_of_bg_b`), so the
  Claim with `ℓ = 1/(2π)` is consistent and the conditional bound is attained.

What stays on paper: the Claim `ℓ ≥ Θ/(2π)` (Steps 2 and 3: Stokes, convergence, Vitali),
Lemma `appR:P` itself (the mean bound `appR:eq:projmean`, the null exceptional set, and
measurability of `Π ↦ T(n_Π)`), Proposition `appR:bubble`, and the compactness arguments.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Qgeo.SelectionS

noncomputable section

/-! ## Part 1. Inner product algebra (Steps 1 and 4) -/

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `p_{Π*}`: the orthogonal projection onto `Π* = span ℂ {u¹, u²}` (Mathlib's `starProjection`). -/
def pStar (u1 u2 : E) : E →L[ℂ] E := (Submodule.span ℂ ({u1, u2} : Set E)).starProjection

lemma norm_one_of_inner {x : E} (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have h3 : ‖x‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, h]
    simp
  nlinarith [norm_nonneg x]

/-- Pythagoras for an orthonormal pair. -/
lemma norm_sq_comb {f g : E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℂ = 0) (α β : ℂ) :
    ‖α • f + β • g‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  have h0 : ⟪α • f, β • g⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, hfg]; ring
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h0
  rw [show ‖α • f + β • g‖ ^ 2 = ‖α • f + β • g‖ * ‖α • f + β • g‖ from sq _, h, norm_smul,
    norm_smul, hf, hg]
  ring

lemma comb_eq_zero {f g : E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℂ = 0) {α β : ℂ}
    (h : α • f + β • g = 0) : α = 0 ∧ β = 0 := by
  have hff := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hf
  have hgg := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hg
  have hgf : ⟪g, f⟫_ℂ = 0 := inner_eq_zero_symm.1 hfg
  have h1 := congrArg (fun w => ⟪f, w⟫_ℂ) h
  have h2 := congrArg (fun w => ⟪g, w⟫_ℂ) h
  simp only [inner_add_right, inner_smul_right, hff, hgg, hfg, hgf, inner_zero_right, mul_one,
    mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- A vector of `Π₀ = span(â, b̂)` orthogonal to `â` and `b̂` is zero. -/
lemma span_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {v : E}
    (hv : v ∈ Submodule.span ℂ ({a, b} : Set E)) (h1 : ⟪a, v⟫_ℂ = 0) (h2 : ⟪b, v⟫_ℂ = 0) :
    v = 0 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hv
  obtain ⟨hα, hβ⟩ : α = 0 ∧ β = 0 := by
    have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
    have hbb := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hb
    have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hab
    simp only [inner_add_right, inner_smul_right, haa, hbb, hab, hba, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  rw [hα, hβ, zero_smul, zero_smul, add_zero]

/-- The projection onto `Π*` in the orthonormal basis `(u¹, u²)`. -/
lemma pStar_apply {u1 u2 : E} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h12 : ⟪u1, u2⟫_ℂ = 0) (v : E) :
    pStar u1 u2 v = ⟪u1, v⟫_ℂ • u1 + ⟪u2, v⟫_ℂ • u2 := by
  have h11 := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) h1
  have h22 := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) h2
  have h21 : ⟪u2, u1⟫_ℂ = 0 := inner_eq_zero_symm.1 h12
  unfold pStar
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · intro w hw
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 hw
    simp only [inner_add_right, inner_smul_right, inner_sub_left, inner_add_left,
      inner_smul_left, h11, h22, h12, h21, inner_conj_symm]
    ring

lemma norm_sq_pStar {u1 u2 : E} (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h12 : ⟪u1, u2⟫_ℂ = 0) (v : E) :
    ‖pStar u1 u2 v‖ ^ 2 = ‖⟪u1, v⟫_ℂ‖ ^ 2 + ‖⟪u2, v⟫_ℂ‖ ^ 2 := by
  rw [pStar_apply h1 h2 h12]
  exact norm_sq_comb h1 h2 h12 _ _

/-- A projection datum (line 442): `(u¹, u²)` orthonormal, `Π* = span(u¹,u²)`, and (g1), (g2),
(g3). (g3) is injectivity of `p_{Π*}` on `Π₀ = span(â, b̂)`, stated as trivial kernel. -/
structure IsDatum (a b e u1 u2 : E) : Prop where
  norm1 : ‖u1‖ = 1
  norm2 : ‖u2‖ = 1
  orth : ⟪u1, u2⟫_ℂ = 0
  g1 : ⟪u2, b⟫_ℂ ≠ 0
  g2 : ⟪u2, e⟫_ℂ ≠ 0
  g3 : ∀ v ∈ Submodule.span ℂ ({a, b} : Set E), pStar u1 u2 v = 0 → v = 0

/-- `κ̄₀ = -⟨u²,â⟩/⟨u²,b̂⟩` (line 446). -/
def kbar0 (a b u2 : E) : ℂ := -⟪u2, a⟫_ℂ / ⟪u2, b⟫_ℂ

/-- `A = ⟨u¹,b̂⟩/⟨u²,b̂⟩` (line 446). -/
def coefA (b u1 u2 : E) : ℂ := ⟪u1, b⟫_ℂ / ⟪u2, b⟫_ℂ

/-- `B = ⟨u¹, â + κ̄₀ b̂⟩/⟨u²,b̂⟩` (line 446). -/
def coefB (a b u1 u2 : E) : ℂ := ⟪u1, a + kbar0 a b u2 • b⟫_ℂ / ⟪u2, b⟫_ℂ

/-- `w_bg = ⟨u¹,e_∞⟩/⟨u²,e_∞⟩` (line 446). -/
def wbg (e u1 u2 : E) : ℂ := ⟪u1, e⟫_ℂ / ⟪u2, e⟫_ℂ

/-- `Θ = |B|² |⟨u²,e_∞⟩|⁴ / |p_{Π*} e_∞|²` (line 448). -/
def Theta (a b e u1 u2 : E) : ℝ :=
  ‖coefB a b u1 u2‖ ^ 2 * ‖⟪u2, e⟫_ℂ‖ ^ 4 / ‖pStar u1 u2 e‖ ^ 2

lemma step1_factor (a b u2 : E) (hg1 : ⟪u2, b⟫_ℂ ≠ 0) (z : ℂ) :
    ⟪u2, a + z • b⟫_ℂ = (z - kbar0 a b u2) * ⟪u2, b⟫_ℂ := by
  rw [kbar0, inner_add_right, inner_smul_right, sub_mul, div_mul_cancel₀ _ hg1]
  ring

lemma step1_B_ne_zero {a b e u1 u2 : E} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hd : IsDatum a b e u1 u2) : coefB a b u1 u2 ≠ 0 := by
  have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
  have hmem : a + kbar0 a b u2 • b ∈ Submodule.span ℂ ({a, b} : Set E) :=
    Submodule.mem_span_pair.2 ⟨1, kbar0 a b u2, by rw [one_smul]⟩
  have hne : a + kbar0 a b u2 • b ≠ 0 := by
    intro h
    have h1 := congrArg (fun w => ⟪a, w⟫_ℂ) h
    simp only [inner_add_right, inner_smul_right, haa, hab, mul_zero, add_zero,
      inner_zero_right] at h1
    exact one_ne_zero h1
  have h2 : ⟪u2, a + kbar0 a b u2 • b⟫_ℂ = 0 := by
    rw [step1_factor a b u2 hd.g1, sub_self, zero_mul]
  have hp : pStar u1 u2 (a + kbar0 a b u2 • b) ≠ 0 := fun h => hne (hd.g3 _ hmem h)
  rw [pStar_apply hd.norm1 hd.norm2 hd.orth, h2, zero_smul, add_zero] at hp
  rw [coefB]
  refine div_ne_zero (fun h => hp ?_) hd.g1
  rw [h, zero_smul]

lemma step1_mobius (a b u1 u2 : E) (hg1 : ⟪u2, b⟫_ℂ ≠ 0) (z : ℂ) (hz : z ≠ kbar0 a b u2) :
    ⟪u1, a + z • b⟫_ℂ / ⟪u2, a + z • b⟫_ℂ =
      coefA b u1 u2 + coefB a b u1 u2 / (z - kbar0 a b u2) := by
  have hz' : z - kbar0 a b u2 ≠ 0 := sub_ne_zero.2 hz
  have e1 : ⟪u1, a + z • b⟫_ℂ =
      ⟪u1, a + kbar0 a b u2 • b⟫_ℂ + (z - kbar0 a b u2) * ⟪u1, b⟫_ℂ := by
    simp only [inner_add_right, inner_smul_right]; ring
  rw [step1_factor a b u2 hg1, e1, coefA, coefB]
  field_simp
  ring

lemma step1_wbg (e u1 u2 : E) (h1 : ‖u1‖ = 1) (h2 : ‖u2‖ = 1) (h12 : ⟪u1, u2⟫_ℂ = 0)
    (hg2 : ⟪u2, e⟫_ℂ ≠ 0) :
    1 + ‖wbg e u1 u2‖ ^ 2 = ‖pStar u1 u2 e‖ ^ 2 / ‖⟪u2, e⟫_ℂ‖ ^ 2 := by
  have hn : ‖⟪u2, e⟫_ℂ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg2)
  rw [norm_sq_pStar h1 h2 h12, wbg, norm_div, div_pow, eq_div_iff hn, add_mul, one_mul,
    div_mul_cancel₀ _ hn]
  ring

/-- **Step 1** (`app_rigidity.tex` lines 446 to 450). For orthonormal `â, b̂` and a projection
datum: `⟨u², â + κ̄ b̂⟩ = (κ̄ − κ̄₀)⟨u², b̂⟩`; `B ≠ 0`; the Möbius form
`⟨u¹, â + κ̄ b̂⟩/⟨u², â + κ̄ b̂⟩ = A + B/(κ̄ − κ̄₀)` (for `κ̄ ≠ κ̄₀`, the pole, which the paper leaves
implicit); and `1 + |w_bg|² = |p_{Π*} e_∞|²/|⟨u², e_∞⟩|²`. The variable `z` is the paper's `κ̄`. -/
theorem step1 {a b e u1 u2 : E} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hd : IsDatum a b e u1 u2) :
    (∀ z : ℂ, ⟪u2, a + z • b⟫_ℂ = (z - kbar0 a b u2) * ⟪u2, b⟫_ℂ) ∧
    coefB a b u1 u2 ≠ 0 ∧
    (∀ z : ℂ, z ≠ kbar0 a b u2 →
      ⟪u1, a + z • b⟫_ℂ / ⟪u2, a + z • b⟫_ℂ =
        coefA b u1 u2 + coefB a b u1 u2 / (z - kbar0 a b u2)) ∧
    1 + ‖wbg e u1 u2‖ ^ 2 = ‖pStar u1 u2 e‖ ^ 2 / ‖⟪u2, e⟫_ℂ‖ ^ 2 :=
  ⟨step1_factor a b u2 hd.g1, step1_B_ne_zero ha hab hd,
    step1_mobius a b u1 u2 hd.g1, step1_wbg e u1 u2 hd.norm1 hd.norm2 hd.orth hd.g2⟩

/-! ### Rotated orthonormal pairs (used in Cases 2 and 3) -/

/-- `(f + τ̄ g)/s`. -/
def rot1 (f g : E) (τ : ℂ) (s : ℝ) : E := ((s : ℂ))⁻¹ • (f + conj τ • g)

/-- `(g − τ f)/s`. -/
def rot2 (f g : E) (τ : ℂ) (s : ℝ) : E := ((s : ℂ))⁻¹ • (g - τ • f)

lemma inner_rot1 (f g x : E) (τ : ℂ) (s : ℝ) :
    ⟪rot1 f g τ s, x⟫_ℂ = (s : ℂ)⁻¹ * (⟪f, x⟫_ℂ + τ * ⟪g, x⟫_ℂ) := by
  rw [rot1, inner_smul_left, inner_add_left, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    starRingEnd_self_apply]

lemma inner_rot2 (f g x : E) (τ : ℂ) (s : ℝ) :
    ⟪rot2 f g τ s, x⟫_ℂ = (s : ℂ)⁻¹ * (⟪g, x⟫_ℂ - conj τ * ⟪f, x⟫_ℂ) := by
  rw [rot2, inner_smul_left, inner_sub_left, inner_smul_left, map_inv₀, Complex.conj_ofReal]

lemma inner_rot1_right (f g x : E) (τ : ℂ) (s : ℝ) :
    ⟪x, rot1 f g τ s⟫_ℂ = (s : ℂ)⁻¹ * (⟪x, f⟫_ℂ + conj τ * ⟪x, g⟫_ℂ) := by
  rw [rot1, inner_smul_right, inner_add_right, inner_smul_right]

lemma inner_rot2_right (f g x : E) (τ : ℂ) (s : ℝ) :
    ⟪x, rot2 f g τ s⟫_ℂ = (s : ℂ)⁻¹ * (⟪x, g⟫_ℂ - τ * ⟪x, f⟫_ℂ) := by
  rw [rot2, inner_smul_right, inner_sub_right, inner_smul_right]

lemma sigma_rel {τ : ℂ} {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 + ‖τ‖ ^ 2) :
    ((s : ℂ)⁻¹) ^ 2 * (1 + τ * conj τ) = 1 := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsC : (s : ℂ) ^ 2 = 1 + τ * conj τ := by
    rw [Complex.mul_conj']; exact_mod_cast hs2
  rw [← hsC, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]

lemma rot_orthonormal {f g : E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℂ = 0) {τ : ℂ}
    {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 + ‖τ‖ ^ 2) :
    ‖rot1 f g τ s‖ = 1 ∧ ‖rot2 f g τ s‖ = 1 ∧ ⟪rot1 f g τ s, rot2 f g τ s⟫_ℂ = 0 := by
  have hff := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hf
  have hgg := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hg
  have hgf : ⟪g, f⟫_ℂ = 0 := inner_eq_zero_symm.1 hfg
  have hσ := sigma_rel hs hs2
  refine ⟨norm_one_of_inner ?_, norm_one_of_inner ?_, ?_⟩
  · simp only [inner_rot1, inner_rot1_right, hff, hgg, hfg, hgf]
    linear_combination hσ
  · simp only [inner_rot2, inner_rot2_right, hff, hgg, hfg, hgf]
    linear_combination hσ
  · simp only [inner_rot1, inner_rot2_right, hff, hgg, hfg, hgf]
    ring

/-- The rotated pair spans the same plane: `p_{span(rot1,rot2)} x = ⟨f,x⟩ f + ⟨g,x⟩ g`. -/
lemma rot_pStar {f g : E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℂ = 0) {τ : ℂ}
    {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 + ‖τ‖ ^ 2) (x : E) :
    pStar (rot1 f g τ s) (rot2 f g τ s) x = ⟪f, x⟫_ℂ • f + ⟪g, x⟫_ℂ • g := by
  obtain ⟨n1, n2, o12⟩ := rot_orthonormal hf hg hfg hs hs2
  have hσ := sigma_rel hs hs2
  rw [pStar_apply n1 n2 o12, inner_rot1, inner_rot2, rot1, rot2]
  linear_combination (norm := module) hσ • (⟪f, x⟫_ℂ • f + ⟪g, x⟫_ℂ • g)

lemma rot_g3 {f g a b : E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ⟪f, g⟫_ℂ = 0) {τ : ℂ}
    {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 + ‖τ‖ ^ 2)
    (hzero : ∀ v ∈ Submodule.span ℂ ({a, b} : Set E), ⟪f, v⟫_ℂ = 0 → ⟪g, v⟫_ℂ = 0 → v = 0) :
    ∀ v ∈ Submodule.span ℂ ({a, b} : Set E), pStar (rot1 f g τ s) (rot2 f g τ s) v = 0 →
      v = 0 := by
  intro v hv hp
  rw [rot_pStar hf hg hfg hs hs2] at hp
  obtain ⟨h1, h2⟩ := comb_eq_zero hf hg hfg hp
  exact hzero v hv h1 h2

/-! ### Step 4: decomposition and the three cases -/

/-- `v_⊥ = e − ⟨â,e⟩ â − ⟨b̂,e⟩ b̂` (line 495). -/
def vperp (a b e : E) : E := e - ⟪a, e⟫_ℂ • a - ⟪b, e⟫_ℂ • b

/-- Line 495: `e_∞ = x_a â + x_b b̂ + v_⊥` with `x_a = ⟨â,e⟩`, `x_b = ⟨b̂,e⟩`, `v_⊥ ⊥ Π₀`, and
`|x_a|² + |x_b|² + |v_⊥|² = 1` for unit `e_∞`. -/
theorem step4_decomp {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E) :
    e = ⟪a, e⟫_ℂ • a + ⟪b, e⟫_ℂ • b + vperp a b e ∧ ⟪a, vperp a b e⟫_ℂ = 0 ∧
    ⟪b, vperp a b e⟫_ℂ = 0 ∧
    (‖e‖ = 1 → ‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2 + ‖vperp a b e‖ ^ 2 = 1) := by
  have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
  have hbb := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hb
  have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hab
  have h1 : e = ⟪a, e⟫_ℂ • a + ⟪b, e⟫_ℂ • b + vperp a b e := by rw [vperp]; abel
  have h2 : ⟪a, vperp a b e⟫_ℂ = 0 := by
    rw [vperp, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, haa, hab]
    ring
  have h3 : ⟪b, vperp a b e⟫_ℂ = 0 := by
    rw [vperp, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hba, hbb]
    ring
  refine ⟨h1, h2, h3, fun he => ?_⟩
  have hcomb : ⟪⟪a, e⟫_ℂ • a + ⟪b, e⟫_ℂ • b, vperp a b e⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, h2, h3]; ring
  have hP := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hcomb
  rw [← h1, he] at hP
  have hc := norm_sq_comb ha hb hab (⟪a, e⟫_ℂ) (⟪b, e⟫_ℂ)
  simp only [← sq] at hP
  linarith

/-- Line 495: the three cases cover all possibilities; in the first, `e_∞ = x_b b̂`, `|x_b| = 1`. -/
theorem step4_cases {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E)
    (he : ‖e‖ = 1) :
    ((⟪a, e⟫_ℂ = 0 ∧ vperp a b e = 0) ∧ e = ⟪b, e⟫_ℂ • b ∧ ‖⟪b, e⟫_ℂ‖ = 1) ∨
    ⟪a, e⟫_ℂ ≠ 0 ∨ (⟪a, e⟫_ℂ = 0 ∧ vperp a b e ≠ 0) := by
  obtain ⟨h1, -, -, hn⟩ := step4_decomp ha hb hab e
  by_cases hxa : ⟪a, e⟫_ℂ = 0
  · by_cases hv : vperp a b e = 0
    · left
      refine ⟨⟨hxa, hv⟩, ?_, ?_⟩
      · conv_lhs => rw [h1]
        rw [hxa, hv, zero_smul, zero_add, add_zero]
      · have := hn he
        rw [hxa, hv, norm_zero, norm_zero] at this
        nlinarith [norm_nonneg (⟪b, e⟫_ℂ)]
    · exact Or.inr (Or.inr ⟨hxa, hv⟩)
  · exact Or.inr (Or.inl hxa)

/-- `ĉ = v_⊥ / |v_⊥|` (line 495). -/
def chat (a b e : E) : E := ((‖vperp a b e‖ : ℂ))⁻¹ • vperp a b e

/-- Line 495: for `v_⊥ ≠ 0`, `ĉ` is a unit vector orthogonal to `Π₀` with `⟨ĉ,e_∞⟩ = x_c`, and
in Case 3 (`x_a = 0`) `e_∞ = x_b b̂ + x_c ĉ`. -/
theorem step4_chat {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E)
    (hv : vperp a b e ≠ 0) :
    ‖chat a b e‖ = 1 ∧ ⟪a, chat a b e⟫_ℂ = 0 ∧ ⟪b, chat a b e⟫_ℂ = 0 ∧
    ⟪chat a b e, e⟫_ℂ = (‖vperp a b e‖ : ℂ) ∧
    (⟪a, e⟫_ℂ = 0 → e = ⟪b, e⟫_ℂ • b + (‖vperp a b e‖ : ℂ) • chat a b e) := by
  obtain ⟨h1, h2, h3, -⟩ := step4_decomp ha hb hab e
  have hn0 : ‖vperp a b e‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hn : (‖vperp a b e‖ : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hve : ⟪vperp a b e, e⟫_ℂ = ⟪vperp a b e, vperp a b e⟫_ℂ := by
    calc ⟪vperp a b e, e⟫_ℂ
        = ⟪vperp a b e, ⟪a, e⟫_ℂ • a + ⟪b, e⟫_ℂ • b + vperp a b e⟫_ℂ :=
          congrArg (fun w => ⟪vperp a b e, w⟫_ℂ) h1
      _ = ⟪vperp a b e, vperp a b e⟫_ℂ := by
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
            inner_eq_zero_symm.1 h2, inner_eq_zero_symm.1 h3]
          ring
  have hsm : (‖vperp a b e‖ : ℂ) • chat a b e = vperp a b e := by
    rw [chat, smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨?_, ?_, ?_, ?_, fun hxa => ?_⟩
  · rw [chat, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn0]
  · rw [chat, inner_smul_right, h2, mul_zero]
  · rw [chat, inner_smul_right, h3, mul_zero]
  · rw [chat, inner_smul_left, hve, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal,
      sq, ← mul_assoc]
    have key : ∀ z : ℂ, z ≠ 0 → z⁻¹ * z * z = z := fun z hz => by rw [inv_mul_cancel₀ hz, one_mul]
    exact key _ (by simpa using hv)
  · rw [hsm]
    conv_lhs => rw [h1]
    rw [hxa, zero_smul, zero_add]

/-- **Case 1** (line 497): `P_∞ = [b̂]`, i.e. `e_∞ = x b̂` with `|x| = 1`. The datum
`Π* = Π₀, u¹ = â, u² = b̂` satisfies (g1) to (g3), `κ̄₀ = 0`, `A = 0`, `B = 1`, `Θ = 1`. -/
theorem case1 {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (x : ℂ)
    (hx : ‖x‖ = 1) :
    IsDatum a b (x • b) a b ∧ kbar0 a b b = 0 ∧ coefA b a b = 0 ∧ coefB a b a b = 1 ∧
    Theta a b (x • b) a b = 1 := by
  have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
  have hbb := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hb
  have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hab
  have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; exact zero_ne_one hx
  have hk : kbar0 a b b = 0 := by rw [kbar0, hba, neg_zero, zero_div]
  have hB : coefB a b a b = 1 := by rw [coefB, hk, zero_smul, add_zero, haa, hbb, div_one]
  refine ⟨⟨ha, hb, hab, by rw [hbb]; exact one_ne_zero, ?_, ?_⟩, hk, ?_, hB, ?_⟩
  · rw [inner_smul_right, hbb, mul_one]; exact hx0
  · intro v hv hp
    rw [pStar_apply ha hb hab] at hp
    obtain ⟨h1, h2⟩ := comb_eq_zero ha hb hab hp
    exact span_zero ha hb hab hv h1 h2
  · rw [coefA, hab, zero_div]
  · rw [Theta, hB, norm_sq_pStar ha hb hab, inner_smul_right, inner_smul_right, hab, hbb,
      mul_zero, mul_one, norm_zero, hx, norm_one]
    norm_num

/-- `(1 + |t|²)^{1/2}`. -/
def sc2 (t : ℂ) : ℝ := Real.sqrt (1 + ‖t‖ ^ 2)

/-- Case 2 datum: `u¹ = (â + t̄ b̂)/(1+|t|²)^{1/2}` (line 499). -/
def u1c2 (a b : E) (t : ℂ) : E := rot1 a b t (sc2 t)

/-- Case 2 datum: `u² = (b̂ − t â)/(1+|t|²)^{1/2}` (line 499). -/
def u2c2 (a b : E) (t : ℂ) : E := rot2 a b t (sc2 t)

lemma sc2_pos (t : ℂ) : 0 < sc2 t := Real.sqrt_pos.2 (by positivity)

lemma sc2_sq (t : ℂ) : sc2 t ^ 2 = 1 + ‖t‖ ^ 2 :=
  Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖t‖ ^ 2)

/-- **Case 2** (line 499), for any `e_∞` and any `t` with `x_b − t̄ x_a ≠ 0`
(`x_a = ⟨â,e⟩, x_b = ⟨b̂,e⟩`): `(Π₀, u¹, u²)` is a projection datum with `κ̄₀ = t̄` (so `κ₀ = t`),
`⟨u²,b̂⟩ = (1+|t|²)^{-1/2}`, `B = 1 + |t|²`, `⟨u²,e_∞⟩ = (x_b − t̄x_a)(1+|t|²)^{-1/2}`,
`|p_{Π*}e_∞|² = |x_a|² + |x_b|²`, and `Θ = |x_b − t̄x_a|⁴/(|x_a|²+|x_b|²)`. -/
theorem case2 {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E) (t : ℂ)
    (ht : ⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ ≠ 0) :
    IsDatum a b e (u1c2 a b t) (u2c2 a b t) ∧
    kbar0 a b (u2c2 a b t) = conj t ∧
    ⟪u2c2 a b t, b⟫_ℂ = ((sc2 t : ℂ))⁻¹ ∧
    coefB a b (u1c2 a b t) (u2c2 a b t) = ((1 + ‖t‖ ^ 2 : ℝ) : ℂ) ∧
    ⟪u2c2 a b t, e⟫_ℂ = (⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ) * ((sc2 t : ℂ))⁻¹ ∧
    ‖pStar (u1c2 a b t) (u2c2 a b t) e‖ ^ 2 = ‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2 ∧
    Theta a b e (u1c2 a b t) (u2c2 a b t) =
      ‖⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ‖ ^ 4 / (‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2) := by
  have hs := sc2_pos t
  have hs2 := sc2_sq t
  have hs0 : (sc2 t : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hσ0 : ((sc2 t : ℂ))⁻¹ ≠ 0 := inv_ne_zero hs0
  have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
  have hbb := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hb
  have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hab
  obtain ⟨n1, n2, o12⟩ := rot_orthonormal ha hb hab hs hs2
  have hu2b : ⟪u2c2 a b t, b⟫_ℂ = ((sc2 t : ℂ))⁻¹ := by
    rw [u2c2, inner_rot2, hbb, hab]; ring
  have hu2a : ⟪u2c2 a b t, a⟫_ℂ = -(((sc2 t : ℂ))⁻¹ * conj t) := by
    rw [u2c2, inner_rot2, hba, haa]; ring
  have hk : kbar0 a b (u2c2 a b t) = conj t := by
    rw [kbar0, hu2a, hu2b, neg_neg, mul_div_cancel_left₀ _ hσ0]
  have hu2e : ⟪u2c2 a b t, e⟫_ℂ = (⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ) * ((sc2 t : ℂ))⁻¹ := by
    rw [u2c2, inner_rot2]; ring
  have hB : coefB a b (u1c2 a b t) (u2c2 a b t) = ((1 + ‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [coefB, hk, hu2b, u1c2, inner_rot1]
    simp only [inner_add_right, inner_smul_right, haa, hab, hba, hbb]
    rw [mul_div_cancel_left₀ _ hσ0]
    push_cast
    rw [← Complex.mul_conj']
    ring
  have hpe : ‖pStar (u1c2 a b t) (u2c2 a b t) e‖ ^ 2 = ‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2 := by
    rw [u1c2, u2c2, rot_pStar ha hb hab hs hs2]
    exact norm_sq_comb ha hb hab _ _
  refine ⟨⟨n1, n2, o12, ?_, ?_, ?_⟩, hk, hu2b, hB, hu2e, hpe, ?_⟩
  · rw [hu2b]; exact hσ0
  · rw [hu2e]; exact mul_ne_zero ht hσ0
  · exact rot_g3 ha hb hab hs hs2 (fun v hv h1 h2 => span_zero ha hb hab hv h1 h2)
  · rw [Theta, hB, hu2e, hpe, Complex.norm_of_nonneg (r := 1 + ‖t‖ ^ 2) (by positivity),
      norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, ← hs2]
    congr 1
    have hinv : sc2 t * (sc2 t)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    linear_combination ‖⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ‖ ^ 4 *
      ((sc2 t * (sc2 t)⁻¹) ^ 3 + (sc2 t * (sc2 t)⁻¹) ^ 2 + sc2 t * (sc2 t)⁻¹ + 1) * hinv

/-- `f̂ = (â + ĉ)/2^{1/2}` (line 501). -/
def fhat (a c : E) : E := ((Real.sqrt 2 : ℂ))⁻¹ • (a + c)

/-- `(1 + 2|t|²)^{1/2}`. -/
def sc3 (t : ℂ) : ℝ := Real.sqrt (1 + 2 * ‖t‖ ^ 2)

/-- Case 3 datum: `u¹ = (f̂ + 2^{1/2} t̄ b̂)/(1+2|t|²)^{1/2}` (line 501), see `u1c3_eq`. -/
def u1c3 (a b c : E) (t : ℂ) : E := rot1 (fhat a c) b ((Real.sqrt 2 : ℂ) * t) (sc3 t)

/-- Case 3 datum: `u² = (b̂ − 2^{1/2} t f̂)/(1+2|t|²)^{1/2}` (line 501). -/
def u2c3 (a b c : E) (t : ℂ) : E := rot2 (fhat a c) b ((Real.sqrt 2 : ℂ) * t) (sc3 t)

lemma u1c3_eq (a b c : E) (t : ℂ) :
    u1c3 a b c t = ((sc3 t : ℂ))⁻¹ • (fhat a c + ((Real.sqrt 2 : ℂ) * conj t) • b) := by
  rw [u1c3, rot1, map_mul, Complex.conj_ofReal]

lemma u2c3_eq (a b c : E) (t : ℂ) :
    u2c3 a b c t = ((sc3 t : ℂ))⁻¹ • (b - ((Real.sqrt 2 : ℂ) * t) • fhat a c) := by
  rw [u2c3, rot2]

lemma sc3_pos (t : ℂ) : 0 < sc3 t := Real.sqrt_pos.2 (by positivity)

lemma sc3_sq (t : ℂ) : sc3 t ^ 2 = 1 + 2 * ‖t‖ ^ 2 :=
  Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 2 * ‖t‖ ^ 2)

lemma sc3_sq' (t : ℂ) : sc3 t ^ 2 = 1 + ‖(Real.sqrt 2 : ℂ) * t‖ ^ 2 := by
  rw [sc3_sq, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Case 3** (line 501). `ĉ` unit, `ĉ ⊥ â, b̂`, `x_a = ⟨â,e⟩ = 0`, `x_c = ⟨ĉ,e⟩` real, and
`x_b − t̄ x_c ≠ 0`. Then `p_{Π*} â = f̂/2^{1/2}`, `p_{Π*} b̂ = b̂`,
`p_{Π*} e_∞ = x_b b̂ + (x_c/2^{1/2}) f̂`; `(Π*, u¹, u²)` is a projection datum with `κ̄₀ = t̄`,
`⟨u²,b̂⟩ = (1+2|t|²)^{-1/2}`, `B = (1+2|t|²)/2^{1/2}`, `⟨u²,e_∞⟩ = (x_b − t̄x_c)(1+2|t|²)^{-1/2}`,
and `Θ = |x_b − t̄x_c|⁴/(2|x_b|² + x_c²)`. Here `Π* = span(u¹,u²)`, whose projection equals the
projection onto `span(f̂, b̂)` (`rot_pStar`). -/
theorem case3 {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (hc : ‖c‖ = 1)
    (hac : ⟪a, c⟫_ℂ = 0) (hbc : ⟪b, c⟫_ℂ = 0) (e : E) (hae : ⟪a, e⟫_ℂ = 0) (xc : ℝ)
    (hce : ⟪c, e⟫_ℂ = xc) (t : ℂ) (ht : ⟪b, e⟫_ℂ - conj t * xc ≠ 0) :
    pStar (u1c3 a b c t) (u2c3 a b c t) a = ((Real.sqrt 2 : ℂ))⁻¹ • fhat a c ∧
    pStar (u1c3 a b c t) (u2c3 a b c t) b = b ∧
    pStar (u1c3 a b c t) (u2c3 a b c t) e =
      ⟪b, e⟫_ℂ • b + ((xc : ℂ) / (Real.sqrt 2 : ℂ)) • fhat a c ∧
    IsDatum a b e (u1c3 a b c t) (u2c3 a b c t) ∧
    kbar0 a b (u2c3 a b c t) = conj t ∧
    ⟪u2c3 a b c t, b⟫_ℂ = ((sc3 t : ℂ))⁻¹ ∧
    coefB a b (u1c3 a b c t) (u2c3 a b c t) = (((1 + 2 * ‖t‖ ^ 2) / Real.sqrt 2 : ℝ) : ℂ) ∧
    ⟪u2c3 a b c t, e⟫_ℂ = (⟪b, e⟫_ℂ - conj t * xc) * ((sc3 t : ℂ))⁻¹ ∧
    Theta a b e (u1c3 a b c t) (u2c3 a b c t) =
      ‖⟪b, e⟫_ℂ - conj t * xc‖ ^ 4 / (2 * ‖⟪b, e⟫_ℂ‖ ^ 2 + xc ^ 2) := by
  -- constants
  have hs := sc3_pos t
  have hs2 := sc3_sq' t
  have hs2' := sc3_sq t
  have hs0 : (sc3 t : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hσ0 : ((sc3 t : ℂ))⁻¹ ≠ 0 := inv_ne_zero hs0
  have hr0' : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr0 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hr0'
  have hr2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hρ : (((Real.sqrt 2 : ℂ))⁻¹) ^ 2 * 2 = 1 := by
    rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr0)]
  have hrr : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hr0
  -- inner products of the basic vectors
  have haa := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) ha
  have hbb := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hb
  have hcc := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hc
  have hba : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hab
  have hca : ⟪c, a⟫_ℂ = 0 := inner_eq_zero_symm.1 hac
  have hcb : ⟪c, b⟫_ℂ = 0 := inner_eq_zero_symm.1 hbc
  have hff : ⟪fhat a c, fhat a c⟫_ℂ = 1 := by
    simp only [fhat, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, haa,
      hac, hca, hcc, map_inv₀, Complex.conj_ofReal]
    linear_combination hρ
  have hfn : ‖fhat a c‖ = 1 := norm_one_of_inner hff
  have hfb : ⟪fhat a c, b⟫_ℂ = 0 := by
    simp only [fhat, inner_smul_left, inner_add_left, hab, hcb, add_zero, mul_zero]
  have hfa : ⟪fhat a c, a⟫_ℂ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    simp only [fhat, inner_smul_left, inner_add_left, haa, hca, add_zero, mul_one, map_inv₀,
      Complex.conj_ofReal]
  have hfe : ⟪fhat a c, e⟫_ℂ = ((Real.sqrt 2 : ℂ))⁻¹ * xc := by
    simp only [fhat, inner_smul_left, inner_add_left, hae, hce, zero_add, map_inv₀,
      Complex.conj_ofReal]
  have hconj : conj ((Real.sqrt 2 : ℂ) * t) = (Real.sqrt 2 : ℂ) * conj t := by
    rw [map_mul, Complex.conj_ofReal]
  have hpst := rot_pStar hfn hb hfb hs hs2 (τ := (Real.sqrt 2 : ℂ) * t)
  -- the projections
  have hpa : pStar (u1c3 a b c t) (u2c3 a b c t) a = ((Real.sqrt 2 : ℂ))⁻¹ • fhat a c := by
    rw [u1c3, u2c3, hpst, hfa, hba, zero_smul, add_zero]
  have hpb : pStar (u1c3 a b c t) (u2c3 a b c t) b = b := by
    rw [u1c3, u2c3, hpst, hfb, hbb, zero_smul, zero_add, one_smul]
  have hpe : pStar (u1c3 a b c t) (u2c3 a b c t) e =
      ⟪b, e⟫_ℂ • b + ((xc : ℂ) / (Real.sqrt 2 : ℂ)) • fhat a c := by
    rw [u1c3, u2c3, hpst, hfe, div_eq_inv_mul, add_comm]
  -- the datum quantities
  have hu2b : ⟪u2c3 a b c t, b⟫_ℂ = ((sc3 t : ℂ))⁻¹ := by
    rw [u2c3, inner_rot2, hbb, hfb]; ring
  have hu2a : ⟪u2c3 a b c t, a⟫_ℂ = -(((sc3 t : ℂ))⁻¹ * conj t) := by
    rw [u2c3, inner_rot2, hba, hfa, hconj]
    linear_combination (-(((sc3 t : ℂ))⁻¹ * conj t)) * hrr
  have hk : kbar0 a b (u2c3 a b c t) = conj t := by
    rw [kbar0, hu2a, hu2b, neg_neg, mul_div_cancel_left₀ _ hσ0]
  have hu2e : ⟪u2c3 a b c t, e⟫_ℂ = (⟪b, e⟫_ℂ - conj t * xc) * ((sc3 t : ℂ))⁻¹ := by
    rw [u2c3, inner_rot2, hfe, hconj]
    linear_combination (-(((sc3 t : ℂ))⁻¹ * conj t * xc)) * hrr
  have hB : coefB a b (u1c3 a b c t) (u2c3 a b c t) =
      (((1 + 2 * ‖t‖ ^ 2) / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [coefB, hk, hu2b, u1c3, inner_rot1]
    simp only [inner_add_right, inner_smul_right, hfa, hfb, hba, hbb]
    rw [mul_div_cancel_left₀ _ hσ0]
    push_cast
    rw [← Complex.mul_conj']
    linear_combination t * conj t * ((Real.sqrt 2 : ℂ))⁻¹ * hr2 -
      t * conj t * (Real.sqrt 2 : ℂ) * hrr
  have hpe2 : ‖pStar (u1c3 a b c t) (u2c3 a b c t) e‖ ^ 2 = xc ^ 2 / 2 + ‖⟪b, e⟫_ℂ‖ ^ 2 := by
    rw [u1c3, u2c3, hpst, norm_sq_comb hfn hb hfb, hfe, norm_mul, norm_inv,
      Complex.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_real, Real.norm_eq_abs, mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    ring
  refine ⟨hpa, hpb, hpe, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hk, hu2b, hB, hu2e, ?_⟩
  · exact (rot_orthonormal hfn hb hfb hs hs2).1
  · exact (rot_orthonormal hfn hb hfb hs hs2).2.1
  · exact (rot_orthonormal hfn hb hfb hs hs2).2.2
  · rw [hu2b]; exact hσ0
  · rw [hu2e]; exact mul_ne_zero ht hσ0
  · refine rot_g3 hfn hb hfb hs hs2 (fun v hv h1 h2 => ?_)
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hv
    simp only [fhat, inner_smul_left, inner_add_left, inner_add_right, inner_smul_right, haa,
      hab, hca, hcb, hba, hbb, mul_one, mul_zero, add_zero, zero_add, map_inv₀,
      Complex.conj_ofReal] at h1 h2
    have hα : α = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · first | exact h | exact absurd h (inv_ne_zero hr0)
      · first | exact h | exact absurd h (inv_ne_zero hr0)
    rw [hα, h2, zero_smul, zero_smul, add_zero]
  · rw [Theta, hB, hu2e, hpe2,
      Complex.norm_of_nonneg (r := (1 + 2 * ‖t‖ ^ 2) / Real.sqrt 2) (by positivity),
      norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, ← hs2']
    have hinv : sc3 t * (sc3 t)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have hnum : (sc3 t ^ 2 / Real.sqrt 2) ^ 2 * (‖⟪b, e⟫_ℂ - conj t * xc‖ * (sc3 t)⁻¹) ^ 4 =
        ‖⟪b, e⟫_ℂ - conj t * xc‖ ^ 4 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linear_combination (‖⟪b, e⟫_ℂ - conj t * xc‖ ^ 4 / 2) *
        ((sc3 t * (sc3 t)⁻¹) ^ 3 + (sc3 t * (sc3 t)⁻¹) ^ 2 + sc3 t * (sc3 t)⁻¹ + 1) * hinv
    rw [hnum, div_div]
    congr 1
    ring

/-! ### `Θ → ∞` as `|t| → ∞` in Cases 2 and 3 -/

lemma far (x y : ℂ) (hy : y ≠ 0) (L : ℝ) : ∃ R : ℝ, ∀ t : ℂ, R < ‖t‖ → L < ‖x - conj t * y‖ := by
  refine ⟨(L + ‖x‖) / ‖y‖, fun t ht => ?_⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : L + ‖x‖ < ‖t‖ * ‖y‖ := by rwa [div_lt_iff₀ hy'] at ht
  have h2 : ‖conj t * y‖ - ‖x‖ ≤ ‖x - conj t * y‖ := by
    have := norm_sub_norm_le (conj t * y) x
    rwa [norm_sub_rev] at this
  rw [norm_mul, Complex.norm_conj] at h2
  linarith

lemma big_quartic {D M z : ℝ} (hD : 0 < D) (hz : |M * D| + 1 < z) : M < z ^ 4 / D := by
  rw [lt_div_iff₀ hD]
  have h1 : 1 ≤ z := by linarith [abs_nonneg (M * D)]
  have h3 : (1 : ℝ) ≤ z ^ 3 := one_le_pow₀ h1
  have h4 : z ≤ z ^ 4 := by nlinarith
  linarith [le_abs_self (M * D)]

/-- **Case 2, `Θ → ∞`** (line 499): if `x_a ≠ 0`, for every `M` the Case 2 datum with `|t|`
large is a projection datum with `Θ > M`. -/
theorem case2_unbounded {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E)
    (hxa : ⟪a, e⟫_ℂ ≠ 0) (M : ℝ) :
    ∃ R : ℝ, ∀ t : ℂ, R < ‖t‖ →
      IsDatum a b e (u1c2 a b t) (u2c2 a b t) ∧ M < Theta a b e (u1c2 a b t) (u2c2 a b t) := by
  have hD : 0 < ‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hxa) 2) (sq_nonneg _)
  obtain ⟨R, hR⟩ := far (⟪b, e⟫_ℂ) (⟪a, e⟫_ℂ) hxa
    (|M * (‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2)| + 1)
  refine ⟨R, fun t ht => ?_⟩
  have hL := hR t ht
  have hX : ⟪b, e⟫_ℂ - conj t * ⟪a, e⟫_ℂ ≠ 0 := by
    intro h; rw [h, norm_zero] at hL
    linarith [abs_nonneg (M * (‖⟪a, e⟫_ℂ‖ ^ 2 + ‖⟪b, e⟫_ℂ‖ ^ 2))]
  obtain ⟨hd, -, -, -, -, -, hΘ⟩ := case2 ha hb hab e t hX
  refine ⟨hd, ?_⟩
  rw [hΘ]
  exact big_quartic hD hL

/-- **Case 3, `Θ → ∞`** (line 501): if `x_c ≠ 0`, for every `M` the Case 3 datum with `|t|`
large is a projection datum with `Θ > M`. -/
theorem case3_unbounded {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hc : ‖c‖ = 1) (hac : ⟪a, c⟫_ℂ = 0) (hbc : ⟪b, c⟫_ℂ = 0) (e : E) (hae : ⟪a, e⟫_ℂ = 0)
    (xc : ℝ) (hce : ⟪c, e⟫_ℂ = xc) (hxc : xc ≠ 0) (M : ℝ) :
    ∃ R : ℝ, ∀ t : ℂ, R < ‖t‖ →
      IsDatum a b e (u1c3 a b c t) (u2c3 a b c t) ∧
      M < Theta a b e (u1c3 a b c t) (u2c3 a b c t) := by
  have hD : 0 < 2 * ‖⟪b, e⟫_ℂ‖ ^ 2 + xc ^ 2 :=
    add_pos_of_nonneg_of_pos (by positivity) (lt_of_le_of_ne (sq_nonneg xc)
      (Ne.symm (pow_ne_zero 2 hxc)))
  have hxc' : (xc : ℂ) ≠ 0 := by exact_mod_cast hxc
  obtain ⟨R, hR⟩ := far (⟪b, e⟫_ℂ) (xc : ℂ) hxc' (|M * (2 * ‖⟪b, e⟫_ℂ‖ ^ 2 + xc ^ 2)| + 1)
  refine ⟨R, fun t ht => ?_⟩
  have hL := hR t ht
  have hX : ⟪b, e⟫_ℂ - conj t * xc ≠ 0 := by
    intro h; rw [h, norm_zero] at hL
    linarith [abs_nonneg (M * (2 * ‖⟪b, e⟫_ℂ‖ ^ 2 + xc ^ 2))]
  obtain ⟨-, -, -, hd, -, -, -, -, hΘ⟩ := case3 ha hb hab hc hac hbc e hae xc hce t hX
  refine ⟨hd, ?_⟩
  rw [hΘ]
  exact big_quartic hD hL

/-! ### The conclusion of the proof (conditional on the Claim) -/

/-- **Conclusion** (lines 497 to 503). If a real `ℓ` satisfies the Claim `ℓ ≥ Θ/(2π)` for every
projection datum (Steps 2 and 3, on paper), then Cases 2 and 3 do not occur (`x_a = 0`,
`v_⊥ = 0`) and `ℓ ≥ 1/(2π)`. Only finiteness of `ℓ` is used (no sign condition). -/
theorem conclusion {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (e : E)
    (he : ‖e‖ = 1) (ℓ : ℝ)
    (hclaim : ∀ u1 u2 : E, IsDatum a b e u1 u2 → Theta a b e u1 u2 / (2 * Real.pi) ≤ ℓ) :
    1 / (2 * Real.pi) ≤ ℓ ∧ ⟪a, e⟫_ℂ = 0 ∧ vperp a b e = 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have key : ∀ u1 u2 : E, IsDatum a b e u1 u2 → Theta a b e u1 u2 ≤ ℓ * (2 * Real.pi) := by
    intro u1 u2 hd
    exact (div_le_iff₀ hpi).1 (hclaim u1 u2 hd)
  have pick : ∀ R : ℝ, ∃ t : ℂ, R < ‖t‖ := fun R =>
    ⟨((|R| + 1 : ℝ) : ℂ), by
      rw [Complex.norm_of_nonneg (r := |R| + 1) (by positivity)]; linarith [le_abs_self R]⟩
  have hxa : ⟪a, e⟫_ℂ = 0 := by
    by_contra hxa
    obtain ⟨R, hR⟩ := case2_unbounded ha hb hab e hxa (ℓ * (2 * Real.pi))
    obtain ⟨t, ht⟩ := pick R
    obtain ⟨hd, hlt⟩ := hR t ht
    linarith [key _ _ hd]
  have hvp : vperp a b e = 0 := by
    by_contra hv
    obtain ⟨hc, hac, hbc, hce, -⟩ := step4_chat ha hb hab e hv
    obtain ⟨R, hR⟩ := case3_unbounded ha hb hab hc hac hbc e hxa (‖vperp a b e‖) hce
      (norm_ne_zero_iff.2 hv) (ℓ * (2 * Real.pi))
    obtain ⟨t, ht⟩ := pick R
    obtain ⟨hd, hlt⟩ := hR t ht
    linarith [key _ _ hd]
  refine ⟨?_, hxa, hvp⟩
  rcases step4_cases ha hb hab e he with ⟨-, heb, hxb⟩ | h | h
  · have hc1 := case1 ha hb hab (⟪b, e⟫_ℂ) hxb
    rw [← heb] at hc1
    have := key a b hc1.1
    rw [hc1.2.2.2.2] at this
    rw [div_le_iff₀ hpi]
    linarith
  · exact absurd hxa h
  · exact absurd hvp h.2

/-- For the Case 1 background `e_∞ = x b̂`, `|x| = 1`, every projection datum has `Θ ≤ 1`
(Lagrange identity and Bessel). With `case1` (`Θ = 1`) this shows that the Claim holds with
`ℓ = 1/(2π)`, the value `conclusion` returns: the conditional bound is attained. -/
theorem theta_le_one_of_bg_b {a b : E} (ha : ‖a‖ = 1) (x : ℂ) (hx : ‖x‖ = 1) (u1 u2 : E)
    (hd : IsDatum a b (x • b) u1 u2) : Theta a b (x • b) u1 u2 ≤ 1 := by
  have hβ2 := hd.g1
  have hB : coefB a b u1 u2 * ⟪u2, b⟫_ℂ ^ 2 =
      ⟪u1, a⟫_ℂ * ⟪u2, b⟫_ℂ - ⟪u2, a⟫_ℂ * ⟪u1, b⟫_ℂ := by
    rw [coefB, kbar0, inner_add_right, inner_smul_right]
    field_simp
    ring
  have he2 : ⟪u2, x • b⟫_ℂ = x * ⟪u2, b⟫_ℂ := inner_smul_right _ _ _
  have hpe : ‖pStar u1 u2 (x • b)‖ ^ 2 = ‖⟪u1, b⟫_ℂ‖ ^ 2 + ‖⟪u2, b⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_pStar hd.norm1 hd.norm2 hd.orth, inner_smul_right, inner_smul_right, norm_mul,
      norm_mul, hx, one_mul, one_mul]
  have hD : 0 < ‖⟪u1, b⟫_ℂ‖ ^ 2 + ‖⟪u2, b⟫_ℂ‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 hβ2) 2)
  have hnum : ‖coefB a b u1 u2‖ ^ 2 * ‖⟪u2, x • b⟫_ℂ‖ ^ 4 =
      ‖⟪u1, a⟫_ℂ * ⟪u2, b⟫_ℂ - ⟪u2, a⟫_ℂ * ⟪u1, b⟫_ℂ‖ ^ 2 := by
    rw [← hB, he2, norm_mul, norm_mul, norm_pow, hx, one_mul]
    ring
  have hbessel : ‖⟪u1, a⟫_ℂ‖ ^ 2 + ‖⟪u2, a⟫_ℂ‖ ^ 2 ≤ 1 := by
    rw [← norm_sq_pStar hd.norm1 hd.norm2 hd.orth]
    have h : ‖pStar u1 u2 a‖ ≤ ‖a‖ :=
      Submodule.norm_starProjection_apply_le (Submodule.span ℂ ({u1, u2} : Set E)) a
    exact pow_le_one₀ (norm_nonneg _) (h.trans ha.le)
  have hlag : ‖⟪u1, a⟫_ℂ * ⟪u2, b⟫_ℂ - ⟪u2, a⟫_ℂ * ⟪u1, b⟫_ℂ‖ ^ 2 ≤
      (‖⟪u1, a⟫_ℂ‖ ^ 2 + ‖⟪u2, a⟫_ℂ‖ ^ 2) * (‖⟪u1, b⟫_ℂ‖ ^ 2 + ‖⟪u2, b⟫_ℂ‖ ^ 2) := by
    have key : (‖⟪u1, a⟫_ℂ‖ ^ 2 + ‖⟪u2, a⟫_ℂ‖ ^ 2) * (‖⟪u1, b⟫_ℂ‖ ^ 2 + ‖⟪u2, b⟫_ℂ‖ ^ 2) =
        ‖⟪u1, a⟫_ℂ * ⟪u2, b⟫_ℂ - ⟪u2, a⟫_ℂ * ⟪u1, b⟫_ℂ‖ ^ 2 +
          ‖⟪u1, a⟫_ℂ * conj ⟪u1, b⟫_ℂ + ⟪u2, a⟫_ℂ * conj ⟪u2, b⟫_ℂ‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [key]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [Theta, hnum, hpe, div_le_one hD]
  calc _ ≤ _ := hlag
    _ ≤ 1 * (‖⟪u1, b⟫_ℂ‖ ^ 2 + ‖⟪u2, b⟫_ℂ‖ ^ 2) := by gcongr
    _ = _ := one_mul _

end Algebra

/-! ## Part 2. The selection (lines 469 to 473) -/

lemma markov_aux {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ≥0∞)
    (hf : AEMeasurable f ν) {c B : ℝ} (hc : 0 < c) (hB : ∫⁻ x, f x ∂ν ≤ ENNReal.ofReal B) :
    ν {x | ENNReal.ofReal c < f x} ≤ ENNReal.ofReal (B / c) := by
  have h1 := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal c)
  have hc' : ENNReal.ofReal c ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc
  rw [ENNReal.ofReal_div_of_pos hc]
  calc ν {x | ENNReal.ofReal c < f x} ≤ ν {x | ENNReal.ofReal c ≤ f x} :=
        measure_mono (fun x (hx : ENNReal.ofReal c < f x) =>
          show ENNReal.ofReal c ≤ f x from le_of_lt hx)
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal c := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact h1.trans hB

/-- **Selection** (`app_rigidity.tex` lines 469 to 473). `(G, μ)` a probability space (the
Grassmannian with `μ_G`), `τ(Π) = T(n_Π)` with values in `[0, ∞]`, the mean bound
`∫ T(n_Π) dμ_G ≤ (N−1) T(P)` of `appR:eq:projmean` (as a lower Lebesgue integral), a measurable
`G_ε` of positive measure, `I ≥ 0` integrable on `G_ε` with mean
`Ī = (∫_{G_ε} I dμ)/μ(G_ε)`, a null exceptional set `Z`, `η ∈ (0,1)`, and
`K = 2(N−1)(1+η)/(η μ(G_ε))`. Then some `Π ∈ G_ε \ Z` has `T(n_Π) ≤ K T` and `I(Π) ≤ (1+η) Ī`.
The paper's `K` suffices as written. Measurability of `Π ↦ T(n_Π)` and the mean bound itself
(Lemma `appR:P`) stay on paper. -/
theorem selection {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 3 ≤ N) (T : ℝ) (hT : 0 ≤ T) (τ : G → ℝ≥0∞) (hτ : AEMeasurable τ μ)
    (hmean : ∫⁻ x, τ x ∂μ ≤ ENNReal.ofReal (((N : ℝ) - 1) * T))
    (Gε : Set G) (hGm : MeasurableSet Gε) (hGpos : 0 < μ Gε)
    (I : G → ℝ) (hI0 : ∀ x ∈ Gε, 0 ≤ I x) (hIint : IntegrableOn I Gε μ)
    (Z : Set G) (hZ : μ Z = 0) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ x ∈ Gε, x ∉ Z ∧
      τ x ≤ ENNReal.ofReal (2 * ((N : ℝ) - 1) * (1 + η) / (η * (μ Gε).toReal) * T) ∧
      I x ≤ (1 + η) * ((∫ y in Gε, I y ∂μ) / (μ Gε).toReal) := by
  have hm : 0 < (μ Gε).toReal := ENNReal.toReal_pos hGpos.ne' (measure_ne_top μ Gε)
  have hmG : μ Gε = ENNReal.ofReal (μ Gε).toReal := (ENNReal.ofReal_toReal (measure_ne_top μ Gε)).symm
  have h1η : 0 < 1 + η := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hK : 0 < 2 * ((N : ℝ) - 1) * (1 + η) / (η * (μ Gε).toReal) :=
    div_pos (mul_pos (mul_pos two_pos hN1) h1η) (mul_pos hη0 hm)
  set m := (μ Gε).toReal with hm_def
  set K := 2 * ((N : ℝ) - 1) * (1 + η) / (η * m) with hK_def
  set S := ∫ y in Gε, I y ∂μ with hS_def
  have hS : 0 ≤ S := setIntegral_nonneg hGm hI0
  -- the set where `T(n_Π) > K T`
  have hB2 : μ {x | ENNReal.ofReal (K * T) < τ x} ≤ ENNReal.ofReal (η * m / (2 * (1 + η))) := by
    rcases hT.eq_or_lt with hT0 | hTpos
    · rw [← hT0] at hmean ⊢
      have h0 : ∫⁻ x, τ x ∂μ = 0 := by simpa using hmean
      have hae := (lintegral_eq_zero_iff' hτ).1 h0
      have hnull : μ {x | ENNReal.ofReal (K * 0) < τ x} = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 hae)
        intro x hx
        simp only [mul_zero, ENNReal.ofReal_zero, Set.mem_ofPred_eq, Pi.zero_apply] at hx ⊢
        exact hx.ne'
      rw [hnull]
      exact zero_le
    · have hKT : 0 < K * T := mul_pos hK hTpos
      calc μ {x | ENNReal.ofReal (K * T) < τ x} ≤ ENNReal.ofReal (((N : ℝ) - 1) * T / (K * T)) :=
            markov_aux μ τ hτ hKT hmean
        _ = ENNReal.ofReal (η * m / (2 * (1 + η))) := by
            congr 1
            have := hN1.ne'
            have := hTpos.ne'
            have := hη0.ne'
            have := hm.ne'
            have := h1η.ne'
            rw [hK_def]
            field_simp
  -- the set of `Π ∈ G_ε` where `I(Π) > (1+η) Ī`
  have hB1 : μ {x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} ≤ ENNReal.ofReal (m / (1 + η)) := by
    have hnn : 0 ≤ᵐ[μ.restrict Gε] I := (ae_restrict_iff' hGm).2 (ae_of_all _ hI0)
    rcases hS.eq_or_lt with hS0 | hSpos
    · have hae : I =ᵐ[μ.restrict Gε] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hIint).1 hS0.symm
      have h0 : μ.restrict Gε {x | ¬ I x = (0 : G → ℝ) x} = 0 := ae_iff.1 hae
      rw [Measure.restrict_apply' hGm] at h0
      have hnull : μ {x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} = 0 := by
        refine measure_mono_null ?_ h0
        rintro x ⟨hxG, hx⟩
        refine ⟨?_, hxG⟩
        rw [← hS0] at hx
        simp only [zero_div, mul_zero, Set.mem_ofPred_eq, Pi.zero_apply] at hx ⊢
        exact hx.ne'
      rw [hnull]
      exact zero_le
    · have hc : 0 < (1 + η) * (S / m) := mul_pos h1η (div_pos hSpos hm)
      have hlin : ∫⁻ x, ENNReal.ofReal (I x) ∂(μ.restrict Gε) ≤ ENNReal.ofReal S :=
        (ofReal_integral_eq_lintegral_ofReal hIint hnn).symm.le
      have hmeas : AEMeasurable (fun x => ENNReal.ofReal (I x)) (μ.restrict Gε) :=
        hIint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      have hmk := markov_aux (μ.restrict Gε) _ hmeas hc hlin
      rw [Measure.restrict_apply' hGm] at hmk
      calc μ {x | x ∈ Gε ∧ (1 + η) * (S / m) < I x}
          ≤ μ ({x | ENNReal.ofReal ((1 + η) * (S / m)) < ENNReal.ofReal (I x)} ∩ Gε) :=
            measure_mono (fun x hx =>
              ⟨(ENNReal.ofReal_lt_ofReal_iff (hc.trans hx.2)).2 hx.2, hx.1⟩)
        _ ≤ ENNReal.ofReal (S / ((1 + η) * (S / m))) := hmk
        _ = ENNReal.ofReal (m / (1 + η)) := by
            congr 1
            have := hSpos.ne'
            have := hm.ne'
            have := h1η.ne'
            field_simp
  -- conclusion
  by_contra hne
  push Not at hne
  have hsub : Gε ⊆ {x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} ∪
      {x | ENNReal.ofReal (K * T) < τ x} ∪ Z := by
    intro x hx
    by_cases hz : x ∈ Z
    · exact Or.inr hz
    by_cases h2 : τ x ≤ ENNReal.ofReal (K * T)
    · exact Or.inl (Or.inl ⟨hx, hne x hx hz h2⟩)
    · exact Or.inl (Or.inr (not_le.1 h2))
  have hle : μ Gε ≤ ENNReal.ofReal (m / (1 + η)) + ENNReal.ofReal (η * m / (2 * (1 + η))) :=
    calc μ Gε ≤ μ ({x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} ∪
          {x | ENNReal.ofReal (K * T) < τ x} ∪ Z) := measure_mono hsub
      _ ≤ μ ({x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} ∪
          {x | ENNReal.ofReal (K * T) < τ x}) + μ Z := measure_union_le _ _
      _ = μ ({x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} ∪
          {x | ENNReal.ofReal (K * T) < τ x}) := by rw [hZ, add_zero]
      _ ≤ μ {x | x ∈ Gε ∧ (1 + η) * (S / m) < I x} +
          μ {x | ENNReal.ofReal (K * T) < τ x} := measure_union_le _ _
      _ ≤ _ := add_le_add hB1 hB2
  have hp1 : 0 ≤ m / (1 + η) := (div_pos hm h1η).le
  have hp2 : 0 ≤ η * m / (2 * (1 + η)) := (div_pos (mul_pos hη0 hm) (mul_pos two_pos h1η)).le
  rw [hmG, ← ENNReal.ofReal_add hp1 hp2, ENNReal.ofReal_le_ofReal_iff (add_nonneg hp1 hp2)] at hle
  have hsum : m / (1 + η) + η * m / (2 * (1 + η)) = (2 * m + η * m) / (2 * (1 + η)) := by
    rw [← mul_div_mul_left m (1 + η) (two_ne_zero : (2 : ℝ) ≠ 0), ← add_div]
  rw [hsum, le_div_iff₀ (mul_pos two_pos h1η)] at hle
  nlinarith [mul_pos hη0 hm]

/-- The hypotheses of `selection` hold together, on the one point probability space. -/
theorem selection_instance :
    IsProbabilityMeasure (Measure.dirac ()) ∧ 3 ≤ 3 ∧ (0 : ℝ) ≤ 1 ∧
    AEMeasurable (fun _ : Unit => (1 : ℝ≥0∞)) (Measure.dirac ()) ∧
    ∫⁻ _, (1 : ℝ≥0∞) ∂(Measure.dirac ()) ≤ ENNReal.ofReal ((((3 : ℕ) : ℝ) - 1) * 1) ∧
    MeasurableSet (Set.univ : Set Unit) ∧ 0 < (Measure.dirac ()) (Set.univ : Set Unit) ∧
    (∀ x ∈ (Set.univ : Set Unit), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) x) ∧
    IntegrableOn (fun _ : Unit => (1 : ℝ)) Set.univ (Measure.dirac ()) ∧
    (Measure.dirac ()) (∅ : Set Unit) = 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  refine ⟨inferInstance, le_rfl, zero_le_one, aemeasurable_const, ?_, MeasurableSet.univ, ?_,
    fun _ _ => zero_le_one, (integrable_const (1 : ℝ)).integrableOn, measure_empty,
    by norm_num, by norm_num⟩
  · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [measure_univ]; exact one_pos

/-! ## Part 3. The last line of the proof (line 503) -/

/-- **Last line** (line 503): `liminf T_j/λ_j² ≥ 1/(2π)` and `liminf λ_j²Λ_j² ≥ 2`
(Proposition `appR:bubble`(iv), on paper) give `liminf T_jΛ_j² ≥ 1/π`. The `liminf`s are taken
in `[0, ∞]`, so the case `ℓ = ∞` (line 440) is included. -/
theorem final_line (T lam Lam : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) (hlam : ∀ j, 0 < lam j)
    (h1 : ENNReal.ofReal (1 / (2 * Real.pi)) ≤
      liminf (fun j => ENNReal.ofReal (T j / lam j ^ 2)) atTop)
    (h2 : ENNReal.ofReal 2 ≤ liminf (fun j => ENNReal.ofReal (lam j ^ 2 * Lam j ^ 2)) atTop) :
    ENNReal.ofReal (1 / Real.pi) ≤ liminf (fun j => ENNReal.ofReal (T j * Lam j ^ 2)) atTop := by
  have hfun : (fun j => ENNReal.ofReal (T j * Lam j ^ 2)) =
      (fun j => ENNReal.ofReal (T j / lam j ^ 2)) *
        (fun j => ENNReal.ofReal (lam j ^ 2 * Lam j ^ 2)) := by
    funext j
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (div_nonneg (hT j) (by positivity))]
    congr 1
    have := (hlam j).ne'
    field_simp
  rw [hfun]
  calc ENNReal.ofReal (1 / Real.pi) = ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ liminf (fun j => ENNReal.ofReal (T j / lam j ^ 2)) atTop *
          liminf (fun j => ENNReal.ofReal (lam j ^ 2 * Lam j ^ 2)) atTop := mul_le_mul' h1 h2
    _ ≤ _ := ENNReal.le_liminf_mul

/-- Sharpness of `final_line`: the constant sequences `T_j = 1/(2π) ≥ 0`, `λ_j = 1 > 0`,
`Λ_j = 2^{1/2}` satisfy both hypotheses with equality and give `liminf T_jΛ_j² = 1/π` exactly. -/
theorem final_line_sharp :
    liminf (fun _ : ℕ => ENNReal.ofReal (1 / (2 * Real.pi) / (1 : ℝ) ^ 2)) atTop =
      ENNReal.ofReal (1 / (2 * Real.pi)) ∧
    liminf (fun _ : ℕ => ENNReal.ofReal ((1 : ℝ) ^ 2 * Real.sqrt 2 ^ 2)) atTop =
      ENNReal.ofReal 2 ∧
    liminf (fun _ : ℕ => ENNReal.ofReal (1 / (2 * Real.pi) * Real.sqrt 2 ^ 2)) atTop =
      ENNReal.ofReal (1 / Real.pi) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Filter.liminf_const] <;> congr 1
  · ring
  · rw [h2]; ring
  · rw [h2]; field_simp

/-! ## Part 4. The Beta fact (line 475) -/

/-- Line 475: `∫₀¹ x^{-3/2} · x(1−x)^{N−3} dx < ∞`, with `n = N − 3`. -/
theorem beta_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ)) * (x * (1 - x) ^ n)) (Ioo 0 1) := by
  have hg : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)
  refine Integrable.mono' hg ?_ ?_
  · exact (by fun_prop : Measurable fun x : ℝ => x ^ (-(3 / 2 : ℝ)) * (x * (1 - x) ^ n)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ ?_)
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have hpow : (1 - x) ^ n ≤ 1 := pow_le_one₀ h1x (by linarith [hx.1])
    have hrp : x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) * x := by
      rw [← Real.rpow_add_one hx0.ne']; norm_num
    have hc : 0 ≤ x ^ (-(3 / 2 : ℝ)) * x := mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (mul_nonneg hx0.le (pow_nonneg h1x n))), hrp]
    calc x ^ (-(3 / 2 : ℝ)) * (x * (1 - x) ^ n) = (x ^ (-(3 / 2 : ℝ)) * x) * (1 - x) ^ n := by ring
      _ ≤ (x ^ (-(3 / 2 : ℝ)) * x) * 1 := mul_le_mul_of_nonneg_left hpow hc
      _ = x ^ (-(3 / 2 : ℝ)) * x := mul_one _

/-- Line 475 in the paper's form, for `N ≥ 3`. -/
theorem beta_integrable_N (N : ℕ) (_hN : 3 ≤ N) :
    IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ)) * (x * (1 - x) ^ (N - 3))) (Ioo 0 1) :=
  beta_integrable (N - 3)

/-! ## Part 5. Explicit instances (non-vacuity) -/

/-- The standard basis of `ℂ²`. -/
def e2 (i : Fin 2) : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ i

/-- The standard basis of `ℂ³`. -/
def e3 (i : Fin 3) : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℂ i

lemma e2_norm (i : Fin 2) : ‖e2 i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 i

lemma e2_orth {i j : Fin 2} (h : i ≠ j) : ⟪e2 i, e2 j⟫_ℂ = 0 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 h

lemma e3_norm (i : Fin 3) : ‖e3 i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.1 i

lemma e3_orth {i j : Fin 3} (h : i ≠ j) : ⟪e3 i, e3 j⟫_ℂ = 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal.2 h

/-- Instance for `step1` and `case1`: `â = e₀`, `b̂ = e_∞ = e₁` in `ℂ²`. -/
theorem step1_instance :
    ‖e2 0‖ = 1 ∧ ‖e2 1‖ = 1 ∧ ⟪e2 0, e2 1⟫_ℂ = 0 ∧ IsDatum (e2 0) (e2 1) (e2 1) (e2 0) (e2 1) := by
  have h := (case1 (e2_norm 0) (e2_norm 1) (e2_orth (by decide)) 1 norm_one).1
  rw [one_smul] at h
  exact ⟨e2_norm 0, e2_norm 1, e2_orth (by decide), h⟩

/-- Instance for `case2` and `case2_unbounded`: `e_∞ = â` in `ℂ²` (`x_a = 1`), `t = 1`. -/
theorem case2_instance :
    ‖e2 0‖ = 1 ∧ ‖e2 1‖ = 1 ∧ ⟪e2 0, e2 1⟫_ℂ = 0 ∧ ⟪e2 0, e2 0⟫_ℂ ≠ 0 ∧
    ⟪e2 1, e2 0⟫_ℂ - conj (1 : ℂ) * ⟪e2 0, e2 0⟫_ℂ ≠ 0 := by
  have h00 := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (e2_norm 0)
  refine ⟨e2_norm 0, e2_norm 1, e2_orth (by decide), by rw [h00]; exact one_ne_zero, ?_⟩
  rw [e2_orth (by decide), h00, map_one]
  norm_num

/-- Instance for `case3` and `case3_unbounded`: `â, b̂, ĉ = e₀, e₁, e₂`, `e_∞ = ĉ` in `ℂ³`
(`x_a = x_b = 0`, `x_c = 1`), `t = 1`. -/
theorem case3_instance :
    ‖e3 0‖ = 1 ∧ ‖e3 1‖ = 1 ∧ ⟪e3 0, e3 1⟫_ℂ = 0 ∧ ‖e3 2‖ = 1 ∧ ⟪e3 0, e3 2⟫_ℂ = 0 ∧
    ⟪e3 1, e3 2⟫_ℂ = 0 ∧ ⟪e3 0, e3 2⟫_ℂ = 0 ∧ ⟪e3 2, e3 2⟫_ℂ = ((1 : ℝ) : ℂ) ∧ (1 : ℝ) ≠ 0 ∧
    ⟪e3 1, e3 2⟫_ℂ - conj (1 : ℂ) * ((1 : ℝ) : ℂ) ≠ 0 ∧ vperp (e3 0) (e3 1) (e3 2) ≠ 0 := by
  have h22 := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (e3_norm 2)
  refine ⟨e3_norm 0, e3_norm 1, e3_orth (by decide), e3_norm 2, e3_orth (by decide),
    e3_orth (by decide), e3_orth (by decide), by rw [h22]; norm_num, one_ne_zero, ?_, ?_⟩
  · rw [e3_orth (i := 1) (j := 2) (by decide), map_one]
    norm_num
  · rw [vperp, e3_orth (i := 0) (j := 2) (by decide), e3_orth (i := 1) (j := 2) (by decide),
      zero_smul, zero_smul, sub_zero, sub_zero]
    intro h
    have h2 := e3_norm 2
    rw [h, norm_zero] at h2
    exact zero_ne_one h2

/-- Instance for `conclusion`: `â = e₀`, `b̂ = e_∞ = e₁` in `ℂ²`, `ℓ = 1/(2π)`. The Claim holds
for every datum (by `theta_le_one_of_bg_b`), and `conclusion`'s bound `ℓ ≥ 1/(2π)` is attained. -/
theorem conclusion_instance :
    ‖e2 0‖ = 1 ∧ ‖e2 1‖ = 1 ∧ ⟪e2 0, e2 1⟫_ℂ = 0 ∧
    (∀ u1 u2 : EuclideanSpace ℂ (Fin 2), IsDatum (e2 0) (e2 1) (e2 1) u1 u2 →
      Theta (e2 0) (e2 1) (e2 1) u1 u2 / (2 * Real.pi) ≤ 1 / (2 * Real.pi)) ∧
    Theta (e2 0) (e2 1) (e2 1) (e2 0) (e2 1) / (2 * Real.pi) = 1 / (2 * Real.pi) := by
  have hc := case1 (e2_norm 0) (e2_norm 1) (e2_orth (by decide)) 1 norm_one
  rw [one_smul] at hc
  refine ⟨e2_norm 0, e2_norm 1, e2_orth (by decide), fun u1 u2 hd => ?_, by rw [hc.2.2.2.2]⟩
  have hd' : IsDatum (e2 0) (e2 1) ((1 : ℂ) • e2 1) u1 u2 := by rw [one_smul]; exact hd
  have := theta_le_one_of_bg_b (e2_norm 0) 1 norm_one u1 u2 hd'
  rw [one_smul] at this
  exact div_le_div_of_nonneg_right this (by positivity)

end

end Qgeo.SelectionS

#print axioms Qgeo.SelectionS.step1
#print axioms Qgeo.SelectionS.step4_decomp
#print axioms Qgeo.SelectionS.step4_cases
#print axioms Qgeo.SelectionS.step4_chat
#print axioms Qgeo.SelectionS.case1
#print axioms Qgeo.SelectionS.case2
#print axioms Qgeo.SelectionS.case3
#print axioms Qgeo.SelectionS.case2_unbounded
#print axioms Qgeo.SelectionS.case3_unbounded
#print axioms Qgeo.SelectionS.conclusion
#print axioms Qgeo.SelectionS.theta_le_one_of_bg_b
#print axioms Qgeo.SelectionS.selection
#print axioms Qgeo.SelectionS.selection_instance
#print axioms Qgeo.SelectionS.final_line
#print axioms Qgeo.SelectionS.final_line_sharp
#print axioms Qgeo.SelectionS.beta_integrable_N
#print axioms Qgeo.SelectionS.step1_instance
#print axioms Qgeo.SelectionS.case2_instance
#print axioms Qgeo.SelectionS.case3_instance
#print axioms Qgeo.SelectionS.conclusion_instance
