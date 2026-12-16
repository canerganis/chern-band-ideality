import Qgeo.SymEquality
import Qgeo.NormalForm

/-!
# Lemma `appK:B1` in general and the positivity in Lemma `appK:LB`

Paper: `qgeo/paper/app_kappa1.tex`, Lemma `appK:B1` (lines 31 to 36), Lemma `appK:LB` (lines 38 to
47, positivity: the last sentence of the statement, line 43, and the last three sentences of the
proof, line 46), and the gauge paragraph (line 26). Definitions: `Qgeo/SymDefs.lean` (`dz`, `J`,
`square`, `RangeOne`, `pA`, `pN`, `qb`) and `IsTrigPoly` below.

* `IsTrigPoly q`: `q(k) = Σ_{R ∈ S} c_R e^{i R·k}` for a finite set `S ⊂ ℤ²` (any range).
* `Qgeo.Sym.lemmaB1`: Lemma `appK:B1` for complex `f` (the paper takes `f` real; not needed).
  `f`, `q` trigonometric polynomials, `U` a nonempty open set with `f ≠ 0` on `U` and
  `∂_z(q/f) = 0` on `U`; then `q = c f`. The paper's hypothesis `f ≢ 0` follows from the others.
  `lemmaB1_real`: the paper's form, `f` real. `lemmaB1_pN`: `f = pN A s₁ s₂`, every `A, s₁, s₂`.
* `Qgeo.Sym.lemmaLB_pos`: for a real trigonometric polynomial `f ≥ 0`, `f ≢ 0`, and a
  trigonometric polynomial `q ≢ 0` with `∫ f q = 0`: `J(q, f) > 0`.
  `lemmaLB_pos_L2`: the paper's form with `‖q‖²_{L²} = ∫_{[-π,π]²} |q|² = 1` in place of `q ≢ 0`.
  `lemmaLB_pos_pN` (every normal form `pN A s₁ s₂ ≥ 0`), `lemmaLB_pos_pA` (`p_A`, `A ≥ 0`).
* Non-vacuity: `lemmaB1_instance` (the trivial case `q = f`), `lemmaLB_instance` (`p_A`, every
  `A ≥ 0`, including `A = 0`). The gauge condition cannot be dropped:
  `gauge_needed` (`q = p_{1/2}/‖p_{1/2}‖` satisfies every other hypothesis and has `J = 0`).

No exceptional `f`: the statement holds for every trigonometric polynomial `f ≢ 0`. The reason is
that `∂_z e^{i(m k_x + n k_y)} = α_{mn} e^{i(m k_x + n k_y)}` with `α_{mn} = (n + i m)/2` injective
on `ℤ²` (`tkAl_injective`), so `∂_z` has no second direction on trigonometric polynomials.

Route (differs from the paper's proof, which complexifies to `ℂ²`):
1. `f ∂_z q - q ∂_z f = 2 f² ∂_z(q/f)` vanishes on `U`; it is a finite exponential sum
   `Σ_s w_s e^{i s·k}`, real analytic on `ℝ²`, so it vanishes on `ℝ²` (identity theorem,
   `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`), and all `w_s = 0` by Dedekind's
   independence of characters (`linearIndependent_monoidHom`).
2. Leading term in the lexicographic order of `ℤ²`: with `K`, `L` the largest frequencies of `f`
   and `r`, `w_{K+L} = f_K r_L (α_L - α_K)`, so `K = L`. Applied to `r = q - (q_K/f_K) f`, whose
   coefficient at `K` is `0`, this forces `r = 0`.

What stays on paper: the first part of Lemma `appK:LB` (the lower bound
`liminf T_j/ρ_j² ≥ J(q,f)/2π` for band sequences) and the gauge construction itself (that the limit
pair satisfies `∫ f q = 0`, `‖q‖ = 1`); here these are hypotheses.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-! ## Trigonometric polynomials of any range -/

/-- `q` is a complex trigonometric polynomial: `q(k) = Σ_{R ∈ S} c_R e^{i(R_x k_x + R_y k_y)}` for a
finite set `S ⊂ ℤ²`. -/
def IsTrigPoly (q : ℝ → ℝ → ℂ) : Prop :=
  ∃ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ), ∀ x y : ℝ,
    q x y = ∑ k ∈ S, c k * Complex.exp (Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))

/-- The character `e^{i k·(x, y)}`. -/
def tkChi (k : ℤ × ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))

/-- The eigenvalue of `∂_z` on `tkChi k`. -/
def tkAl (k : ℤ × ℤ) : ℂ := (Complex.I * (k.1 : ℂ) + (k.2 : ℂ)) / 2

/-- `Σ_{k ∈ S} a_k e^{i k·(x, y)}`. -/
def tkEv (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ := ∑ k ∈ S, a k * tkChi k x y

/-- `∂_z` of `tkEv S a`. -/
def tkEvD (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ k ∈ S, a k * (tkAl k * tkChi k x y)

/-- `f ∂_z q - q ∂_z f` for `f = tkEv S a`, `q = tkEv S b`. -/
def tkW (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  tkEv S a x y * tkEvD S b x y - tkEv S b x y * tkEvD S a x y

theorem isTrigPoly_iff (q : ℝ → ℝ → ℂ) : IsTrigPoly q ↔ ∃ S a, q = tkEv S a := by
  constructor
  · rintro ⟨S, c, h⟩
    exact ⟨S, c, funext fun x => funext fun y => h x y⟩
  · rintro ⟨S, a, rfl⟩
    exact ⟨S, a, fun x y => rfl⟩

theorem tkEv_extend {S S' : Finset (ℤ × ℤ)} (h : S ⊆ S') (a : ℤ × ℤ → ℂ) :
    tkEv S a = tkEv S' (fun k => if k ∈ S then a k else 0) := by
  funext x y
  unfold tkEv
  exact (Finset.sum_congr rfl fun k hk => by simp [hk]).trans
    (Finset.sum_subset h fun k _ hk => by simp [hk])

/-- Two trigonometric polynomials on a common frequency set. -/
theorem tk_common {f q : ℝ → ℝ → ℂ} (hf : IsTrigPoly f) (hq : IsTrigPoly q) :
    ∃ S a b, f = tkEv S a ∧ q = tkEv S b := by
  obtain ⟨S₁, a, rfl⟩ := (isTrigPoly_iff f).1 hf
  obtain ⟨S₂, b, rfl⟩ := (isTrigPoly_iff q).1 hq
  exact ⟨S₁ ∪ S₂, _, _, tkEv_extend Finset.subset_union_left a,
    tkEv_extend Finset.subset_union_right b⟩

theorem isTrigPoly_of_rangeOne {q : ℝ → ℝ → ℂ} (hq : RangeOne q) : IsTrigPoly q := by
  obtain ⟨c, hc⟩ := hq
  refine ⟨({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ), fun k => c k.1 k.2, fun x y => ?_⟩
  rw [hc x y, Finset.sum_product]

theorem isTrigPoly_const_mul (c : ℂ) {q : ℝ → ℝ → ℂ} (hq : IsTrigPoly q) :
    IsTrigPoly fun x y => c * q x y := by
  obtain ⟨S, a, rfl⟩ := (isTrigPoly_iff q).1 hq
  refine ⟨S, fun k => c * a k, fun x y => ?_⟩
  simp only [tkEv, tkChi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem isTrigPoly_pN (A s₁ s₂ : ℝ) : IsTrigPoly fun x y => (pN A s₁ s₂ x y : ℂ) :=
  isTrigPoly_of_rangeOne (rangeOne_pN A s₁ s₂)

theorem isTrigPoly_pA (A : ℝ) : IsTrigPoly fun x y => (pA A x y : ℂ) := by
  have h := isTrigPoly_pN A 0 0
  rw [pN_zero] at h
  exact h

/-! ## Characters -/

theorem tkChi_add (k l : ℤ × ℤ) (x y : ℝ) : tkChi k x y * tkChi l x y = tkChi (k + l) x y := by
  simp only [tkChi, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, Int.cast_add]
  congr 1
  ring

theorem tkChi_zero (k : ℤ × ℤ) : tkChi k 0 0 = 1 := by
  simp [tkChi]

theorem tkChi_hasDerivAt_x (k : ℤ × ℤ) (x y : ℝ) :
    HasDerivAt (fun s => tkChi k s y) (Complex.I * (k.1 : ℂ) * tkChi k x y) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((k.1 : ℂ) * (s : ℂ) + (k.2 : ℂ) * (y : ℂ)))
      (Complex.I * ((k.1 : ℂ) * 1)) x :=
    ((h1.const_mul (k.1 : ℂ)).add_const _).const_mul Complex.I
  have h3 := h2.cexp
  unfold tkChi
  convert h3 using 1
  ring

theorem tkChi_hasDerivAt_y (k : ℤ × ℤ) (x y : ℝ) :
    HasDerivAt (fun s => tkChi k x s) (Complex.I * (k.2 : ℂ) * tkChi k x y) y := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (s : ℂ)))
      (Complex.I * ((k.2 : ℂ) * 1)) y :=
    ((h1.const_mul (k.2 : ℂ)).const_add _).const_mul Complex.I
  have h3 := h2.cexp
  unfold tkChi
  convert h3 using 1
  ring

/-- The character `k ↦ e^{i k·p}` as a monoid hom on `Multiplicative (ℝ × ℝ)`. -/
def tkHom (k : ℤ × ℤ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun p := tkChi k (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2
  map_one' := by simp [tkChi]
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, tkChi, ← Complex.exp_add,
      Complex.ofReal_add]
    congr 1
    ring

theorem tkHom_apply (k : ℤ × ℤ) (p : Multiplicative (ℝ × ℝ)) :
    tkHom k p = tkChi k (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2 := rfl

theorem tkHom_injective : Function.Injective tkHom := by
  intro k l h
  have h' : ∀ x y : ℝ, tkChi k x y = tkChi l x y := fun x y => by
    have := DFunLike.congr_fun h (Multiplicative.ofAdd (x, y))
    simpa [tkHom_apply] using this
  have hx : (fun s => tkChi k s 0) = fun s => tkChi l s 0 := funext fun s => h' s 0
  have hy : (fun s => tkChi k 0 s) = fun s => tkChi l 0 s := funext fun s => h' 0 s
  have hlx := tkChi_hasDerivAt_x l 0 0
  rw [← hx] at hlx
  have e1 := (tkChi_hasDerivAt_x k 0 0).unique hlx
  have hly := tkChi_hasDerivAt_y l 0 0
  rw [← hy] at hly
  have e2 := (tkChi_hasDerivAt_y k 0 0).unique hly
  rw [tkChi_zero, tkChi_zero, mul_one, mul_one] at e1 e2
  have f1 : (k.1 : ℂ) = l.1 := mul_left_cancel₀ Complex.I_ne_zero e1
  have f2 : (k.2 : ℂ) = l.2 := mul_left_cancel₀ Complex.I_ne_zero e2
  exact Prod.ext (by exact_mod_cast f1) (by exact_mod_cast f2)

/-- Dedekind: a finite exponential sum that vanishes on `ℝ²` has zero coefficients. -/
theorem tk_coeff_zero (T : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℂ)
    (h : ∀ x y : ℝ, ∑ s ∈ T, w s * tkChi s x y = 0) : ∀ s ∈ T, w s = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative (ℝ × ℝ)) ℂ).comp tkHom tkHom_injective
  refine linearIndependent_iff'.1 hli T w ?_
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply,
    tkHom_apply]
  exact h _ _

/-! ## Analyticity and the identity theorem -/

theorem tkChi_analyticAt (k : ℤ × ℤ) (p : ℝ × ℝ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ => tkChi k q.1 q.2) p := by
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (Complex.I * (k.1 : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      + (Complex.I * (k.2 : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : (fun q : ℝ × ℝ => tkChi k q.1 q.2) = Complex.exp ∘ L := by
    funext q
    simp only [tkChi, Function.comp_apply, L, _root_.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
      smul_eq_mul]
    congr 1
    ring
  rw [hL]
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (L.analyticAt p)

theorem tk_analytic (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ => tkEv S a p.1 p.2) Set.univ := by
  intro p _
  unfold tkEv
  exact Finset.analyticAt_fun_sum S fun k _ => analyticAt_const.fun_mul (tkChi_analyticAt k p)

theorem continuous_tkEv (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    Continuous fun p : ℝ × ℝ => tkEv S a p.1 p.2 := by
  unfold tkEv tkChi
  exact continuous_finsetSum S fun k _ => by fun_prop

/-- A finite exponential sum vanishing on a nonempty open set vanishes on `ℝ²`. -/
theorem tk_zero_of_open (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ k ∈ U, tkEv S a k.1 k.2 = 0) : ∀ x y, tkEv S a x y = 0 := by
  obtain ⟨z, hz⟩ := hne
  have hev : (fun p : ℝ × ℝ => tkEv S a p.1 p.2) =ᶠ[nhds z] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun p hp => h p hp
  have h0 : Set.EqOn (fun p : ℝ × ℝ => tkEv S a p.1 p.2) 0 Set.univ :=
    (tk_analytic S a).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) hev
  intro x y
  have h1 := h0 (Set.mem_univ (x, y))
  simpa using h1

theorem tk_coeff_zero_of_open (T : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℂ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ k ∈ U, ∑ s ∈ T, w s * tkChi s k.1 k.2 = 0) :
    ∀ s ∈ T, w s = 0 :=
  tk_coeff_zero T w (tk_zero_of_open T w hU hne h)

/-! ## The leading term -/

theorem tkAl_injective : Function.Injective tkAl := by
  intro k l h
  have h2 : Complex.I * (k.1 : ℂ) + (k.2 : ℂ) = Complex.I * (l.1 : ℂ) + (l.2 : ℂ) := by
    unfold tkAl at h
    linear_combination 2 * h
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  exact Prod.ext (by exact_mod_cast him) (by exact_mod_cast hre)

theorem tkW_eq (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (x y : ℝ) :
    tkW S a b x y = ∑ k ∈ S, ∑ l ∈ S,
      a k * b l * (tkAl l - tkAl k) * tkChi (k + l) x y := by
  unfold tkW tkEv tkEvD
  rw [mul_comm (∑ k ∈ S, b k * tkChi k x y), Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tkChi_add]
  ring

/-- The fibre coefficient of `tkW` at the frequency `s`. -/
def tkWc (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (s : ℤ × ℤ) : ℂ :=
  ∑ i ∈ (S ×ˢ S).filter (fun i => i.1 + i.2 = s), a i.1 * b i.2 * (tkAl i.2 - tkAl i.1)

theorem tkW_fiber (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (x y : ℝ) :
    tkW S a b x y = ∑ s ∈ (S ×ˢ S).image (fun i => i.1 + i.2), tkWc S a b s * tkChi s x y := by
  rw [tkW_eq, ← Finset.sum_product' (f := fun k l => a k * b l * (tkAl l - tkAl k)
      * tkChi (k + l) x y),
    ← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := (S ×ˢ S).image (fun i => i.1 + i.2))
      (g := fun i => i.1 + i.2) (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tkWc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The largest frequencies of `f` and `r` agree when `f ∂_z r - r ∂_z f` vanishes on an open set. -/
theorem tk_top (S : Finset (ℤ × ℤ)) (a r : ℤ × ℤ → ℂ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (hW : ∀ k ∈ U, tkW S a r k.1 k.2 = 0)
    {K L : ℤ × ℤ} (hK : K ∈ S) (haK : a K ≠ 0) (hKmax : ∀ k ∈ S, a k ≠ 0 → toLex k ≤ toLex K)
    (hL : L ∈ S) (hrL : r L ≠ 0) (hLmax : ∀ k ∈ S, r k ≠ 0 → toLex k ≤ toLex L) : K = L := by
  have hz := tk_coeff_zero_of_open ((S ×ˢ S).image (fun i => i.1 + i.2)) (tkWc S a r) hU hne
    (fun k hk => (tkW_fiber S a r k.1 k.2).symm.trans (hW k hk)) (K + L)
    (Finset.mem_image_of_mem _ (Finset.mk_mem_product hK hL))
  unfold tkWc at hz
  have hmem : (K, L) ∈ (S ×ˢ S).filter (fun i : (ℤ × ℤ) × (ℤ × ℤ) => i.1 + i.2 = K + L) :=
    Finset.mem_filter.2 ⟨Finset.mk_mem_product hK hL, rfl⟩
  rw [Finset.sum_eq_single_of_mem (K, L) hmem] at hz
  · have h1 : tkAl L - tkAl K = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h (mul_ne_zero haK hrL)
      · exact h
    exact (tkAl_injective (sub_eq_zero.1 h1)).symm
  · intro i hi hne'
    obtain ⟨hiS, hsum⟩ := Finset.mem_filter.1 hi
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hiS
    by_cases ha : a i.1 = 0
    · simp [ha]
    by_cases hr : r i.2 = 0
    · simp [hr]
    exfalso
    have l1 := hKmax _ h1 ha
    have l2 := hLmax _ h2 hr
    rw [Prod.Lex.toLex_le_toLex] at l1 l2
    have e1 := congrArg Prod.fst hsum
    have e2 := congrArg Prod.snd hsum
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    apply hne'
    obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ := i
    obtain ⟨K1, K2⟩ := K
    obtain ⟨L1, L2⟩ := L
    simp only at l1 l2 e1 e2
    have h4 : i1 = K1 ∧ i2 = K2 ∧ j1 = L1 ∧ j2 = L2 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    rfl

/-- `b - c a`. -/
def tkSub (b a : ℤ × ℤ → ℂ) (c : ℂ) : ℤ × ℤ → ℂ := fun k => b k - c * a k

theorem tkEv_sub (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (c : ℂ) (x y : ℝ) :
    tkEv S (tkSub b a c) x y = tkEv S b x y - c * tkEv S a x y := by
  simp only [tkEv, tkSub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem tkEvD_sub (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (c : ℂ) (x y : ℝ) :
    tkEvD S (tkSub b a c) x y = tkEvD S b x y - c * tkEvD S a x y := by
  simp only [tkEvD, tkSub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The algebraic core of Lemma `appK:B1`.** -/
theorem tk_core (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) (ha : ∃ k ∈ S, a k ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hW : ∀ k ∈ U, tkW S a b k.1 k.2 = 0) :
    ∃ c : ℂ, ∀ x y, tkEv S b x y = c * tkEv S a x y := by
  classical
  obtain ⟨K, hK, hKmax⟩ := (S.filter fun k => a k ≠ 0).exists_max_image (fun k => toLex k)
    (by obtain ⟨k, hk, hak⟩ := ha; exact ⟨k, Finset.mem_filter.2 ⟨hk, hak⟩⟩)
  obtain ⟨hKS, haK⟩ := Finset.mem_filter.1 hK
  have hWr : ∀ k ∈ U, tkW S a (tkSub b a (b K / a K)) k.1 k.2 = 0 := by
    intro k hk
    have h := hW k hk
    simp only [tkW, tkEv_sub, tkEvD_sub] at h ⊢
    linear_combination h
  refine ⟨b K / a K, fun x y => ?_⟩
  by_cases hr : ∃ k ∈ S, tkSub b a (b K / a K) k ≠ 0
  · exfalso
    obtain ⟨L, hL, hLmax⟩ := (S.filter fun k => tkSub b a (b K / a K) k ≠ 0).exists_max_image
      (fun k => toLex k)
      (by obtain ⟨k, hk, hak⟩ := hr; exact ⟨k, Finset.mem_filter.2 ⟨hk, hak⟩⟩)
    obtain ⟨hLS, hrL⟩ := Finset.mem_filter.1 hL
    have hKL := tk_top S a _ hU ⟨_, hne.some_mem⟩ hWr hKS haK
      (fun k hk hak => hKmax k (Finset.mem_filter.2 ⟨hk, hak⟩)) hLS hrL
      (fun k hk hrk => hLmax k (Finset.mem_filter.2 ⟨hk, hrk⟩))
    apply hrL
    rw [← hKL]
    show b K - b K / a K * a K = 0
    rw [div_mul_cancel₀ _ haK, sub_self]
  · push Not at hr
    have h0 : tkEv S (tkSub b a (b K / a K)) x y = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hr k hk, zero_mul]
    rw [tkEv_sub] at h0
    linear_combination h0

/-! ## `∂_z` of a quotient -/

theorem tkEv_hasDerivAt_x (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => tkEv S a s y)
      (∑ k ∈ S, a k * (Complex.I * (k.1 : ℂ) * tkChi k x y)) x := by
  unfold tkEv
  exact HasDerivAt.fun_sum fun k _ => (tkChi_hasDerivAt_x k x y).const_mul (a k)

theorem tkEv_hasDerivAt_y (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => tkEv S a x s)
      (∑ k ∈ S, a k * (Complex.I * (k.2 : ℂ) * tkChi k x y)) y := by
  unfold tkEv
  exact HasDerivAt.fun_sum fun k _ => (tkChi_hasDerivAt_y k x y).const_mul (a k)

theorem tkEvD_eq (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) :
    tkEvD S a x y = ((∑ k ∈ S, a k * (Complex.I * (k.1 : ℂ) * tkChi k x y))
      - Complex.I * ∑ k ∈ S, a k * (Complex.I * (k.2 : ℂ) * tkChi k x y)) / 2 := by
  simp only [tkEvD, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tkAl]
  linear_combination (a k * (k.2 : ℂ) * tkChi k x y / 2) * Complex.I_sq

theorem tk_dz_div (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) {x y : ℝ} (h0 : tkEv S a x y ≠ 0) :
    dz (fun x y => tkEv S b x y / tkEv S a x y) x y = tkW S a b x y / tkEv S a x y ^ 2 := by
  simp only [dz]
  rw [((tkEv_hasDerivAt_x S b x y).fun_div (tkEv_hasDerivAt_x S a x y) h0).deriv,
    ((tkEv_hasDerivAt_y S b x y).fun_div (tkEv_hasDerivAt_y S a x y) h0).deriv,
    tkW, tkEvD_eq, tkEvD_eq]
  generalize (∑ k ∈ S, b k * (Complex.I * (k.1 : ℂ) * tkChi k x y)) = Xb
  generalize (∑ k ∈ S, a k * (Complex.I * (k.1 : ℂ) * tkChi k x y)) = Xa
  generalize (∑ k ∈ S, b k * (Complex.I * (k.2 : ℂ) * tkChi k x y)) = Yb
  generalize (∑ k ∈ S, a k * (Complex.I * (k.2 : ℂ) * tkChi k x y)) = Ya
  generalize tkEv S b x y = G
  generalize tkEv S a x y = F at h0 ⊢
  field_simp
  ring

theorem tkEvD_as_tkEv (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) :
    tkEvD S a x y = tkEv S (fun k => a k * tkAl k) x y := by
  simp only [tkEvD, tkEv]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem continuous_tkW (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) :
    Continuous fun k : ℝ × ℝ => tkW S a b k.1 k.2 := by
  simp only [tkW, tkEvD_as_tkEv]
  exact ((continuous_tkEv S a).mul (continuous_tkEv S _)).sub
    ((continuous_tkEv S b).mul (continuous_tkEv S _))

/-! ## Lemma `appK:B1` -/

theorem tk_B1 (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℂ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (hfU : ∀ k ∈ U, tkEv S a k.1 k.2 ≠ 0)
    (hdz : ∀ k ∈ U, dz (fun x y => tkEv S b x y / tkEv S a x y) k.1 k.2 = 0) :
    ∃ c : ℂ, ∀ x y, tkEv S b x y = c * tkEv S a x y := by
  have ha : ∃ k ∈ S, a k ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hne
    apply hfU z hz
    unfold tkEv
    exact Finset.sum_eq_zero fun k hk => by rw [h k hk, zero_mul]
  refine tk_core S a b ha hU hne fun k hk => ?_
  have h1 := hdz k hk
  rw [tk_dz_div S a b (hfU k hk)] at h1
  exact (div_eq_zero_iff.1 h1).resolve_right (pow_ne_zero 2 (hfU k hk))

/-- **Lemma `appK:B1`** (app_kappa1.tex lines 31 to 36), for complex `f`. If `f`, `q` are
trigonometric polynomials (any range) and `∂_z(q/f) = 0` on a nonempty open set `U` where
`f ≠ 0`, then `q = c f`. The paper's `f ≢ 0` is implied by `f ≠ 0` on `U ≠ ∅`; the paper's `f` is
real, here it may be complex (`lemmaB1_real` is the paper's form). Nothing stays on paper. -/
theorem lemmaB1 {f q : ℝ → ℝ → ℂ} (hf : IsTrigPoly f) (hq : IsTrigPoly q)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hfU : ∀ k ∈ U, f k.1 k.2 ≠ 0)
    (hdz : ∀ k ∈ U, dz (fun x y => q x y / f x y) k.1 k.2 = 0) :
    ∃ c : ℂ, ∀ x y, q x y = c * f x y := by
  obtain ⟨S, a, b, rfl, rfl⟩ := tk_common hf hq
  exact tk_B1 S a b hU hne hfU hdz

/-- **Lemma `appK:B1`, the paper's form** (lines 31 to 36): `f` real. -/
theorem lemmaB1_real {f : ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℂ} (hf : IsTrigPoly fun x y => (f x y : ℂ))
    (hq : IsTrigPoly q) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hfU : ∀ k ∈ U, f k.1 k.2 ≠ 0)
    (hdz : ∀ k ∈ U, dz (fun x y => q x y / (f x y : ℂ)) k.1 k.2 = 0) :
    ∃ c : ℂ, ∀ x y, q x y = c * f x y :=
  lemmaB1 hf hq hU hne (fun k hk => by exact_mod_cast hfU k hk) hdz

/-- Lemma `appK:B1` (app_kappa1.tex lines 31 to 36) for every normal form `f = pN A s₁ s₂`
(any `A, s₁, s₂`, not only `pN ≥ 0`; any range of `q`). Normal form: lines 101 to 105. -/
theorem lemmaB1_pN {A s₁ s₂ : ℝ} {q : ℝ → ℝ → ℂ} (hq : IsTrigPoly q) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hfU : ∀ k ∈ U, pN A s₁ s₂ k.1 k.2 ≠ 0)
    (hdz : ∀ k ∈ U, dz (fun x y => q x y / (pN A s₁ s₂ x y : ℂ)) k.1 k.2 = 0) :
    ∃ c : ℂ, ∀ x y, q x y = c * pN A s₁ s₂ x y :=
  lemmaB1_real (isTrigPoly_pN A s₁ s₂) hq hU hne hfU hdz

/-! ## Positivity in Lemma `appK:LB` -/

/-- The open square `(-π, π)²`. -/
def tkO : Set (ℝ × ℝ) := Set.Ioo (-π) π ×ˢ Set.Ioo (-π) π

theorem isOpen_tkO : IsOpen tkO := isOpen_Ioo.prod isOpen_Ioo

theorem zero_mem_tkO : ((0 : ℝ), (0 : ℝ)) ∈ tkO :=
  ⟨⟨by linarith [pi_pos], pi_pos⟩, ⟨by linarith [pi_pos], pi_pos⟩⟩

theorem tkO_sub_square : tkO ⊆ square := fun _ h =>
  ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2⟩

theorem tk_square_integral_pos {G : ℝ × ℝ → ℝ} (hc : Continuous G) (h0 : ∀ k, 0 ≤ G k)
    {k₀ : ℝ × ℝ} (hk₀ : k₀ ∈ tkO) (hpos : 0 < G k₀) : 0 < ∫ k in square, G k := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0)
    (hc.continuousOn.integrableOn_compact square_compact)]
  have hV : IsOpen (tkO ∩ {k | 0 < G k}) := isOpen_tkO.inter (isOpen_lt continuous_const hc)
  have hsub : tkO ∩ {k | 0 < G k} ⊆ Function.support G ∩ square := fun k hk =>
    ⟨Function.mem_support.2 (ne_of_gt hk.2), tkO_sub_square hk.1⟩
  exact lt_of_lt_of_le (hV.measure_pos _ ⟨k₀, hk₀, hpos⟩) (measure_mono hsub)

theorem tk_real_cont {f : ℝ → ℝ → ℝ} (hf : IsTrigPoly fun x y => (f x y : ℂ)) :
    Continuous fun k : ℝ × ℝ => f k.1 k.2 := by
  obtain ⟨S, a, h⟩ := (isTrigPoly_iff _).1 hf
  have hfx : ∀ x y, (f x y : ℂ) = tkEv S a x y := fun x y => congrFun (congrFun h x) y
  have h2 : (fun k : ℝ × ℝ => f k.1 k.2) = fun k => (tkEv S a k.1 k.2).re := by
    funext k
    rw [← hfx, Complex.ofReal_re]
  rw [h2]
  exact Complex.continuous_re.comp (continuous_tkEv S a)

/-- A real trigonometric polynomial `f ≥ 0`, `f ≢ 0`, is positive somewhere in `(-π, π)²`. -/
theorem tk_pos_in_tkO {f : ℝ → ℝ → ℝ} (hf : IsTrigPoly fun x y => (f x y : ℂ))
    (hf0 : ∀ x y, 0 ≤ f x y) (hfne : ∃ x y, f x y ≠ 0) : ∃ k ∈ tkO, 0 < f k.1 k.2 := by
  by_contra hno
  push Not at hno
  obtain ⟨S, a, h⟩ := (isTrigPoly_iff _).1 hf
  have hfx : ∀ x y, (f x y : ℂ) = tkEv S a x y := fun x y => congrFun (congrFun h x) y
  have hz := tk_zero_of_open S a isOpen_tkO ⟨_, zero_mem_tkO⟩ fun k hk => by
    rw [← hfx]
    exact_mod_cast le_antisymm (hno k hk) (hf0 k.1 k.2)
  obtain ⟨x, y, hxy⟩ := hfne
  apply hxy
  have := hz x y
  rw [← hfx] at this
  exact_mod_cast this

/-- **Positivity in Lemma `appK:LB`** (app_kappa1.tex line 43, proof line 46), with `q ≢ 0` in
place of `‖q‖ = 1`. `f ≥ 0` real and `q` complex trigonometric polynomials of any range,
`f ≢ 0`, `q ≢ 0`, `∫_{[-π,π]²} f q = 0`: then `J(q, f) > 0`. -/
theorem lemmaLB_pos {f : ℝ → ℝ → ℝ} (hf : IsTrigPoly fun x y => (f x y : ℂ))
    (hf0 : ∀ x y, 0 ≤ f x y) (hfne : ∃ x y, f x y ≠ 0) {q : ℝ → ℝ → ℂ} (hq : IsTrigPoly q)
    (hqne : ∃ x y, q x y ≠ 0)
    (horth : ∫ k in square, (f k.1 k.2 : ℂ) * q k.1 k.2 = 0) : 0 < J q f := by
  have hfc := tk_real_cont hf
  obtain ⟨S, a, b, hfa, rfl⟩ := tk_common hf hq
  have hfx : ∀ x y, (f x y : ℂ) = tkEv S a x y := fun x y => congrFun (congrFun hfa x) y
  set U := tkO ∩ {k : ℝ × ℝ | 0 < f k.1 k.2} with hUdef
  have hUo : IsOpen U := isOpen_tkO.inter (isOpen_lt continuous_const hfc)
  obtain ⟨k₀, hk₀, hpos₀⟩ := tk_pos_in_tkO hf hf0 hfne
  have hUne : U.Nonempty := ⟨k₀, hk₀, hpos₀⟩
  have hne0 : ∀ k : ℝ × ℝ, 0 < f k.1 k.2 → tkEv S a k.1 k.2 ≠ 0 := fun k hk => by
    rw [← hfx]; exact_mod_cast hk.ne'
  by_contra hJ
  have hJ0 : J (tkEv S b) f = 0 := le_antisymm (not_lt.1 hJ) zero_le
  have hS0 : MeasurableSet (square ∩ {k : ℝ × ℝ | 0 < f k.1 k.2}) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const hfc.measurable)
  have hJH : J (tkEv S b) f = ∫⁻ k in square ∩ {k : ℝ × ℝ | 0 < f k.1 k.2},
      ENNReal.ofReal (‖tkW S a b k.1 k.2 / tkEv S a k.1 k.2 ^ 2‖ ^ 2) := by
    unfold J
    refine setLIntegral_congr_fun hS0 fun k hk => ?_
    have e : (fun x y => tkEv S b x y / (f x y : ℂ)) = fun x y => tkEv S b x y / tkEv S a x y := by
      funext x y; rw [hfx]
    rw [e, tk_dz_div S a b (hne0 k hk.2)]
  have hnum : Continuous fun k : ℝ × ℝ => tkW S a b k.1 k.2 := continuous_tkW S a b
  have hden : Continuous fun k : ℝ × ℝ => tkEv S a k.1 k.2 ^ 2 := (continuous_tkEv S a).pow 2
  have hmeas : Measurable fun k : ℝ × ℝ =>
      ENNReal.ofReal (‖tkW S a b k.1 k.2 / tkEv S a k.1 k.2 ^ 2‖ ^ 2) :=
    ((hnum.measurable.div hden.measurable).norm.pow_const 2).ennreal_ofReal
  rw [hJH] at hJ0
  have hae := (lintegral_eq_zero_iff hmeas).1 hJ0
  have hUsub : U ⊆ square ∩ {k : ℝ × ℝ | 0 < f k.1 k.2} := fun k hk =>
    ⟨tkO_sub_square hk.1, hk.2⟩
  have haeU : ∀ᵐ k ∂(volume.restrict U), tkW S a b k.1 k.2 / tkEv S a k.1 k.2 ^ 2 = 0 := by
    refine ae_restrict_of_ae_restrict_of_subset hUsub ?_
    filter_upwards [hae] with k hk
    simp only [Pi.zero_apply] at hk
    have h2 := le_antisymm (ENNReal.ofReal_eq_zero.1 hk) (sq_nonneg _)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have hcont : ContinuousOn (fun k : ℝ × ℝ => tkW S a b k.1 k.2 / tkEv S a k.1 k.2 ^ 2) U :=
    hnum.continuousOn.div hden.continuousOn fun k hk => pow_ne_zero 2 (hne0 k hk.2)
  have hEq := Measure.eqOn_open_of_ae_eq haeU hUo hcont continuousOn_const
  have hW : ∀ k ∈ U, tkW S a b k.1 k.2 = 0 := fun k hk =>
    (div_eq_zero_iff.1 (hEq hk)).resolve_right (pow_ne_zero 2 (hne0 k hk.2))
  have ha : ∃ k ∈ S, a k ≠ 0 := by
    by_contra h
    push Not at h
    apply hne0 k₀ hpos₀
    unfold tkEv
    exact Finset.sum_eq_zero fun k hk => by rw [h k hk, zero_mul]
  obtain ⟨c, hc⟩ := tk_core S a b ha hUo hUne hW
  have hI : 0 < ∫ k in square, f k.1 k.2 * f k.1 k.2 :=
    tk_square_integral_pos (hfc.mul hfc) (fun k => mul_self_nonneg _) hk₀ (mul_pos hpos₀ hpos₀)
  have horth' : ∫ k in square, (f k.1 k.2 : ℂ) * tkEv S b k.1 k.2
      = c * ((∫ k in square, f k.1 k.2 * f k.1 k.2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [hc, ← hfx]
    push_cast
    ring
  rw [horth'] at horth
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 horth with h | h
    · exact h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hI.ne'
  obtain ⟨x, y, hxy⟩ := hqne
  exact hxy (by rw [hc, hc0, zero_mul])

/-- **Lemma `appK:LB`, positivity, the paper's form** (line 43): `f ≥ 0`, `f ≢ 0`,
`‖q‖²_{L²} = ∫_{[-π,π]²} |q|² = 1` and `∫ f q = 0` give `J(q, f) > 0`. Any normalisation
`∫ |q|² = c > 0` works the same way (only `q ≢ 0` is used). -/
theorem lemmaLB_pos_L2 {f : ℝ → ℝ → ℝ} (hf : IsTrigPoly fun x y => (f x y : ℂ))
    (hf0 : ∀ x y, 0 ≤ f x y) (hfne : ∃ x y, f x y ≠ 0) {q : ℝ → ℝ → ℂ} (hq : IsTrigPoly q)
    (hnorm : ∫ k in square, ‖q k.1 k.2‖ ^ 2 = 1)
    (horth : ∫ k in square, (f k.1 k.2 : ℂ) * q k.1 k.2 = 0) : 0 < J q f := by
  refine lemmaLB_pos hf hf0 hfne hq ?_ horth
  by_contra h
  push Not at h
  simp [h] at hnorm

theorem pN_pi_zero (A s₁ s₂ : ℝ) : pN A s₁ s₂ π 0 = 2 := by
  simp [pN, pA]; ring

/-- Positivity in Lemma `appK:LB` (app_kappa1.tex line 43, proof line 46) for every normal form
`f = pN A s₁ s₂ ≥ 0` (lines 101 to 105) and every
trigonometric polynomial `q` (any range). -/
theorem lemmaLB_pos_pN {A s₁ s₂ : ℝ} (hp : ∀ x y, 0 ≤ pN A s₁ s₂ x y) {q : ℝ → ℝ → ℂ}
    (hq : IsTrigPoly q) (hnorm : ∫ k in square, ‖q k.1 k.2‖ ^ 2 = 1)
    (horth : ∫ k in square, (pN A s₁ s₂ k.1 k.2 : ℂ) * q k.1 k.2 = 0) :
    0 < J q (pN A s₁ s₂) :=
  lemmaLB_pos_L2 (isTrigPoly_pN A s₁ s₂) hp ⟨π, 0, by rw [pN_pi_zero]; norm_num⟩ hq hnorm horth

theorem tk_pA_nonneg {A : ℝ} (hA : 0 ≤ A) (x y : ℝ) : 0 ≤ pA A x y := by
  rcases hA.lt_or_eq with h | h
  · exact pA_nonneg h x y
  · subst h
    have h1 := Real.cos_le_one x
    have h2 := Real.cos_le_one y
    have h3 := Real.neg_one_le_cos x
    have h4 := Real.neg_one_le_cos y
    simp only [pA]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 h4),
      mul_nonneg (sub_nonneg.2 h2) (neg_le_iff_add_nonneg.1 h3)]

/-- Positivity in Lemma `appK:LB` (app_kappa1.tex line 43, proof line 46) for `f = p_A`, `A ≥ 0`,
including the degenerate `A = 0`. -/
theorem lemmaLB_pos_pA {A : ℝ} (hA : 0 ≤ A) {q : ℝ → ℝ → ℂ} (hq : IsTrigPoly q)
    (hnorm : ∫ k in square, ‖q k.1 k.2‖ ^ 2 = 1)
    (horth : ∫ k in square, (pA A k.1 k.2 : ℂ) * q k.1 k.2 = 0) : 0 < J q (pA A) := by
  rw [← pN_zero] at horth ⊢
  exact lemmaLB_pos_pN (by rw [pN_zero]; exact tk_pA_nonneg hA) hq hnorm horth

/-! ## Non-vacuity, and the gauge condition cannot be dropped -/

theorem tk_dz_div_self_mul {f : ℝ → ℝ → ℂ} (hc : Continuous fun k : ℝ × ℝ => f k.1 k.2) (c : ℂ)
    {x y : ℝ} (h0 : f x y ≠ 0) : dz (fun x y => c * f x y / f x y) x y = 0 := by
  have hcx : Continuous fun s : ℝ => f s y := hc.comp (continuous_id.prodMk continuous_const)
  have hcy : Continuous fun s : ℝ => f x s := hc.comp (continuous_const.prodMk continuous_id)
  have hx : (fun s => c * f s y / f s y) =ᶠ[nhds x] fun _ => c := by
    filter_upwards [hcx.continuousAt.eventually_ne h0] with s hs
    exact mul_div_cancel_right₀ c hs
  have hy : (fun s => c * f x s / f x s) =ᶠ[nhds y] fun _ => c := by
    filter_upwards [hcy.continuousAt.eventually_ne h0] with s hs
    exact mul_div_cancel_right₀ c hs
  simp only [dz]
  rw [hx.deriv_eq, hy.deriv_eq, deriv_const, deriv_const]
  ring

/-- `J(c f, f) = 0` for every continuous real `f` and every `c ∈ ℂ`. -/
theorem J_mul_self {f : ℝ → ℝ → ℝ} (hc : Continuous fun k : ℝ × ℝ => f k.1 k.2) (c : ℂ) :
    J (fun x y => c * (f x y : ℂ)) f = 0 := by
  have hcC : Continuous fun k : ℝ × ℝ => (f k.1 k.2 : ℂ) := Complex.continuous_ofReal.comp hc
  have hS0 : MeasurableSet (square ∩ {k : ℝ × ℝ | 0 < f k.1 k.2}) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_const hc.measurable)
  have h0 : ∀ k ∈ square ∩ {k : ℝ × ℝ | 0 < f k.1 k.2},
      ENNReal.ofReal (‖dz (fun x y => c * (f x y : ℂ) / (f x y : ℂ)) k.1 k.2‖ ^ 2) = 0 := by
    intro k hk
    have hd := tk_dz_div_self_mul (f := fun x y => (f x y : ℂ)) hcC c
      (x := k.1) (y := k.2) (by exact_mod_cast (ne_of_gt hk.2))
    rw [hd]
    simp
  unfold J
  rw [setLIntegral_congr_fun hS0 h0, lintegral_zero]

theorem tk_normalize (g : ℝ → ℝ → ℂ) (hI : 0 < ∫ k in square, ‖g k.1 k.2‖ ^ 2) :
    ∫ k in square,
      ‖(((Real.sqrt (∫ k in square, ‖g k.1 k.2‖ ^ 2))⁻¹ : ℝ) : ℂ) * g k.1 k.2‖ ^ 2 = 1 := by
  have h1 : ∀ k : ℝ × ℝ,
      ‖(((Real.sqrt (∫ k in square, ‖g k.1 k.2‖ ^ 2))⁻¹ : ℝ) : ℂ) * g k.1 k.2‖ ^ 2
        = (Real.sqrt (∫ k in square, ‖g k.1 k.2‖ ^ 2))⁻¹ ^ 2 * ‖g k.1 k.2‖ ^ 2 := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [h1]
  rw [integral_const_mul, inv_pow, Real.sq_sqrt hI.le, inv_mul_cancel₀ hI.ne']

theorem pi_half_mem_tkO : (π / 2, (0 : ℝ)) ∈ tkO :=
  ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ⟨by linarith [pi_pos], pi_pos⟩⟩

theorem pA_half_pi_half : pA (1 / 2) (π / 2) 0 = 1 := by
  norm_num [pA]

theorem pA_half_pi_zero : pA (1 / 2) π 0 = 2 := by
  have h := pN_pi_zero (1 / 2) 0 0
  rw [pN_zero] at h
  exact h

theorem continuous_pA_half : Continuous fun k : ℝ × ℝ => pA (1 / 2) k.1 k.2 := by
  unfold pA; fun_prop

/-- The sets `{pN ≠ 0}` used in `lemmaB1_instance`. -/
def tkUN (A s₁ s₂ : ℝ) : Set (ℝ × ℝ) := {k | pN A s₁ s₂ k.1 k.2 ≠ 0}

/-- **Non-vacuity of `lemmaB1`, `lemmaB1_real`, `lemmaB1_pN`.** For every normal form `f = pN A s₁ s₂`,
`q = f` and `U = {f ≠ 0}` satisfy every hypothesis together (and `c = 1`). -/
theorem lemmaB1_instance (A s₁ s₂ : ℝ) :
    IsTrigPoly (fun x y => (pN A s₁ s₂ x y : ℂ)) ∧ IsOpen (tkUN A s₁ s₂) ∧
      (tkUN A s₁ s₂).Nonempty ∧ (∀ k ∈ tkUN A s₁ s₂, pN A s₁ s₂ k.1 k.2 ≠ 0) ∧
      ∀ k ∈ tkUN A s₁ s₂,
        dz (fun x y => (pN A s₁ s₂ x y : ℂ) / (pN A s₁ s₂ x y : ℂ)) k.1 k.2 = 0 := by
  have hcC : Continuous fun k : ℝ × ℝ => (pN A s₁ s₂ k.1 k.2 : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_pN A s₁ s₂)
  refine ⟨isTrigPoly_pN A s₁ s₂, isOpen_ne_fun (continuous_pN A s₁ s₂) continuous_const,
    ⟨(π, 0), ?_⟩, fun k hk => hk, fun k hk => ?_⟩
  · show pN A s₁ s₂ π 0 ≠ 0
    rw [pN_pi_zero]; norm_num
  · have hd := tk_dz_div_self_mul (f := fun x y => (pN A s₁ s₂ x y : ℂ)) hcC 1
      (x := k.1) (y := k.2) (by exact_mod_cast hk)
    simpa only [one_mul] using hd

/-- The normalising constant `‖q_{11/32}‖⁻¹`. -/
def tkC1 : ℂ := (((Real.sqrt (∫ k in square, ‖qb (11 / 32) k.1 k.2‖ ^ 2))⁻¹ : ℝ) : ℂ)

/-- `q_{11/32}/‖q_{11/32}‖`. -/
def tkQ1 (x y : ℝ) : ℂ := tkC1 * qb (11 / 32) x y

theorem qb_pi_half (b : ℝ) : qb b (π / 2) 0 = 1 := by
  norm_num [qb]

theorem tk_qb_norm_pos : 0 < ∫ k in square, ‖qb (11 / 32) k.1 k.2‖ ^ 2 := by
  have hc : Continuous fun k : ℝ × ℝ => qb (11 / 32) k.1 k.2 := by unfold qb; fun_prop
  refine tk_square_integral_pos (hc.norm.pow 2) (fun k => by positivity) pi_half_mem_tkO ?_
  show 0 < ‖qb (11 / 32) (π / 2) 0‖ ^ 2
  rw [qb_pi_half]; norm_num

/-- `∫ p_A q_{11/32} = 0` for every `A`: `p_A` is even and `q_b` is odd (the proof of `qstar_orth`
with `A` in place of `1/2`). -/
theorem tk_orth_pA (A : ℝ) : ∫ k in square, (pA A k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2 = 0 := by
  have h := mp_Ng.setIntegral_preimage_emb me_Ng
    (fun k : ℝ × ℝ => (pA A k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2) square
  rw [preimage_Ng] at h
  have hodd : ∀ k : ℝ × ℝ, (pA A (Ng k).1 (Ng k).2 : ℂ) * qb (11 / 32) (Ng k).1 (Ng k).2
      = -((pA A k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2) := by
    intro k
    simp only [Ng, pA, qb, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  simp only [hodd, integral_neg] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem pA_pi_zero (A : ℝ) : pA A π 0 = 2 := by
  have h := pN_pi_zero A 0 0
  rw [pN_zero] at h
  exact h

theorem tkC1_ne : tkC1 ≠ 0 := by
  unfold tkC1
  rw [Ne, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero tk_qb_norm_pos.le]
  exact tk_qb_norm_pos.ne'

/-- **Non-vacuity of `lemmaLB_pos`, `lemmaLB_pos_L2`, `lemmaLB_pos_pA` and `lemmaLB_pos_pN`
(`s₁ = s₂ = 0`).** For every `A ≥ 0`, including the degenerate `A = 0` (`p⁽⁰⁾`, two zeros),
`f = p_A` and `q = q_{11/32}/‖q_{11/32}‖` satisfy every hypothesis of these theorems together
(`q ≢ 0` as well as `‖q‖ = 1`), and `J(q, p_A) > 0`. -/
theorem lemmaLB_instance {A : ℝ} (hA : 0 ≤ A) :
    IsTrigPoly (fun x y => (pA A x y : ℂ)) ∧ (∀ x y, 0 ≤ pA A x y) ∧
      (∃ x y, pA A x y ≠ 0) ∧ IsTrigPoly tkQ1 ∧ (∃ x y, tkQ1 x y ≠ 0) ∧
      ∫ k in square, ‖tkQ1 k.1 k.2‖ ^ 2 = 1 ∧
      ∫ k in square, (pA A k.1 k.2 : ℂ) * tkQ1 k.1 k.2 = 0 ∧
      0 < J tkQ1 (pA A) := by
  have hT : IsTrigPoly tkQ1 :=
    isTrigPoly_const_mul tkC1 (isTrigPoly_of_rangeOne (qb_mem_Q (11 / 32)).1)
  have hN : ∫ k in square, ‖tkQ1 k.1 k.2‖ ^ 2 = 1 := tk_normalize (qb (11 / 32)) tk_qb_norm_pos
  have hO : ∫ k in square, (pA A k.1 k.2 : ℂ) * tkQ1 k.1 k.2 = 0 := by
    have e : ∀ k : ℝ × ℝ, (pA A k.1 k.2 : ℂ) * tkQ1 k.1 k.2
        = tkC1 * ((pA A k.1 k.2 : ℂ) * qb (11 / 32) k.1 k.2) := fun k => by
      simp only [tkQ1]; ring
    simp_rw [e]
    rw [integral_const_mul, tk_orth_pA, mul_zero]
  have hne : ∃ x y, tkQ1 x y ≠ 0 :=
    ⟨π / 2, 0, by rw [tkQ1, qb_pi_half, mul_one]; exact tkC1_ne⟩
  exact ⟨isTrigPoly_pA _, tk_pA_nonneg hA, ⟨π, 0, by rw [pA_pi_zero]; norm_num⟩,
    hT, hne, hN, hO, lemmaLB_pos_pA hA hT hN hO⟩

/-- The normalising constant `‖p_{1/2}‖⁻¹`. -/
def tkC0 : ℂ := (((Real.sqrt (∫ k in square, ‖(pA (1 / 2) k.1 k.2 : ℂ)‖ ^ 2))⁻¹ : ℝ) : ℂ)

/-- `p_{1/2}/‖p_{1/2}‖`. -/
def tkQ0 (x y : ℝ) : ℂ := tkC0 * (pA (1 / 2) x y : ℂ)

theorem tk_pA_norm_pos : 0 < ∫ k in square, ‖(pA (1 / 2) k.1 k.2 : ℂ)‖ ^ 2 := by
  refine tk_square_integral_pos ((Complex.continuous_ofReal.comp continuous_pA_half).norm.pow 2)
    (fun k => by positivity) pi_half_mem_tkO ?_
  show 0 < ‖(pA (1 / 2) (π / 2) 0 : ℂ)‖ ^ 2
  rw [pA_half_pi_half]; norm_num

/-- **The gauge condition `∫ f q = 0` cannot be dropped in Lemma `appK:LB`** (app_kappa1.tex line 43;
the gauge of line 26). `f = p_{1/2}` and
`q = p_{1/2}/‖p_{1/2}‖` satisfy every other hypothesis of `lemmaLB_pos_L2` (`f ≥ 0`, `f ≢ 0`, both
trigonometric polynomials, `‖q‖ = 1`), violate the gauge (`∫ f q ≠ 0`), and `J(q, f) = 0`. -/
theorem gauge_needed :
    IsTrigPoly (fun x y => (pA (1 / 2) x y : ℂ)) ∧ (∀ x y, 0 ≤ pA (1 / 2) x y) ∧
      (∃ x y, pA (1 / 2) x y ≠ 0) ∧ IsTrigPoly tkQ0 ∧
      ∫ k in square, ‖tkQ0 k.1 k.2‖ ^ 2 = 1 ∧
      ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * tkQ0 k.1 k.2 ≠ 0 ∧
      J tkQ0 (pA (1 / 2)) = 0 := by
  have hT : IsTrigPoly tkQ0 := isTrigPoly_const_mul tkC0 (isTrigPoly_pA _)
  have hN : ∫ k in square, ‖tkQ0 k.1 k.2‖ ^ 2 = 1 :=
    tk_normalize (fun x y => (pA (1 / 2) x y : ℂ)) tk_pA_norm_pos
  have hC : tkC0 ≠ 0 := by
    unfold tkC0
    rw [Ne, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero tk_pA_norm_pos.le]
    exact tk_pA_norm_pos.ne'
  have hO : ∫ k in square, (pA (1 / 2) k.1 k.2 : ℂ) * tkQ0 k.1 k.2 ≠ 0 := by
    have e : ∀ k : ℝ × ℝ, (pA (1 / 2) k.1 k.2 : ℂ) * tkQ0 k.1 k.2
        = tkC0 * ((pA (1 / 2) k.1 k.2 : ℂ) * (pA (1 / 2) k.1 k.2 : ℂ)) := fun k => by
      simp only [tkQ0]; ring
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_ne_zero hC integral_pp_ne
  exact ⟨isTrigPoly_pA _, pA_nonneg (by norm_num), ⟨π, 0, by rw [pA_half_pi_zero]; norm_num⟩,
    hT, hN, hO, J_mul_self continuous_pA_half tkC0⟩

end Qgeo.Sym

#print axioms Qgeo.Sym.lemmaB1
#print axioms Qgeo.Sym.lemmaB1_real
#print axioms Qgeo.Sym.lemmaB1_pN
#print axioms Qgeo.Sym.lemmaB1_instance
#print axioms Qgeo.Sym.lemmaLB_pos
#print axioms Qgeo.Sym.lemmaLB_pos_L2
#print axioms Qgeo.Sym.lemmaLB_pos_pN
#print axioms Qgeo.Sym.lemmaLB_pos_pA
#print axioms Qgeo.Sym.lemmaLB_instance
#print axioms Qgeo.Sym.gauge_needed
#print axioms Qgeo.Sym.J_mul_self
