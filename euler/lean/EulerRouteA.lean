import Qgeo.EulerPlane

/-!
# Route A of `E_proof.md`: the algebraic and finite dimensional core (Sections 2.4, 4.1 to 4.4)

Everything here is pointwise algebra or finite dimensional. Nothing about integrals is proved.

* `frame`, `bub_line`, `projMS_eq_piU` (Section 2.4): `m(tu)` is the bubble on the ray, `(m, s, v)`
  is orthonormal for a unit `u`, and `Π_u w = (m·w) m + (s·w) s`.
* `identity40` (Section 4.2, (4.0)) and `R_decomp`: for a symmetric `M` with `M₃₃ = 0`,
  `(1+t²)² S(M) = 2t(t²-1) a + (t⁴-6t²+1) b`, `(1+t²) vᵀMm = 2tc + (t²-1)e`,
  `R(M) = S(M) s + (vᵀMm) v`.
* `Gc_spec`, `Kc_spec`: the `t`-coefficients of `(1+t²)² S(P)(tu)` and `(1+t²) vᵀP(tu)m` for a matrix
  polynomial `P` of total degree at most three with zero `(3,3)` entries.
* `lemma41`, `lemma42` (Lemmas 4.1 and 4.2): the constants `7510` (hence `C₁₄ = 8000`) and
  `C₁₅ = 6000`, deduced from the coefficient bounds that (U) and (T) deliver. Those bounds are the
  named hypotheses `hG`, `hK`; they are NOT proved here (they rest on the integrals behind (U) and (T),
  see the comments above the two lemmas).
* `lemma43_kernel` (Lemma 4.3, first sentence): `𝒰(P) = 0` iff `P = κ Q₀`, for `P ∈ 𝒫₂`.
* `lemma44_i`, `lemma44_ii` (Lemma 4.4 (i), (ii)) pointwise.
-/

namespace EulerRouteA

open EulerLocal

/-! ### Vectors of `ℝ³` -/

/-- A vector of `ℝ³`. -/
@[ext] structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Dot product. -/
def dot (a b : V3) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z
/-- Squared norm. -/
def nsq (a : V3) : ℝ := dot a a
/-- `a - b`. -/
def vsub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
/-- `c a`. -/
def smul (c : ℝ) (a : V3) : V3 := ⟨c * a.x, c * a.y, c * a.z⟩
/-- `M a` for a symmetric `M`. -/
def mv (M : Sym3) (a : V3) : V3 := ⟨Mv0 M a.x a.y a.z, Mv1 M a.x a.y a.z, Mv2 M a.x a.y a.z⟩
/-- `(m·w) m + (s·w) s`, the projection on `span(m, s)` when `(m, s)` is orthonormal. -/
def projMS (m s w : V3) : V3 :=
  ⟨dot m w * m.x + dot s w * s.x, dot m w * m.y + dot s w * s.y, dot m w * m.z + dot s w * s.z⟩

lemma nsq_nonneg (a : V3) : 0 ≤ nsq a := by
  simp only [nsq, dot]
  linarith [mul_self_nonneg a.x, mul_self_nonneg a.y, mul_self_nonneg a.z]

/-- Cauchy-Schwarz in `ℝ³`. -/
lemma cs (a b : V3) : dot a b ^ 2 ≤ nsq a * nsq b := by
  have key : nsq a * nsq b - dot a b ^ 2 = (a.x * b.y - a.y * b.x) ^ 2 + (a.x * b.z - a.z * b.x) ^ 2
      + (a.y * b.z - a.z * b.y) ^ 2 := by
    simp only [nsq, dot]
    ring
  have : 0 ≤ (a.x * b.y - a.y * b.x) ^ 2 + (a.x * b.z - a.z * b.x) ^ 2
      + (a.y * b.z - a.z * b.y) ^ 2 := by positivity
  linarith

lemma sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

lemma nsq_sub_le (a b : V3) : nsq (vsub a b) ≤ 2 * nsq a + 2 * nsq b := by
  simp only [nsq, dot, vsub]
  nlinarith [sq_nonneg (a.x + b.x), sq_nonneg (a.y + b.y), sq_nonneg (a.z + b.z)]

lemma dot_mv_symm (M : Sym3) (a b : V3) : dot (mv M a) b = dot a (mv M b) := by
  simp only [dot, mv, Mv0, Mv1, Mv2]
  ring

/-! ### Section 2.4: the bubble and the radial frame -/

/-- The bubble `m(z) = (2x, 2y, |z|² - 1)/(1 + |z|²)`. -/
noncomputable def bub (x y : ℝ) : V3 :=
  ⟨2 * x / (1 + x ^ 2 + y ^ 2), 2 * y / (1 + x ^ 2 + y ^ 2), (x ^ 2 + y ^ 2 - 1) / (1 + x ^ 2 + y ^ 2)⟩

/-- `m(tu) = (2tu + (t² - 1) e₃)/(1 + t²)`, `u = (u₀, u₁, 0)`. -/
noncomputable def mF (u0 u1 t : ℝ) : V3 :=
  ⟨2 * t * u0 / (1 + t ^ 2), 2 * t * u1 / (1 + t ^ 2), (t ^ 2 - 1) / (1 + t ^ 2)⟩

/-- `s(t, u) = ((t² - 1) u - 2t e₃)/(1 + t²)`. -/
noncomputable def sF (u0 u1 t : ℝ) : V3 :=
  ⟨(t ^ 2 - 1) * u0 / (1 + t ^ 2), (t ^ 2 - 1) * u1 / (1 + t ^ 2), -(2 * t) / (1 + t ^ 2)⟩

/-- `v = (-u₁, u₀, 0)`. -/
def vF (u0 u1 : ℝ) : V3 := ⟨-u1, u0, 0⟩

/-- `Π_u w = (u·w) u + w₃ e₃`, i.e. `Π_u = u uᵀ + e₃ e₃ᵀ`. -/
def piU (u0 u1 : ℝ) (w : V3) : V3 :=
  ⟨(u0 * w.x + u1 * w.y) * u0, (u0 * w.x + u1 * w.y) * u1, w.z⟩

/-- E_proof 2.4: on the ray `z = tu` (`u` a unit vector of the plane) the bubble is `mF`. -/
lemma bub_line (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) : bub (t * u0) (t * u1) = mF u0 u1 t := by
  have hd : 1 + (t * u0) ^ 2 + (t * u1) ^ 2 = 1 + t ^ 2 := by linear_combination t ^ 2 * hu
  have hn : (t * u0) ^ 2 + (t * u1) ^ 2 - 1 = t ^ 2 - 1 := by linear_combination t ^ 2 * hu
  ext <;> simp only [bub, mF, hd, hn] <;> ring

/-- E_proof 2.4: `(m, s, v)` is an orthonormal frame for every real `t` and unit `u`. -/
lemma frame (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    nsq (mF u0 u1 t) = 1 ∧ nsq (sF u0 u1 t) = 1 ∧ nsq (vF u0 u1) = 1 ∧
    dot (mF u0 u1 t) (sF u0 u1 t) = 0 ∧ dot (mF u0 u1 t) (vF u0 u1) = 0 ∧
    dot (sF u0 u1 t) (vF u0 u1) = 0 := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + t ^ 2) * w = 1 ∧ (1 + t ^ 2)⁻¹ = w :=
    ⟨(1 + t ^ 2)⁻¹, mul_inv_cancel₀ (by positivity), rfl⟩
  simp only [nsq, dot, mF, sF, vF, div_eq_mul_inv, hwd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (4 * t ^ 2 * w ^ 2) * hu + (t ^ 2 * w + w + 1) * hw
  · linear_combination (w ^ 2 * (t - 1) ^ 2 * (t + 1) ^ 2) * hu + (t ^ 2 * w + w + 1) * hw
  · linear_combination hu
  · linear_combination (2 * t * w ^ 2 * (t - 1) * (t + 1)) * hu
  · ring
  · ring

/-- E_proof 2.4: `Π_u` is the projection on `span(m, s)`: `Π_u w = (m·w) m + (s·w) s`. -/
lemma projMS_eq_piU (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (y : V3) :
    projMS (mF u0 u1 t) (sF u0 u1 t) y = piU u0 u1 y := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + t ^ 2) * w = 1 ∧ (1 + t ^ 2)⁻¹ = w :=
    ⟨(1 + t ^ 2)⁻¹, mul_inv_cancel₀ (by positivity), rfl⟩
  ext <;> simp only [projMS, piU, dot, mF, sF, div_eq_mul_inv, hwd]
  · linear_combination (y.x * (t ^ 2 * w + w - 1) * (t ^ 2 * w + w + 1)) * hu
      - ((t ^ 2 * w + w + 1) * (-u0 * u1 * y.y + u1 ^ 2 * y.x - y.x)) * hw
  · linear_combination (u1 * (u0 * y.x + u1 * y.y) * (t ^ 2 * w + w + 1)) * hw
  · linear_combination (y.z * (t ^ 2 * w + w + 1)) * hw

/-! ### Section 4.2: the identity (4.0) -/

/-- `a = uᵀ M u`. -/
def aF (M : Sym3) (u0 u1 : ℝ) : ℝ := qf M u0 u1 0
/-- `b = uᵀ M e₃`. -/
def bF (M : Sym3) (u0 u1 : ℝ) : ℝ := M.a02 * u0 + M.a12 * u1
/-- `c = vᵀ M u`. -/
def cF (M : Sym3) (u0 u1 : ℝ) : ℝ := bil M (-u1) u0 0 u0 u1 0
/-- `e = vᵀ M e₃`. -/
def eF (M : Sym3) (u0 u1 : ℝ) : ℝ := -u1 * M.a02 + u0 * M.a12

/-- **E_proof (4.0).** For a symmetric `M` with `M₃₃ = 0`, a unit `u` and every real `t`:
`(1+t²)² sᵀMm = 2t(t²-1) a + (t⁴-6t²+1) b` and `(1+t²) vᵀMm = 2tc + (t²-1) e`,
with `m = m(tu)`, `s = s(t, u)` and `a, b, c, e` as in Section 4.2. -/
theorem identity40 (M : Sym3) (h33 : M.a22 = 0) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))
      = 2 * t * (t ^ 2 - 1) * aF M u0 u1 + (t ^ 4 - 6 * t ^ 2 + 1) * bF M u0 u1 ∧
    (1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))
      = 2 * t * cF M u0 u1 + (t ^ 2 - 1) * eF M u0 u1 := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + t ^ 2) * w = 1 ∧ (1 + t ^ 2)⁻¹ = w :=
    ⟨(1 + t ^ 2)⁻¹, mul_inv_cancel₀ (by positivity), rfl⟩
  simp only [dot, mv, mF, sF, vF, aF, bF, cF, eF, qf, bil, Mv0, Mv1, Mv2, div_eq_mul_inv, hwd, h33]
  constructor
  · linear_combination (2 * M.a00 * t * (t - 1) * (t + 1) * (t ^ 2 * w + w - 1)
        * (t ^ 2 * w + w + 1)) * hu
      + ((t ^ 2 * w + w + 1) * (-2 * M.a00 * t ^ 3 * u1 ^ 2 + 2 * M.a00 * t ^ 3
        + 2 * M.a00 * t * u1 ^ 2 - 2 * M.a00 * t + 4 * M.a01 * t ^ 3 * u0 * u1
        - 4 * M.a01 * t * u0 * u1 + M.a02 * t ^ 4 * u0 - 6 * M.a02 * t ^ 2 * u0 + M.a02 * u0
        + 2 * M.a11 * t ^ 3 * u1 ^ 2 - 2 * M.a11 * t * u1 ^ 2 + M.a12 * t ^ 4 * u1
        - 6 * M.a12 * t ^ 2 * u1 + M.a12 * u1)) * hw
  · linear_combination (2 * M.a01 * t * (t ^ 2 * w + w - 1)) * hu
      + (-2 * M.a00 * t * u0 * u1 - 4 * M.a01 * t * u1 ^ 2 + 2 * M.a01 * t - M.a02 * t ^ 2 * u1
        + M.a02 * u1 + 2 * M.a11 * t * u0 * u1 + M.a12 * t ^ 2 * u0 - M.a12 * u0) * hw

/-- `R(M) = (I - m mᵀ) M m`. -/
def Rv (M : Sym3) (m : V3) : V3 := vsub (mv M m) (smul (dot m (mv M m)) m)

/-- Completeness of the frame: `|y|² = (m·y)² + (s·y)² + (v·y)²`. -/
lemma frame_complete (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (y : V3) :
    nsq y = dot (mF u0 u1 t) y ^ 2 + dot (sF u0 u1 t) y ^ 2 + dot (vF u0 u1) y ^ 2 := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + t ^ 2) * w = 1 ∧ (1 + t ^ 2)⁻¹ = w :=
    ⟨(1 + t ^ 2)⁻¹, mul_inv_cancel₀ (by positivity), rfl⟩
  simp only [nsq, dot, mF, sF, vF, div_eq_mul_inv, hwd]
  linear_combination (-t ^ 4 * w ^ 2 * y.x ^ 2 - 2 * t ^ 2 * w ^ 2 * y.x ^ 2 - w ^ 2 * y.x ^ 2
      - y.y ^ 2) * hu
    - ((t ^ 2 * w + w + 1) * (2 * u0 * u1 * y.x * y.y - u1 ^ 2 * y.x ^ 2 + u1 ^ 2 * y.y ^ 2
      + y.x ^ 2 + y.z ^ 2)) * hw

lemma dot_Rv_self (M : Sym3) (m : V3) (hmm : nsq m = 1) : dot m (Rv M m) = 0 := by
  simp only [Rv, dot, vsub, smul, nsq] at hmm ⊢
  linear_combination (-(m.x * (mv M m).x + m.y * (mv M m).y + m.z * (mv M m).z)) * hmm

lemma dot_Rv_perp (M : Sym3) (m s : V3) (hms : dot m s = 0) : dot s (Rv M m) = dot s (mv M m) := by
  simp only [Rv, dot, vsub, smul] at hms ⊢
  linear_combination (-(m.x * (mv M m).x + m.y * (mv M m).y + m.z * (mv M m).z)) * hms

/-- E_proof 4.2: `R(M) = S(M) s + (vᵀMm) v` (any symmetric `M`, unit `u`), in the form
`|R(M)|² = S(M)² + (vᵀMm)²`; hence `|S(M)| ≤ |R(M)|` and `|vᵀMm| ≤ |R(M)|`. -/
theorem R_decomp (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    nsq (Rv M (mF u0 u1 t)) = dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2
      + dot (vF u0 u1) (mv M (mF u0 u1 t)) ^ 2 := by
  obtain ⟨hmm, -, -, hms, hmv, -⟩ := frame u0 u1 t hu
  rw [frame_complete u0 u1 t hu (Rv M (mF u0 u1 t)), dot_Rv_self M _ hmm, dot_Rv_perp M _ _ hms,
    dot_Rv_perp M _ _ hmv]
  ring

/-! ### Matrix polynomials along a ray -/

/-- The coefficient of `t^k` in `t ↦ P(tu)`. -/
def dirS (P : Poly3) (u0 u1 : ℝ) : ℕ → Sym3
  | 0 => P.c0
  | 1 => lineS (fun f => u0 * f P.c1 + u1 * f P.c2)
  | 2 => lineS (fun f => u0 ^ 2 * f P.c3 + u0 * u1 * f P.c4 + u1 ^ 2 * f P.c5)
  | 3 => lineS (fun f => u0 ^ 3 * f P.c6 + u0 ^ 2 * u1 * f P.c7 + u0 * u1 ^ 2 * f P.c8
      + u1 ^ 3 * f P.c9)
  | _ => Z0

lemma eval_ray (P : Poly3) (u0 u1 t : ℝ) :
    eval P (t * u0) (t * u1) = cub (dirS P u0 u1 0) (dirS P u0 u1 1) (dirS P u0 u1 2)
      (dirS P u0 u1 3) t := by
  apply Sym3.ext' <;> simp only [eval, ev, cub, dirS, lineS] <;> ring

/-- `a_k(u)`, `b_k(u)`, `c_k(u)`, `e_k(u)`: the `t`-coefficients of `a, b, c, e` along the ray. -/
def ak (P : Poly3) (u0 u1 : ℝ) (k : ℕ) : ℝ := aF (dirS P u0 u1 k) u0 u1
/-- See `ak`. -/
def bk (P : Poly3) (u0 u1 : ℝ) (k : ℕ) : ℝ := bF (dirS P u0 u1 k) u0 u1
/-- See `ak`. -/
def ck (P : Poly3) (u0 u1 : ℝ) (k : ℕ) : ℝ := cF (dirS P u0 u1 k) u0 u1
/-- See `ak`. -/
def ek (P : Poly3) (u0 u1 : ℝ) (k : ℕ) : ℝ := eF (dirS P u0 u1 k) u0 u1

/-- The `t`-coefficients `G_i(u)` of `G = (1+t²)² S(P)(tu) = 2t(t²-1) a + (t⁴-6t²+1) b`. -/
def Gc (P : Poly3) (u0 u1 : ℝ) : ℕ → ℝ
  | 0 => bk P u0 u1 0
  | 1 => -2 * ak P u0 u1 0 + bk P u0 u1 1
  | 2 => -2 * ak P u0 u1 1 - 6 * bk P u0 u1 0 + bk P u0 u1 2
  | 3 => 2 * ak P u0 u1 0 - 2 * ak P u0 u1 2 - 6 * bk P u0 u1 1 + bk P u0 u1 3
  | 4 => 2 * ak P u0 u1 1 - 2 * ak P u0 u1 3 + bk P u0 u1 0 - 6 * bk P u0 u1 2
  | 5 => 2 * ak P u0 u1 2 + bk P u0 u1 1 - 6 * bk P u0 u1 3
  | 6 => 2 * ak P u0 u1 3 + bk P u0 u1 2
  | 7 => bk P u0 u1 3
  | _ => 0

/-- The `t`-coefficients `K_i(u)` of `K = (1+t²) vᵀP(tu)m = 2tc + (t²-1) e`. -/
def Kc (P : Poly3) (u0 u1 : ℝ) : ℕ → ℝ
  | 0 => -ek P u0 u1 0
  | 1 => 2 * ck P u0 u1 0 - ek P u0 u1 1
  | 2 => 2 * ck P u0 u1 1 + ek P u0 u1 0 - ek P u0 u1 2
  | 3 => 2 * ck P u0 u1 2 + ek P u0 u1 1 - ek P u0 u1 3
  | 4 => 2 * ck P u0 u1 3 + ek P u0 u1 2
  | 5 => ek P u0 u1 3
  | _ => 0

/-- `P ∈ 𝒫₃`: total degree at most three and every `(3,3)` entry zero. -/
def InP3 (P : Poly3) : Prop :=
  P.c0.a22 = 0 ∧ P.c1.a22 = 0 ∧ P.c2.a22 = 0 ∧ P.c3.a22 = 0 ∧ P.c4.a22 = 0 ∧ P.c5.a22 = 0 ∧
  P.c6.a22 = 0 ∧ P.c7.a22 = 0 ∧ P.c8.a22 = 0 ∧ P.c9.a22 = 0

/-- `P ∈ 𝒫₂`: `P ∈ 𝒫₃` without cubic part. -/
def InP2 (P : Poly3) : Prop := InP3 P ∧ P.c6 = Z0 ∧ P.c7 = Z0 ∧ P.c8 = Z0 ∧ P.c9 = Z0

lemma eval_a22 (P : Poly3) (hP : InP3 P) (X Y : ℝ) : (eval P X Y).a22 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hP
  simp only [eval, ev, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- **E_proof 4.2, the coefficients `G_i`.** For `P ∈ 𝒫₃`, a unit `u` and every `t`,
`(1+t²)² S(P)(tu) = Σ_{i ≤ 7} G_i(u) tⁱ`. -/
theorem Gc_spec (P : Poly3) (hP : InP3 P) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv (eval P (t * u0) (t * u1)) (mF u0 u1 t))
      = Gc P u0 u1 0 + Gc P u0 u1 1 * t + Gc P u0 u1 2 * t ^ 2 + Gc P u0 u1 3 * t ^ 3
        + Gc P u0 u1 4 * t ^ 4 + Gc P u0 u1 5 * t ^ 5 + Gc P u0 u1 6 * t ^ 6
        + Gc P u0 u1 7 * t ^ 7 := by
  rw [(identity40 _ (eval_a22 P hP _ _) u0 u1 t hu).1, eval_ray]
  simp only [Gc, ak, bk, aF, bF, qf, cub]
  ring

/-- **E_proof 4.2, the coefficients `K_i`.** `(1+t²) vᵀP(tu)m = Σ_{i ≤ 5} K_i(u) tⁱ`. -/
theorem Kc_spec (P : Poly3) (hP : InP3 P) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) * dot (vF u0 u1) (mv (eval P (t * u0) (t * u1)) (mF u0 u1 t))
      = Kc P u0 u1 0 + Kc P u0 u1 1 * t + Kc P u0 u1 2 * t ^ 2 + Kc P u0 u1 3 * t ^ 3
        + Kc P u0 u1 4 * t ^ 4 + Kc P u0 u1 5 * t ^ 5 := by
  rw [(identity40 _ (eval_a22 P hP _ _) u0 u1 t hu).2, eval_ray]
  simp only [Kc, ck, ek, cF, eF, bil, Mv0, Mv1, Mv2, cub]
  ring

/-! ### Operator norms -/

/-- E_proof 4.2, last line of the proof of Lemma 4.1: in the basis `(u, v, e₃)` the columns of
`M Π_u` are `(a, c, b)` and `(b, e, 0)`, so `|M Π_u w|² ≤ (a² + c² + 2b² + e²) |w|²`. -/
lemma piU_norm (M : Sym3) (h33 : M.a22 = 0) (u0 u1 : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv M (piU u0 u1 w)) ≤ (aF M u0 u1 ^ 2 + cF M u0 u1 ^ 2 + 2 * bF M u0 u1 ^ 2
      + eF M u0 u1 ^ 2) * nsq w := by
  set α := u0 * w.x + u1 * w.y
  set a := aF M u0 u1
  set b := bF M u0 u1
  set c := cF M u0 u1
  set e := eF M u0 u1
  have hid : nsq (mv M (piU u0 u1 w)) = (α * a + w.z * b) ^ 2 + (α * c + w.z * e) ^ 2
      + (α * b) ^ 2 := by
    simp only [α, a, b, c, e, nsq, dot, mv, piU, aF, bF, cF, eF, qf, bil, Mv0, Mv1, Mv2, h33]
    linear_combination (-((M.a00 * ((u0 * w.x + u1 * w.y) * u0)
        + M.a01 * ((u0 * w.x + u1 * w.y) * u1) + M.a02 * w.z) ^ 2
      + (M.a01 * ((u0 * w.x + u1 * w.y) * u0) + M.a11 * ((u0 * w.x + u1 * w.y) * u1)
        + M.a12 * w.z) ^ 2)) * hu
  have hα : α ^ 2 + w.z ^ 2 ≤ nsq w := by
    have : nsq w - (α ^ 2 + w.z ^ 2) = (u1 * w.x - u0 * w.y) ^ 2 := by
      simp only [α, nsq, dot]
      linear_combination (-(w.x ^ 2 + w.y ^ 2)) * hu
    nlinarith [sq_nonneg (u1 * w.x - u0 * w.y)]
  have c1 : (α * a + w.z * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (α ^ 2 + w.z ^ 2) := by
    nlinarith [sq_nonneg (a * w.z - b * α)]
  have c2 : (α * c + w.z * e) ^ 2 ≤ (c ^ 2 + e ^ 2) * (α ^ 2 + w.z ^ 2) := by
    nlinarith [sq_nonneg (c * w.z - e * α)]
  have c3 : (α * b) ^ 2 ≤ b ^ 2 * (α ^ 2 + w.z ^ 2) := by nlinarith [sq_nonneg (b * w.z)]
  have hpos : 0 ≤ a ^ 2 + c ^ 2 + 2 * b ^ 2 + e ^ 2 := by positivity
  rw [hid]
  calc (α * a + w.z * b) ^ 2 + (α * c + w.z * e) ^ 2 + (α * b) ^ 2
      ≤ (a ^ 2 + c ^ 2 + 2 * b ^ 2 + e ^ 2) * (α ^ 2 + w.z ^ 2) := by linarith
    _ ≤ (a ^ 2 + c ^ 2 + 2 * b ^ 2 + e ^ 2) * nsq w := mul_le_mul_of_nonneg_left hα hpos

/-- For a symmetric matrix the quadratic form bounds the operator norm (polarisation):
if `|wᵀ M w| ≤ α |w|²` for all `w` then `|M w|² ≤ α² |w|²` for all `w`. -/
lemma opnorm_of_qf (M : Sym3) (α : ℝ) (hα : 0 ≤ α)
    (h : ∀ w : V3, |qf M w.x w.y w.z| ≤ α * nsq w) (w : V3) :
    nsq (mv M w) ≤ α ^ 2 * nsq w := by
  have key : ∀ c : ℝ, qf M (c * w.x + (mv M w).x) (c * w.y + (mv M w).y) (c * w.z + (mv M w).z)
      - qf M (c * w.x - (mv M w).x) (c * w.y - (mv M w).y) (c * w.z - (mv M w).z)
      = 4 * c * nsq (mv M w) := by
    intro c
    simp only [qf, nsq, dot, mv, Mv0, Mv1, Mv2]
    ring
  have hs : ∀ c : ℝ, nsq ⟨c * w.x + (mv M w).x, c * w.y + (mv M w).y, c * w.z + (mv M w).z⟩
      + nsq ⟨c * w.x - (mv M w).x, c * w.y - (mv M w).y, c * w.z - (mv M w).z⟩
      = 2 * c ^ 2 * nsq w + 2 * nsq (mv M w) := by
    intro c
    simp only [nsq, dot]
    ring
  have hy := nsq_nonneg (mv M w)
  have hw := nsq_nonneg w
  rcases hα.eq_or_lt with h0 | hpos
  · subst h0
    have h1 := h ⟨1 * w.x + (mv M w).x, 1 * w.y + (mv M w).y, 1 * w.z + (mv M w).z⟩
    have h2 := h ⟨1 * w.x - (mv M w).x, 1 * w.y - (mv M w).y, 1 * w.z - (mv M w).z⟩
    simp only [zero_mul] at h1 h2
    have e1 := abs_nonpos_iff.1 h1
    have e2 := abs_nonpos_iff.1 h2
    have k1 := key 1
    rw [e1, e2] at k1
    nlinarith
  · have h1 := h ⟨α * w.x + (mv M w).x, α * w.y + (mv M w).y, α * w.z + (mv M w).z⟩
    have h2 := h ⟨α * w.x - (mv M w).x, α * w.y - (mv M w).y, α * w.z - (mv M w).z⟩
    have k1 := key α
    have s1 := hs α
    have a1 := (abs_le.1 h1).2
    have a2 := (abs_le.1 h2).1
    have hA : 4 * α * nsq (mv M w)
        ≤ α * nsq ⟨α * w.x + (mv M w).x, α * w.y + (mv M w).y, α * w.z + (mv M w).z⟩
          + α * nsq ⟨α * w.x - (mv M w).x, α * w.y - (mv M w).y, α * w.z - (mv M w).z⟩ := by
      linarith
    have hB : α * nsq ⟨α * w.x + (mv M w).x, α * w.y + (mv M w).y, α * w.z + (mv M w).z⟩
          + α * nsq ⟨α * w.x - (mv M w).x, α * w.y - (mv M w).y, α * w.z - (mv M w).z⟩
        = α * (2 * α ^ 2 * nsq w + 2 * nsq (mv M w)) := by
      rw [← s1]
      ring
    have hC : α * (2 * nsq (mv M w)) ≤ α * (2 * α ^ 2 * nsq w) := by
      rw [hB] at hA
      linarith
    have hD := le_of_mul_le_mul_left hC hpos
    linarith

/-! ### Lemma 4.1 -/

/-- Two sided bound `-M ≤ x ≤ M`. -/
abbrev Bd (x M : ℝ) : Prop := -M ≤ x ∧ x ≤ M

lemma bd_of_sq {x M : ℝ} (hM : 0 ≤ M) (h : x ^ 2 ≤ M ^ 2) : Bd x M :=
  abs_le_of_sq_le_sq' h hM

lemma sq_of_bd {x M : ℝ} (h : Bd x M) : x ^ 2 ≤ M ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  nlinarith

lemma bd_mul {a A s : ℝ} (ha : Bd a A) (hs : -1 ≤ s ∧ s ≤ 1) : Bd (a * s) A := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨s1, s2⟩ := hs
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 s2),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 s1),
    mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ s + 1 by linarith),
    mul_nonneg (show 0 ≤ a + A by linarith) (sub_nonneg.2 s2)]

lemma bd_poly2 {a0 a1 a2 A0 A1 A2 t : ℝ} (h0 : Bd a0 A0) (h1 : Bd a1 A1) (h2 : Bd a2 A2)
    (ht : -1 ≤ t ∧ t ≤ 1) : Bd (a0 + a1 * t + a2 * t ^ 2) (A0 + A1 + A2) := by
  have ht2 : -1 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨p1, p2⟩ := bd_mul h1 ht
  obtain ⟨q1, q2⟩ := bd_mul h2 ht2
  obtain ⟨r1, r2⟩ := h0
  exact ⟨by linarith, by linarith⟩

lemma dirS3_zero (P : Poly3) (hP : InP2 P) (u0 u1 : ℝ) :
    ak P u0 u1 3 = 0 ∧ bk P u0 u1 3 = 0 ∧ ck P u0 u1 3 = 0 ∧ ek P u0 u1 3 = 0 := by
  obtain ⟨-, h6, h7, h8, h9⟩ := hP
  simp only [ak, bk, ck, ek, dirS, lineS, aF, bF, cF, eF, qf, bil, Mv0, Mv1, Mv2, h6, h7, h8, h9, Z0]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The coefficient bounds of the proof of Lemma 4.1 at one direction `u`. Hypotheses: what (U) and
(T) give at `u`, `G_i(u)² ≤ 9 · 6480 · (4ϱ)²` (`i ≤ 6`) and `K_i(u)² ≤ 9 · 192 · (2ϱ)²` (`i ≤ 4`). -/
lemma bounds41 (P : Poly3) (hP : InP2 P) (ϱ : ℝ) (hϱ : 0 ≤ ϱ) (u0 u1 : ℝ)
    (hG : ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 9 * 6480 * (4 * ϱ) ^ 2)
    (hK : ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 9 * 192 * (2 * ϱ) ^ 2) :
    Bd (ak P u0 u1 0) (875 * ϱ) ∧ Bd (ak P u0 u1 1) (4000 * ϱ) ∧ Bd (ak P u0 u1 2) (875 * ϱ) ∧
    Bd (bk P u0 u1 0) (1000 * ϱ) ∧ Bd (bk P u0 u1 1) (750 * ϱ) ∧ Bd (bk P u0 u1 2) (1000 * ϱ) ∧
    Bd (ek P u0 u1 0) (100 * ϱ) ∧ Bd (ek P u0 u1 2) (100 * ϱ) ∧
    Bd (Kc P u0 u1 1) (100 * ϱ) ∧ Bd (Kc P u0 u1 2) (100 * ϱ) ∧ Bd (Kc P u0 u1 3) (100 * ϱ) := by
  obtain ⟨a3, b3, c3, e3⟩ := dirS3_zero P hP u0 u1
  have g : ∀ i ≤ 6, Bd (Gc P u0 u1 i) (1000 * ϱ) := fun i hi =>
    bd_of_sq (by linarith) (by nlinarith [hG i hi, sq_nonneg ϱ])
  have k : ∀ i ≤ 4, Bd (Kc P u0 u1 i) (100 * ϱ) := fun i hi =>
    bd_of_sq (by linarith) (by nlinarith [hK i hi, sq_nonneg ϱ])
  obtain ⟨g0, g0'⟩ := g 0 (by norm_num)
  obtain ⟨g1, g1'⟩ := g 1 (by norm_num)
  obtain ⟨g2, g2'⟩ := g 2 (by norm_num)
  obtain ⟨g3, g3'⟩ := g 3 (by norm_num)
  obtain ⟨g4, g4'⟩ := g 4 (by norm_num)
  obtain ⟨g5, g5'⟩ := g 5 (by norm_num)
  obtain ⟨g6, g6'⟩ := g 6 (by norm_num)
  obtain ⟨k0, k0'⟩ := k 0 (by norm_num)
  obtain ⟨k1, k1'⟩ := k 1 (by norm_num)
  obtain ⟨k2, k2'⟩ := k 2 (by norm_num)
  obtain ⟨k3, k3'⟩ := k 3 (by norm_num)
  obtain ⟨k4, k4'⟩ := k 4 (by norm_num)
  simp only [Gc, a3, b3] at g0 g0' g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' g6 g6'
  simp only [Kc, c3] at k0 k0' k4 k4'
  -- the recovery formulas of E_proof 4.2: `b₀ = G₀`, `b₂ = G₆`, `b₁ = -(G₁+G₃+G₅)/4`,
  -- `a₀ = (b₁-G₁)/2`, `a₁ = (b₂-6b₀-G₂)/2`, `a₂ = (G₅-b₁)/2`, `e₀ = -K₀`, `e₂ = K₄`
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨k1, k1'⟩, ⟨k2, k2'⟩, ⟨k3, k3'⟩⟩

/-- Polarisation: `c₀(u) = vᵀ P(0) u` is half the difference of `a₀` at the unit vectors
`(u ± v)/√2`. -/
lemma c0_polar (P : Poly3) (u0 u1 k : ℝ) (hk : k ^ 2 = 1 / 2) :
    2 * ck P u0 u1 0 = ak P (k * (u0 - u1)) (k * (u1 + u0)) 0 - ak P (k * (u0 + u1)) (k * (u1 - u0)) 0 := by
  simp only [ck, ak, dirS, aF, cF, qf, bil, Mv0, Mv1, Mv2]
  linear_combination (-4 * (-P.c0.a00 * u0 * u1 + P.c0.a01 * u0 ^ 2 - P.c0.a01 * u1 ^ 2
    + P.c0.a11 * u0 * u1)) * hk

/-- **Lemma 4.1 of E_proof (inequality (14)), deduction of the constant.**
`P ∈ 𝒫₂`, `ϱ ≥ 0` stands for `‖R(P)‖₂`.

Named hypotheses, NOT proved in Lean: `hG` and `hK`, for every unit `u`,
`G_i(u)² ≤ 9 · 6480 · (4ϱ)²` (`i ≤ 6`) and `K_i(u)² ≤ 9 · 192 · (2ϱ)²` (`i ≤ 4`). In E_proof they
come from `‖G‖₂ ≤ 4ϱ`, `‖K‖₂ ≤ 2ϱ` (pointwise `|G| ≤ 4|R(P)|`, `|K| ≤ 2|R(P)|` on `B₁`, by
`R_decomp`), then (U) with `γ₆² = 6480`, `γ₄² = 192` at each angle (the Gram form of (U) is proved
in `EulerGram.lean`; the identity `∫ q² |t| dt = qᵀ G q` is not) and (T) with `2q + 1 = 9` (not in
Lean). `Gc_spec`, `Kc_spec` identify `G_i`, `K_i` as the `t`-coefficients.

Conclusion: `|P(tu) Π_u w|² ≤ (7510 ϱ)² |w|²` for `|t| ≤ 1`, unit `u` and every `w`, that is
`𝒰(P) ≤ 7510 ϱ`. -/
theorem lemma41 (P : Poly3) (hP : InP2 P) (ϱ : ℝ) (hϱ : 0 ≤ ϱ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 9 * 6480 * (4 * ϱ) ^ 2)
    (hK : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 9 * 192 * (2 * ϱ) ^ 2)
    (t u0 u1 : ℝ) (ht : |t| ≤ 1) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7510 * ϱ) ^ 2 * nsq w := by
  have ht' := abs_le.1 ht
  have hP3 : InP3 P := by
    obtain ⟨h, -⟩ := hP
    exact h
  obtain ⟨a3, b3, c3, e3⟩ := dirS3_zero P hP u0 u1
  obtain ⟨A0, A1, A2, B0, B1, B2, E0, E2, K1, K2, K3⟩ :=
    bounds41 P hP ϱ hϱ u0 u1 (hG u0 u1 hu) (hK u0 u1 hu)
  -- `c₀` by polarisation at `(u ± v)/√2`
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k ^ 2 = 1 / 2 :=
    ⟨Real.sqrt 2 / 2, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hp : (k * (u0 - u1)) ^ 2 + (k * (u1 + u0)) ^ 2 = 1 := by
    linear_combination (2 * (u0 ^ 2 + u1 ^ 2)) * hk + hu
  have hm : (k * (u0 + u1)) ^ 2 + (k * (u1 - u0)) ^ 2 = 1 := by
    linear_combination (2 * (u0 ^ 2 + u1 ^ 2)) * hk + hu
  obtain ⟨Ap, -⟩ := bounds41 P hP ϱ hϱ _ _ (hG _ _ hp) (hK _ _ hp)
  obtain ⟨Am, -⟩ := bounds41 P hP ϱ hϱ _ _ (hG _ _ hm) (hK _ _ hm)
  have pol := c0_polar P u0 u1 k hk
  have C0 : Bd (ck P u0 u1 0) (875 * ϱ) := by
    obtain ⟨p1, p2⟩ := Ap
    obtain ⟨m1, m2⟩ := Am
    exact ⟨by linarith, by linarith⟩
  -- the remaining recovery formulas: `e₁ = 2c₀ - K₁`, `c₁ = (K₂-e₀+e₂)/2`, `c₂ = (K₃-e₁)/2`
  simp only [Kc, e3] at K1 K2 K3
  have E1 : Bd (ek P u0 u1 1) (1850 * ϱ) := by
    obtain ⟨x1, x2⟩ := C0
    obtain ⟨y1, y2⟩ := K1
    exact ⟨by linarith, by linarith⟩
  have C1 : Bd (ck P u0 u1 1) (150 * ϱ) := by
    obtain ⟨x1, x2⟩ := K2
    obtain ⟨y1, y2⟩ := E0
    obtain ⟨z1, z2⟩ := E2
    exact ⟨by linarith, by linarith⟩
  have C2 : Bd (ck P u0 u1 2) (975 * ϱ) := by
    obtain ⟨x1, x2⟩ := K3
    obtain ⟨y1, y2⟩ := E1
    exact ⟨by linarith, by linarith⟩
  -- the values along the ray
  have M33 := eval_a22 P hP3 (t * u0) (t * u1)
  have ha : aF (eval P (t * u0) (t * u1)) u0 u1
      = ak P u0 u1 0 + ak P u0 u1 1 * t + ak P u0 u1 2 * t ^ 2 := by
    rw [eval_ray]
    have := a3
    simp only [ak, aF, qf, cub] at this ⊢
    linear_combination t ^ 3 * this
  have hb : bF (eval P (t * u0) (t * u1)) u0 u1
      = bk P u0 u1 0 + bk P u0 u1 1 * t + bk P u0 u1 2 * t ^ 2 := by
    rw [eval_ray]
    have := b3
    simp only [bk, bF, cub] at this ⊢
    linear_combination t ^ 3 * this
  have hc : cF (eval P (t * u0) (t * u1)) u0 u1
      = ck P u0 u1 0 + ck P u0 u1 1 * t + ck P u0 u1 2 * t ^ 2 := by
    rw [eval_ray]
    have := c3
    simp only [ck, cF, bil, Mv0, Mv1, Mv2, cub] at this ⊢
    linear_combination t ^ 3 * this
  have he : eF (eval P (t * u0) (t * u1)) u0 u1
      = ek P u0 u1 0 + ek P u0 u1 1 * t + ek P u0 u1 2 * t ^ 2 := by
    rw [eval_ray]
    have := e3
    simp only [ek, eF, cub] at this ⊢
    linear_combination t ^ 3 * this
  have BA := sq_of_bd (bd_poly2 A0 A1 A2 ht')
  have BB := sq_of_bd (bd_poly2 B0 B1 B2 ht')
  have BC := sq_of_bd (bd_poly2 C0 C1 C2 ht')
  have BE := sq_of_bd (bd_poly2 E0 E1 E2 ht')
  rw [← ha] at BA
  rw [← hb] at BB
  rw [← hc] at BC
  rw [← he] at BE
  have hn := piU_norm (eval P (t * u0) (t * u1)) M33 u0 u1 hu w
  have hw := nsq_nonneg w
  -- `5750² + 2000² + 2·2750² + 2050² = 56 390 000 ≤ 7510² = 56 400 100`
  have hsum : aF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + cF (eval P (t * u0) (t * u1)) u0 u1 ^ 2
      + 2 * bF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + eF (eval P (t * u0) (t * u1)) u0 u1 ^ 2
      ≤ (7510 * ϱ) ^ 2 := by nlinarith
  calc nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w))
      ≤ (aF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + cF (eval P (t * u0) (t * u1)) u0 u1 ^ 2
        + 2 * bF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + eF (eval P (t * u0) (t * u1)) u0 u1 ^ 2)
          * nsq w := hn
    _ ≤ (7510 * ϱ) ^ 2 * nsq w := mul_le_mul_of_nonneg_right hsum hw

/-- Lemma 4.1 with the constant of E_proof, `C₁₄ = 8000`. Same named hypotheses as `lemma41`. -/
theorem lemma41_C14 (P : Poly3) (hP : InP2 P) (ϱ : ℝ) (hϱ : 0 ≤ ϱ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 9 * 6480 * (4 * ϱ) ^ 2)
    (hK : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 9 * 192 * (2 * ϱ) ^ 2)
    (t u0 u1 : ℝ) (ht : |t| ≤ 1) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (8000 * ϱ) ^ 2 * nsq w := by
  have h := lemma41 P hP ϱ hϱ hG hK t u0 u1 ht hu w
  have hw := nsq_nonneg w
  have : (7510 * ϱ) ^ 2 ≤ (8000 * ϱ) ^ 2 := by nlinarith [sq_nonneg ϱ]
  exact le_trans h (mul_le_mul_of_nonneg_right this hw)

/-! ### Lemma 4.2 -/

/-- **Lemma 4.2 of E_proof (inequality (15)), deduction of the constant `C₁₅ = 6000`.**
`P ∈ 𝒫₃`, `σ ≥ 0` stands for `‖S(P)‖₂`.

Named hypothesis, NOT proved in Lean: `hG`, for every unit `u` and `i ≤ 7`,
`G_i(u)² ≤ 11 · 29400 · (4σ)²`. In E_proof it comes from `‖G‖₂ ≤ 4σ`, (U) with `γ₇² = 29400`
(Gram form in `EulerGram.lean`, integral identity not in Lean) and (T) with `2q + 1 = 11` (not in
Lean).

Conclusion: `|wᵀ P(0) w| ≤ 6000 σ |w|²` and `|P(0) w|² ≤ (6000 σ)² |w|²` for every `w`. -/
theorem lemma42 (P : Poly3) (hP : InP3 P) (σ : ℝ) (hσ : 0 ≤ σ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 7, Gc P u0 u1 i ^ 2 ≤ 11 * 29400 * (4 * σ) ^ 2) :
    (∀ w : V3, |qf (eval P 0 0) w.x w.y w.z| ≤ 6000 * σ * nsq w) ∧
    (∀ w : V3, nsq (mv (eval P 0 0) w) ≤ (6000 * σ) ^ 2 * nsq w) := by
  have h00 : eval P 0 0 = P.c0 := by
    apply Sym3.ext' <;> simp only [eval, ev] <;> ring
  -- at every unit `u`: `|b₀(u)| ≤ 2400σ`, `|a₀(u)| ≤ 3600σ`
  have dir : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 →
      Bd (aF P.c0 u0 u1) (3600 * σ) ∧ Bd (bF P.c0 u0 u1) (2400 * σ) := by
    intro u0 u1 hu
    have g : ∀ i ≤ 7, Bd (Gc P u0 u1 i) (2400 * σ) := fun i hi =>
      bd_of_sq (by linarith) (by nlinarith [hG u0 u1 hu i hi, sq_nonneg σ])
    obtain ⟨g0, g0'⟩ := g 0 (by norm_num)
    obtain ⟨g1, g1'⟩ := g 1 (by norm_num)
    obtain ⟨g3, g3'⟩ := g 3 (by norm_num)
    obtain ⟨g5, g5'⟩ := g 5 (by norm_num)
    obtain ⟨g7, g7'⟩ := g 7 (by norm_num)
    simp only [Gc, ak, bk, dirS] at g0 g0' g1 g1' g3 g3' g5 g5' g7 g7'
    -- `b₀ = G₀`, `b₃ = G₇`, `b₁ = -(G₁+G₃+G₅+G₇)/4 - b₃`, `a₀ = (b₁ - G₁)/2`
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hq : ∀ w : V3, |qf P.c0 w.x w.y w.z| ≤ 6000 * σ * nsq w := by
    intro w
    have h33 : P.c0.a22 = 0 := by
      obtain ⟨h, -⟩ := hP
      exact h
    set r2 := w.x ^ 2 + w.y ^ 2 with hr2
    have hsplit : qf P.c0 w.x w.y w.z = qf P.c0 w.x w.y 0 + 2 * w.z * bF P.c0 w.x w.y := by
      simp only [qf, bF, h33]
      ring
    rcases (show 0 ≤ r2 by positivity).eq_or_lt with hz | hpos
    · have hx2 : w.x ^ 2 = 0 := by nlinarith [sq_nonneg w.x, sq_nonneg w.y]
      have hy2 : w.y ^ 2 = 0 := by nlinarith [sq_nonneg w.x, sq_nonneg w.y]
      have hx : w.x = 0 := (pow_eq_zero_iff two_ne_zero).1 hx2
      have hy : w.y = 0 := (pow_eq_zero_iff two_ne_zero).1 hy2
      have e : qf P.c0 w.x w.y 0 + 2 * w.z * bF P.c0 w.x w.y = 0 := by
        rw [hx, hy]
        simp only [qf, bF]
        ring
      rw [hsplit, e, abs_zero]
      exact mul_nonneg (by linarith) (nsq_nonneg w)
    · set s := Real.sqrt r2
      have hs2 : s ^ 2 = r2 := Real.sq_sqrt hpos.le
      have hs0 : 0 < s := Real.sqrt_pos.2 hpos
      set k := s⁻¹
      have hks : k * s = 1 := inv_mul_cancel₀ hs0.ne'
      have hu : (k * w.x) ^ 2 + (k * w.y) ^ 2 = 1 := by
        linear_combination (-k ^ 2) * hr2 + k ^ 2 * hs2.symm + (k * s + 1) * hks
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := dir _ _ hu
      have ea : aF P.c0 (k * w.x) (k * w.y) = k ^ 2 * qf P.c0 w.x w.y 0 := by
        simp only [aF, qf]
        ring
      have eb : bF P.c0 (k * w.x) (k * w.y) = k * bF P.c0 w.x w.y := by
        simp only [bF]
        ring
      rw [ea] at a1 a2
      rw [eb] at b1 b2
      set A := qf P.c0 w.x w.y 0
      set B := bF P.c0 w.x w.y
      have eA : A = s ^ 2 * (k ^ 2 * A) := by linear_combination (-A * (k * s + 1)) * hks
      have eB : B = s * (k * B) := by linear_combination (-B) * hks
      have hs2' : 0 ≤ s ^ 2 := by positivity
      have A1 : A ≤ 3600 * σ * r2 := by
        rw [eA, ← hs2]
        nlinarith [mul_le_mul_of_nonneg_left a2 hs2']
      have A2 : -(3600 * σ * r2) ≤ A := by
        rw [eA, ← hs2]
        nlinarith [mul_le_mul_of_nonneg_left a1 hs2']
      -- `|2 w₃ B| ≤ 2400 σ (w₃² + s²)` from `|kB| ≤ 2400σ` and `B = s (kB)`
      have L1 : 0 ≤ 2400 * σ + k * B := by linarith
      have L2 : 0 ≤ 2400 * σ - k * B := by linarith
      have Bp : 2 * w.z * B ≤ 2400 * σ * (w.z ^ 2 + s ^ 2) := by
        rw [eB]
        nlinarith [mul_nonneg L1 (sq_nonneg (w.z - s)), mul_nonneg L2 (sq_nonneg (w.z + s))]
      have Bm : -(2400 * σ * (w.z ^ 2 + s ^ 2)) ≤ 2 * w.z * B := by
        rw [eB]
        nlinarith [mul_nonneg L1 (sq_nonneg (w.z + s)), mul_nonneg L2 (sq_nonneg (w.z - s))]
      have hn : nsq w = r2 + w.z ^ 2 := by
        simp only [nsq, dot, hr2]
        ring
      rw [hsplit, abs_le, hn]
      rw [hs2] at Bp Bm
      constructor <;> nlinarith [mul_nonneg hσ (sq_nonneg w.z)]
  refine ⟨fun w => by rw [h00]; exact hq w, fun w => ?_⟩
  rw [h00]
  exact opnorm_of_qf P.c0 (6000 * σ) (by linarith) hq w

/-! ### Lemma 4.3, first sentence -/

/-- `𝒰(P) = 0`, unfolded: `P(tu) Π_u = 0` for `|t| ≤ 1` and unit `u` (`𝒰` is a supremum of
operator norms of these matrices). -/
def UZero (P : Poly3) : Prop :=
  ∀ t u0 u1 : ℝ, |t| ≤ 1 → u0 ^ 2 + u1 ^ 2 = 1 → ∀ w : V3,
    mv (eval P (t * u0) (t * u1)) (piU u0 u1 w) = ⟨0, 0, 0⟩

/-- `κ Q₀`, `Q₀(x, y) = [[y², -xy, 0], [-xy, x², 0], [0, 0, 0]]`. -/
def kQ0 (κ : ℝ) : Poly3 :=
  ⟨Z0, Z0, Z0, ⟨0, 0, 0, κ, 0, 0⟩, ⟨0, -κ, 0, 0, 0, 0⟩, ⟨κ, 0, 0, 0, 0, 0⟩, Z0, Z0, Z0, Z0⟩

lemma poly3_ext {P Q : Poly3} (h0 : P.c0 = Q.c0) (h1 : P.c1 = Q.c1) (h2 : P.c2 = Q.c2)
    (h3 : P.c3 = Q.c3) (h4 : P.c4 = Q.c4) (h5 : P.c5 = Q.c5) (h6 : P.c6 = Q.c6) (h7 : P.c7 = Q.c7)
    (h8 : P.c8 = Q.c8) (h9 : P.c9 = Q.c9) : P = Q := by
  cases P
  cases Q
  simp only [Poly3.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Lemma 4.3 of E_proof, first sentence, algebraic form.** For a matrix polynomial `P` of degree at
most two (no cubic part): `𝒰(P) = 0` if and only if `P = κ Q₀` for some real `κ`. The `(3,3)`
entries need not be assumed zero (`P(z) e₃ = 0` forces it), so this is slightly stronger than the
statement for `P ∈ 𝒫₂`. -/
theorem lemma43_kernel (P : Poly3) (hdeg : P.c6 = Z0 ∧ P.c7 = Z0 ∧ P.c8 = Z0 ∧ P.c9 = Z0) :
    UZero P ↔ ∃ κ : ℝ, P = kQ0 κ := by
  constructor
  · intro hU
    obtain ⟨h6, h7, h8, h9⟩ := hdeg
    have s1 := hU 0 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s1x := congrArg V3.x s1
    have s1y := congrArg V3.y s1
    have s1z := congrArg V3.z s1
    have s2 := hU 0 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s2x := congrArg V3.x s2
    have s2y := congrArg V3.y s2
    have s2z := congrArg V3.z s2
    have s3 := hU 0 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s3x := congrArg V3.x s3
    have s3y := congrArg V3.y s3
    have s3z := congrArg V3.z s3
    have s4 := hU 0 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s4x := congrArg V3.x s4
    have s4y := congrArg V3.y s4
    have s4z := congrArg V3.z s4
    have s5 := hU 0 (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s5x := congrArg V3.x s5
    have s5y := congrArg V3.y s5
    have s5z := congrArg V3.z s5
    have s6 := hU 0 (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s6x := congrArg V3.x s6
    have s6y := congrArg V3.y s6
    have s6z := congrArg V3.z s6
    have s7 := hU 0 (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s7x := congrArg V3.x s7
    have s7y := congrArg V3.y s7
    have s7z := congrArg V3.z s7
    have s8 := hU 0 (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s8x := congrArg V3.x s8
    have s8y := congrArg V3.y s8
    have s8z := congrArg V3.z s8
    have s9 := hU 1 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s9x := congrArg V3.x s9
    have s9y := congrArg V3.y s9
    have s9z := congrArg V3.z s9
    have s10 := hU 1 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s10x := congrArg V3.x s10
    have s10y := congrArg V3.y s10
    have s10z := congrArg V3.z s10
    have s11 := hU 1 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s11x := congrArg V3.x s11
    have s11y := congrArg V3.y s11
    have s11z := congrArg V3.z s11
    have s12 := hU 1 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s12x := congrArg V3.x s12
    have s12y := congrArg V3.y s12
    have s12z := congrArg V3.z s12
    have s13 := hU 1 (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s13x := congrArg V3.x s13
    have s13y := congrArg V3.y s13
    have s13z := congrArg V3.z s13
    have s14 := hU 1 (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s14x := congrArg V3.x s14
    have s14y := congrArg V3.y s14
    have s14z := congrArg V3.z s14
    have s15 := hU 1 (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s15x := congrArg V3.x s15
    have s15y := congrArg V3.y s15
    have s15z := congrArg V3.z s15
    have s16 := hU 1 (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s16x := congrArg V3.x s16
    have s16y := congrArg V3.y s16
    have s16z := congrArg V3.z s16
    have s17 := hU (-1) 1 0 (by norm_num) (by norm_num) ⟨1, 0, 0⟩
    have s17x := congrArg V3.x s17
    have s17y := congrArg V3.y s17
    have s17z := congrArg V3.z s17
    have s18 := hU (-1) 1 0 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s18x := congrArg V3.x s18
    have s18y := congrArg V3.y s18
    have s18z := congrArg V3.z s18
    have s19 := hU (-1) 0 1 (by norm_num) (by norm_num) ⟨0, 1, 0⟩
    have s19x := congrArg V3.x s19
    have s19y := congrArg V3.y s19
    have s19z := congrArg V3.z s19
    have s20 := hU (-1) 0 1 (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s20x := congrArg V3.x s20
    have s20y := congrArg V3.y s20
    have s20z := congrArg V3.z s20
    have s21 := hU (-1) (3/5) (4/5) (by norm_num) (by norm_num) ⟨(3/5), (4/5), 0⟩
    have s21x := congrArg V3.x s21
    have s21y := congrArg V3.y s21
    have s21z := congrArg V3.z s21
    have s22 := hU (-1) (3/5) (4/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s22x := congrArg V3.x s22
    have s22y := congrArg V3.y s22
    have s22z := congrArg V3.z s22
    have s23 := hU (-1) (4/5) (3/5) (by norm_num) (by norm_num) ⟨(4/5), (3/5), 0⟩
    have s23x := congrArg V3.x s23
    have s23y := congrArg V3.y s23
    have s23z := congrArg V3.z s23
    have s24 := hU (-1) (4/5) (3/5) (by norm_num) (by norm_num) ⟨0, 0, 1⟩
    have s24x := congrArg V3.x s24
    have s24y := congrArg V3.y s24
    have s24z := congrArg V3.z s24
    simp only [mv, piU, eval, ev, Mv0, Mv1, Mv2, h6, h7, h8, h9, Z0] at s1x s1y s1z s2x s2y s2z s3x s3y s3z s4x s4y s4z s5x s5y s5z s6x s6y s6z s7x s7y s7z s8x s8y s8z s9x s9y s9z s10x s10y s10z s11x s11y s11z s12x s12y s12z s13x s13y s13z s14x s14y s14z s15x s15y s15z s16x s16y s16z s17x s17y s17z s18x s18y s18z s19x s19y s19z s20x s20y s20z s21x s21y s21z s22x s22y s22z s23x s23y s23z s24x s24y s24z
    have e0a00 : P.c0.a00 = 0 := by linear_combination (1) * s1x
    have e0a01 : P.c0.a01 = 0 := by linear_combination (1) * s1y
    have e0a02 : P.c0.a02 = 0 := by linear_combination (1) * s1z
    have e0a11 : P.c0.a11 = 0 := by linear_combination (1) * s3y
    have e0a12 : P.c0.a12 = 0 := by linear_combination (1) * s2y
    have e0a22 : P.c0.a22 = 0 := by linear_combination (1) * s2z
    have e1a00 : P.c1.a00 = 0 := by linear_combination (1/2) * s9x + (-1/2) * s17x
    have e1a01 : P.c1.a01 = 0 := by linear_combination (1/2) * s9y + (-1/2) * s17y
    have e1a02 : P.c1.a02 = 0 := by linear_combination (1/2) * s9z + (-1/2) * s17z
    have e1a11 : P.c1.a11 = 0 := by linear_combination (-3/8) * s9y + (-1/2) * s11x + (-2/3) * s11y + (25/24) * s13y + (3/8) * s17y + (1/2) * s19x + (2/3) * s19y + (-25/24) * s21y
    have e1a12 : P.c1.a12 = 0 := by linear_combination (1/2) * s10y + (-1/2) * s18y
    have e1a22 : P.c1.a22 = 0 := by linear_combination (1/2) * s10z + (-1/2) * s18z
    have e2a00 : P.c2.a00 = 0 := by linear_combination (-3/8) * s9x + (-1/2) * s9y + (-2/3) * s11x + (25/24) * s13x + (3/8) * s17x + (1/2) * s17y + (2/3) * s19x + (-25/24) * s21x
    have e2a01 : P.c2.a01 = 0 := by linear_combination (1/2) * s11x + (-1/2) * s19x
    have e2a02 : P.c2.a02 = 0 := by linear_combination (-3) * s9z + (7/2) * s12x + (-25/2) * s14x + (25/2) * s16x + (-1/2) * s17z
    have e2a11 : P.c2.a11 = 0 := by linear_combination (1/2) * s11y + (-1/2) * s19y
    have e2a12 : P.c2.a12 = 0 := by linear_combination (-3) * s10y + (7/2) * s11z + (-125/8) * s13z + (75/8) * s14x + (125/6) * s15z + (-50/3) * s16x + (-1/2) * s18y
    have e2a22 : P.c2.a22 = 0 := by linear_combination (-3) * s10z + (7/2) * s12z + (-25/2) * s14z + (25/2) * s16z + (-1/2) * s18z
    have e3a00 : P.c3.a00 = 0 := by linear_combination (-1) * s1x + (1/2) * s9x + (1/2) * s17x
    have e3a01 : P.c3.a01 = 0 := by linear_combination (-1) * s1y + (1/2) * s9y + (1/2) * s17y
    have e3a02 : P.c3.a02 = 0 := by linear_combination (-1) * s1z + (1/2) * s9z + (1/2) * s17z
    have e3a12 : P.c3.a12 = 0 := by linear_combination (-1) * s2y + (1/2) * s10y + (1/2) * s18y
    have e3a22 : P.c3.a22 = 0 := by linear_combination (-1) * s2z + (1/2) * s10z + (1/2) * s18z
    have e4a00 : P.c4.a00 = 0 := by linear_combination (-15/8) * s9x + (-1/2) * s9y + (4/3) * s11x + (-125/24) * s13x + (125/21) * s15x + (-5/24) * s17x + (-1/2) * s17y + (-1/3) * s19x + (125/168) * s21x
    have e4a01 : P.c4.a01 = -P.c3.a11 := by linear_combination (-1) * s3y + (-15/8) * s9y + (4/3) * s11y + (-125/24) * s13y + (125/21) * s15y + (-5/24) * s17y + (-1/3) * s19y + (125/168) * s21y
    have e4a02 : P.c4.a02 = 0 := by linear_combination (-5/2) * s12x + (25/4) * s14x + (-25/6) * s16x + (5/12) * s17z
    have e4a11 : P.c4.a11 = 0 := by linear_combination (9/8) * s9y + (-1/2) * s11x + (-5/3) * s11y + (125/24) * s13y + (-125/28) * s15y + (-1/8) * s17y + (-1/2) * s19x + (-5/12) * s19y + (125/168) * s21y
    have e4a12 : P.c4.a12 = 0 := by linear_combination (-5/2) * s11z + (125/16) * s13z + (-75/16) * s14x + (-125/18) * s15z + (50/9) * s16x + (5/12) * s18y
    have e4a22 : P.c4.a22 = 0 := by linear_combination (-5/2) * s12z + (25/4) * s14z + (-25/6) * s16z + (5/12) * s18z
    have e5a00 : P.c5.a00 = P.c3.a11 := by linear_combination (-1) * s1x + (1) * s3y + (9/8) * s9x + (15/8) * s9y + (-5/3) * s11x + (-4/3) * s11y + (125/24) * s13x + (125/24) * s13y + (-125/28) * s15x + (-125/21) * s15y + (-1/8) * s17x + (5/24) * s17y + (-5/12) * s19x + (1/3) * s19y + (125/168) * s21x + (-125/168) * s21y
    have e5a01 : P.c5.a01 = 0 := by linear_combination (-1) * s1y + (1/2) * s11x + (1/2) * s19x
    have e5a02 : P.c5.a02 = 0 := by linear_combination (-1) * s1z + (3) * s9z + (-5/2) * s12x + (25/2) * s14x + (-25/2) * s16x + (1/2) * s17z
    have e5a11 : P.c5.a11 = 0 := by linear_combination (-1) * s3y + (1/2) * s11y + (1/2) * s19y
    have e5a12 : P.c5.a12 = 0 := by linear_combination (-1) * s2y + (3) * s10y + (-5/2) * s11z + (125/8) * s13z + (-75/8) * s14x + (-125/6) * s15z + (50/3) * s16x + (1/2) * s18y
    have e5a22 : P.c5.a22 = 0 := by linear_combination (-1) * s2z + (3) * s10z + (-5/2) * s12z + (25/2) * s14z + (-25/2) * s16z + (1/2) * s18z
    refine ⟨P.c3.a11, poly3_ext ?_ ?_ ?_ ?_ ?_ ?_ h6 h7 h8 h9⟩ <;> apply Sym3.ext' <;>
      simp only [kQ0, Z0, e0a00, e0a01, e0a02, e0a11, e0a12, e0a22, e1a00, e1a01, e1a02, e1a11, e1a12, e1a22, e2a00, e2a01, e2a02, e2a11, e2a12, e2a22, e3a00, e3a01, e3a02, e3a12, e3a22, e4a00, e4a01, e4a02, e4a11, e4a12, e4a22, e5a00, e5a01, e5a02, e5a11, e5a12, e5a22]
  · rintro ⟨κ, rfl⟩ t u0 u1 _ _ w
    ext <;> simp only [mv, piU, eval, ev, kQ0, Z0, Mv0, Mv1, Mv2] <;> ring

/-! ### Lemma 4.4, pointwise -/

/-- `B w = s (m·w) - m (s·w)`, the antisymmetric map of the proof of Lemma 4.4 (ii). -/
def Bop (m s w : V3) : V3 :=
  ⟨dot m w * s.x - dot s w * m.x, dot m w * s.y - dot s w * m.y, dot m w * s.z - dot s w * m.z⟩

/-- Bessel's inequality for an orthonormal pair. -/
lemma bessel (m s y : V3) (hmm : nsq m = 1) (hss : nsq s = 1) (hms : dot m s = 0) :
    dot m y ^ 2 + dot s y ^ 2 ≤ nsq y := by
  have key : nsq y - (dot m y ^ 2 + dot s y ^ 2)
      = nsq ⟨y.x - dot m y * m.x - dot s y * s.x, y.y - dot m y * m.y - dot s y * s.y,
          y.z - dot m y * m.z - dot s y * s.z⟩ := by
    simp only [nsq, dot] at hmm hss hms ⊢
    linear_combination (-(m.x * y.x + m.y * y.y + m.z * y.z) ^ 2) * hmm
      - (s.x * y.x + s.y * y.y + s.z * y.z) ^ 2 * hss
      - 2 * (m.x * y.x + m.y * y.y + m.z * y.z) * (s.x * y.x + s.y * y.y + s.z * y.z) * hms
  have := nsq_nonneg ⟨y.x - dot m y * m.x - dot s y * s.x, y.y - dot m y * m.y - dot s y * s.y,
          y.z - dot m y * m.z - dot s y * s.z⟩
  linarith

/-- **Lemma 4.4 (i) of E_proof, pointwise, abstract form.** `M` symmetric with `|M w|² ≤ N² |w|²`
for all `w` (`‖M‖ ≤ N`), `m`, `n` unit vectors, `M n = μ n`. Then `μ² ≤ N²` and
`|R(M)|² = |(I - m mᵀ) M m|² ≤ (2N)² |n - m|²`. -/
theorem lemma44_i_abs (M : Sym3) (m n : V3) (μ N : ℝ) (hmm : nsq m = 1) (hnn : nsq n = 1)
    (heig : mv M n = smul μ n) (hN : ∀ w : V3, nsq (mv M w) ≤ N ^ 2 * nsq w) :
    μ ^ 2 ≤ N ^ 2 ∧ nsq (Rv M m) ≤ (2 * N) ^ 2 * nsq (vsub n m) := by
  have e0 := congrArg V3.x heig
  have e1 := congrArg V3.y heig
  have e2 := congrArg V3.z heig
  simp only [mv, smul, Mv0, Mv1, Mv2] at e0 e1 e2
  have hμ : μ ^ 2 ≤ N ^ 2 := by
    have h := hN n
    have : nsq (mv M n) = μ ^ 2 := by
      rw [heig]
      simp only [nsq, dot, smul] at hnn ⊢
      linear_combination μ ^ 2 * hnn
    rw [this, hnn, mul_one] at h
    exact h
  refine ⟨hμ, ?_⟩
  set δ := vsub m n
  set y := vsub (mv M δ) (smul μ δ)
  have hR : Rv M m = vsub y (smul (dot m y) m) := by
    simp only [nsq, dot] at hmm
    ext <;> simp only [Rv, y, δ, vsub, smul, dot, mv, Mv0, Mv1, Mv2]
    · linear_combination e0 - m.x * (m.x * e0 + m.y * e1 + m.z * e2) - μ * m.x * hmm
    · linear_combination e1 - m.y * (m.x * e0 + m.y * e1 + m.z * e2) - μ * m.y * hmm
    · linear_combination e2 - m.z * (m.x * e0 + m.y * e1 + m.z * e2) - μ * m.z * hmm
  have hP : nsq (vsub y (smul (dot m y) m)) = nsq y - dot m y ^ 2 := by
    simp only [nsq, dot, vsub, smul] at hmm ⊢
    linear_combination (y.x * m.x + y.y * m.y + y.z * m.z) ^ 2 * hmm
  have hy : nsq y ≤ 2 * nsq (mv M δ) + 2 * nsq (smul μ δ) := nsq_sub_le _ _
  have hs : nsq (smul μ δ) = μ ^ 2 * nsq δ := by
    simp only [nsq, dot, smul]
    ring
  have hMδ := hN δ
  have hδ := nsq_nonneg δ
  have hδ' : nsq δ = nsq (vsub n m) := by
    simp only [δ, nsq, dot, vsub]
    ring
  rw [hR, hP, ← hδ']
  have : μ ^ 2 * nsq δ ≤ N ^ 2 * nsq δ := mul_le_mul_of_nonneg_right hμ hδ
  nlinarith [sq_nonneg (dot m y)]

/-- **Lemma 4.4 (ii) of E_proof, pointwise, abstract form.** `(m, s)` orthonormal, `Π` the projection
on `span(m, s)`, `M` symmetric with `|M Π w|² ≤ K² |w|²` for all `w` (`‖M Π‖ ≤ K`), `n` a unit vector
with `M n = μ n`. Then `S(M)² = (sᵀ M m)² ≤ (2K)² |n - m|²`. -/
theorem lemma44_ii_abs (M : Sym3) (m s n : V3) (μ K : ℝ) (hmm : nsq m = 1) (hss : nsq s = 1)
    (hms : dot m s = 0) (hnn : nsq n = 1) (heig : mv M n = smul μ n)
    (hK : ∀ w : V3, nsq (mv M (projMS m s w)) ≤ K ^ 2 * nsq w) :
    dot s (mv M m) ^ 2 ≤ (2 * K) ^ 2 * nsq (vsub n m) := by
  have e0 := congrArg V3.x heig
  have e1 := congrArg V3.y heig
  have e2 := congrArg V3.z heig
  simp only [mv, smul, Mv0, Mv1, Mv2] at e0 e1 e2
  set δ := vsub m n
  -- `S = (Bδ)·(Mm) + (M(Bn))·δ`
  have hS : dot s (mv M m) = dot (Bop m s δ) (mv M m) + dot (mv M (Bop m s n)) δ := by
    simp only [nsq, dot] at hmm hms
    simp only [δ, Bop, dot, vsub, mv, Mv0, Mv1, Mv2]
    linear_combination (-(s.x * (M.a00 * m.x + M.a01 * m.y + M.a02 * m.z)
        + s.y * (M.a01 * m.x + M.a11 * m.y + M.a12 * m.z)
        + s.z * (M.a02 * m.x + M.a12 * m.y + M.a22 * m.z))) * hmm
      + (m.x * (M.a00 * m.x + M.a01 * m.y + M.a02 * m.z)
        + m.y * (M.a01 * m.x + M.a11 * m.y + M.a12 * m.z)
        + m.z * (M.a02 * m.x + M.a12 * m.y + M.a22 * m.z)) * hms
      + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.x - (s.x * n.x + s.y * n.y + s.z * n.z) * m.x) * e0
      + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.y - (s.x * n.x + s.y * n.y + s.z * n.z) * m.y) * e1
      + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.z - (s.x * n.x + s.y * n.y + s.z * n.z) * m.z) * e2
  -- `m = Π m` and `B n = Π (B n)`
  have hPm : projMS m s m = m := by
    simp only [nsq, dot] at hmm hms
    ext <;> simp only [projMS, dot]
    · linear_combination m.x * hmm + s.x * hms
    · linear_combination m.y * hmm + s.y * hms
    · linear_combination m.z * hmm + s.z * hms
  have hPB : projMS m s (Bop m s n) = Bop m s n := by
    simp only [nsq, dot] at hmm hss hms
    ext <;> simp only [projMS, Bop, dot]
    · linear_combination (-(s.x * n.x + s.y * n.y + s.z * n.z) * m.x) * hmm
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.x) * hss
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * m.x
          - (s.x * n.x + s.y * n.y + s.z * n.z) * s.x) * hms
    · linear_combination (-(s.x * n.x + s.y * n.y + s.z * n.z) * m.y) * hmm
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.y) * hss
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * m.y
          - (s.x * n.x + s.y * n.y + s.z * n.z) * s.y) * hms
    · linear_combination (-(s.x * n.x + s.y * n.y + s.z * n.z) * m.z) * hmm
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * s.z) * hss
        + ((m.x * n.x + m.y * n.y + m.z * n.z) * m.z
          - (s.x * n.x + s.y * n.y + s.z * n.z) * s.z) * hms
  -- `|B y|² = (m·y)² + (s·y)² ≤ |y|²`
  have hB : ∀ y : V3, nsq (Bop m s y) ≤ nsq y := by
    intro y
    have h := bessel m s y hmm hss hms
    have : nsq (Bop m s y) = dot m y ^ 2 + dot s y ^ 2 := by
      simp only [nsq, dot] at hmm hss hms
      simp only [Bop, nsq, dot]
      linear_combination (s.x * y.x + s.y * y.y + s.z * y.z) ^ 2 * hmm
        + (m.x * y.x + m.y * y.y + m.z * y.z) ^ 2 * hss
        - 2 * (m.x * y.x + m.y * y.y + m.z * y.z) * (s.x * y.x + s.y * y.y + s.z * y.z) * hms
    linarith
  have hMm : nsq (mv M m) ≤ K ^ 2 := by
    have h := hK m
    rw [hPm, hmm, mul_one] at h
    exact h
  have hMB : nsq (mv M (Bop m s n)) ≤ K ^ 2 := by
    have h := hK (Bop m s n)
    rw [hPB] at h
    have h2 := hB n
    rw [hnn] at h2
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    calc nsq (mv M (Bop m s n)) ≤ K ^ 2 * nsq (Bop m s n) := h
      _ ≤ K ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 hK2
      _ = K ^ 2 := mul_one _
  have T1 := cs (Bop m s δ) (mv M m)
  have T2 := cs (mv M (Bop m s n)) δ
  have hBδ := hB δ
  have hδ := nsq_nonneg δ
  have hδ' : nsq δ = nsq (vsub n m) := by
    simp only [δ, nsq, dot, vsub]
    ring
  have hMm0 := nsq_nonneg (mv M m)
  have hBδ0 := nsq_nonneg (Bop m s δ)
  have t1 : dot (Bop m s δ) (mv M m) ^ 2 ≤ nsq δ * K ^ 2 :=
    le_trans T1 (mul_le_mul hBδ hMm hMm0 hδ)
  have t2 : dot (mv M (Bop m s n)) δ ^ 2 ≤ K ^ 2 * nsq δ :=
    le_trans T2 (mul_le_mul_of_nonneg_right hMB hδ)
  rw [hS, ← hδ']
  nlinarith [sq_add_le (dot (Bop m s δ) (mv M m)) (dot (mv M (Bop m s n)) δ)]

/-- **Lemma 4.4 (i), pointwise, at `z = tu`**: with `m = m(tu)`, `M` symmetric with `‖M‖ ≤ N`, `n` a
unit eigenvector, `|R(M)(z)|² ≤ (2N)² |n(z) - m(z)|²`. -/
theorem lemma44_i (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (n : V3) (μ N : ℝ)
    (hnn : nsq n = 1) (heig : mv M n = smul μ n) (hN : ∀ w : V3, nsq (mv M w) ≤ N ^ 2 * nsq w) :
    nsq (Rv M (mF u0 u1 t)) ≤ (2 * N) ^ 2 * nsq (vsub n (mF u0 u1 t)) :=
  (lemma44_i_abs M (mF u0 u1 t) n μ N (frame u0 u1 t hu).1 hnn heig hN).2

/-- **Lemma 4.4 (ii), pointwise, at `z = tu`**: with `m = m(tu)`, `s = s(t, u)`, `M` symmetric with
`‖M Π_u‖ ≤ K`, `n` a unit eigenvector, `S(M)(z)² ≤ (2K)² |n(z) - m(z)|²`. -/
theorem lemma44_ii (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (n : V3) (μ K : ℝ)
    (hnn : nsq n = 1) (heig : mv M n = smul μ n)
    (hK : ∀ w : V3, nsq (mv M (piU u0 u1 w)) ≤ K ^ 2 * nsq w) :
    dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2 ≤ (2 * K) ^ 2 * nsq (vsub n (mF u0 u1 t)) := by
  obtain ⟨hmm, hss, -, hms, -, -⟩ := frame u0 u1 t hu
  refine lemma44_ii_abs M (mF u0 u1 t) (sF u0 u1 t) n μ K hmm hss hms hnn heig (fun w => ?_)
  rw [projMS_eq_piU u0 u1 t hu]
  exact hK w

end EulerRouteA

#print axioms EulerRouteA.frame
#print axioms EulerRouteA.bub_line
#print axioms EulerRouteA.projMS_eq_piU
#print axioms EulerRouteA.identity40
#print axioms EulerRouteA.R_decomp
#print axioms EulerRouteA.Gc_spec
#print axioms EulerRouteA.Kc_spec
#print axioms EulerRouteA.piU_norm
#print axioms EulerRouteA.opnorm_of_qf
#print axioms EulerRouteA.lemma41
#print axioms EulerRouteA.lemma41_C14
#print axioms EulerRouteA.lemma42
#print axioms EulerRouteA.lemma43_kernel
#print axioms EulerRouteA.lemma44_i
#print axioms EulerRouteA.lemma44_ii
