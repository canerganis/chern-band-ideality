import Qgeo.EulerRouteA

/-!
Wrong-statement controls for `EulerRouteA.lean`. Every theorem below is a copy of a main statement
with one change (named in its comment) and the same proof. Each must fail to compile.
-/

namespace EulerRouteA

open EulerLocal

/-- CONTROL: the hypothesis `M₃₃ = 0` dropped (and removed from the `simp` set). The statement is then false. -/
theorem identity40_no_h33 (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) ^ 2 * dot (sF u0 u1 t) (mv M (mF u0 u1 t))
      = 2 * t * (t ^ 2 - 1) * aF M u0 u1 + (t ^ 4 - 6 * t ^ 2 + 1) * bF M u0 u1 ∧
    (1 + t ^ 2) * dot (vF u0 u1) (mv M (mF u0 u1 t))
      = 2 * t * cF M u0 u1 + (t ^ 2 - 1) * eF M u0 u1 := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + t ^ 2) * w = 1 ∧ (1 + t ^ 2)⁻¹ = w :=
    ⟨(1 + t ^ 2)⁻¹, mul_inv_cancel₀ (by positivity), rfl⟩
  simp only [dot, mv, mF, sF, vF, aF, bF, cF, eF, qf, bil, Mv0, Mv1, Mv2, div_eq_mul_inv, hwd]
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

/-- CONTROL: `7510` replaced by `7509` (`5750² + 2000² + 2·2750² + 2050² = 56 390 000 > 7509²`). -/
theorem lemma41_7509 (P : Poly3) (hP : InP2 P) (ϱ : ℝ) (hϱ : 0 ≤ ϱ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 9 * 6480 * (4 * ϱ) ^ 2)
    (hK : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 4, Kc P u0 u1 i ^ 2 ≤ 9 * 192 * (2 * ϱ) ^ 2)
    (t u0 u1 : ℝ) (ht : |t| ≤ 1) (hu : u0 ^ 2 + u1 ^ 2 = 1) (w : V3) :
    nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w)) ≤ (7509 * ϱ) ^ 2 * nsq w := by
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
      ≤ (7509 * ϱ) ^ 2 := by nlinarith
  calc nsq (mv (eval P (t * u0) (t * u1)) (piU u0 u1 w))
      ≤ (aF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + cF (eval P (t * u0) (t * u1)) u0 u1 ^ 2
        + 2 * bF (eval P (t * u0) (t * u1)) u0 u1 ^ 2 + eF (eval P (t * u0) (t * u1)) u0 u1 ^ 2)
          * nsq w := hn
    _ ≤ (7509 * ϱ) ^ 2 * nsq w := mul_le_mul_of_nonneg_right hsum hw

/-- CONTROL: `C₁₅ = 6000` replaced by `5999`. -/
theorem lemma42_5999 (P : Poly3) (hP : InP3 P) (σ : ℝ) (hσ : 0 ≤ σ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 7, Gc P u0 u1 i ^ 2 ≤ 11 * 29400 * (4 * σ) ^ 2) :
    (∀ w : V3, |qf (eval P 0 0) w.x w.y w.z| ≤ 5999 * σ * nsq w) ∧
    (∀ w : V3, nsq (mv (eval P 0 0) w) ≤ (5999 * σ) ^ 2 * nsq w) := by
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
  have hq : ∀ w : V3, |qf P.c0 w.x w.y w.z| ≤ 5999 * σ * nsq w := by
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
  exact opnorm_of_qf P.c0 (5999 * σ) (by linarith) hq w

/-- CONTROL: the constant `2N` replaced by `N`. -/
theorem lemma44_i_abs_N (M : Sym3) (m n : V3) (μ N : ℝ) (hmm : nsq m = 1) (hnn : nsq n = 1)
    (heig : mv M n = smul μ n) (hN : ∀ w : V3, nsq (mv M w) ≤ N ^ 2 * nsq w) :
    μ ^ 2 ≤ N ^ 2 ∧ nsq (Rv M m) ≤ N ^ 2 * nsq (vsub n m) := by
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

/-- CONTROL: the constant `2K` replaced by `K`. -/
theorem lemma44_ii_abs_K (M : Sym3) (m s n : V3) (μ K : ℝ) (hmm : nsq m = 1) (hss : nsq s = 1)
    (hms : dot m s = 0) (hnn : nsq n = 1) (heig : mv M n = smul μ n)
    (hK : ∀ w : V3, nsq (mv M (projMS m s w)) ≤ K ^ 2 * nsq w) :
    dot s (mv M m) ^ 2 ≤ K ^ 2 * nsq (vsub n m) := by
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

/-- CONTROL: the coefficient bound for `G₇` dropped (`i ≤ 6` instead of `i ≤ 7`). The statement is then false: `P(0) = diag(1,1,0)`, `P₁ = 2(e₁e₃ᵀ+e₃e₁ᵀ)x + 2(e₂e₃ᵀ+e₃e₂ᵀ)y`, `P₂ = -5.8(x²+y²)(e₁e₁ᵀ+e₂e₂ᵀ)`, `P₃ = -1.6(x³+2xy²)(e₁e₃ᵀ+e₃e₁ᵀ) - 1.6y³(e₂e₃ᵀ+e₃e₂ᵀ)` has `G₀ = ... = G₆ = 0` on the unit circle and `P(0) ≠ 0` (hand computation, not in Lean). -/
theorem lemma42_no7 (P : Poly3) (hP : InP3 P) (σ : ℝ) (hσ : 0 ≤ σ)
    (hG : ∀ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 → ∀ i ≤ 6, Gc P u0 u1 i ^ 2 ≤ 11 * 29400 * (4 * σ) ^ 2) :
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

/-- CONTROL: `|v|² = 2` in place of `|v|² = 1`. The statement is then false. -/
theorem frame_wrong (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    nsq (mF u0 u1 t) = 1 ∧ nsq (sF u0 u1 t) = 1 ∧ nsq (vF u0 u1) = 2 ∧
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

/-- CONTROL: the term `(vᵀMm)²` dropped. The statement is then false. -/
theorem R_decomp_wrong (M : Sym3) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    nsq (Rv M (mF u0 u1 t)) = dot (sF u0 u1 t) (mv M (mF u0 u1 t)) ^ 2
 := by
  obtain ⟨hmm, -, -, hms, hmv, -⟩ := frame u0 u1 t hu
  rw [frame_complete u0 u1 t hu (Rv M (mF u0 u1 t)), dot_Rv_self M _ hmm, dot_Rv_perp M _ _ hms,
    dot_Rv_perp M _ _ hmv]
  ring

/-- CONTROL: the factor `(1+t²)²` replaced by `1+t²`. The statement is then false. -/
theorem Gc_spec_wrong (P : Poly3) (hP : InP3 P) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) * dot (sF u0 u1 t) (mv (eval P (t * u0) (t * u1)) (mF u0 u1 t))
      = Gc P u0 u1 0 + Gc P u0 u1 1 * t + Gc P u0 u1 2 * t ^ 2 + Gc P u0 u1 3 * t ^ 3
        + Gc P u0 u1 4 * t ^ 4 + Gc P u0 u1 5 * t ^ 5 + Gc P u0 u1 6 * t ^ 6
        + Gc P u0 u1 7 * t ^ 7 := by
  rw [(identity40 _ (eval_a22 P hP _ _) u0 u1 t hu).1, eval_ray]
  simp only [Gc, ak, bk, aF, bF, qf, cub]
  ring

/-- CONTROL: the factor `1+t²` replaced by `(1+t²)²`. The statement is then false. -/
theorem Kc_spec_wrong (P : Poly3) (hP : InP3 P) (u0 u1 t : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (1 + t ^ 2) ^ 2 * dot (vF u0 u1) (mv (eval P (t * u0) (t * u1)) (mF u0 u1 t))
      = Kc P u0 u1 0 + Kc P u0 u1 1 * t + Kc P u0 u1 2 * t ^ 2 + Kc P u0 u1 3 * t ^ 3
        + Kc P u0 u1 4 * t ^ 4 + Kc P u0 u1 5 * t ^ 5 := by
  rw [(identity40 _ (eval_a22 P hP _ _) u0 u1 t hu).2, eval_ray]
  simp only [Kc, ck, ek, cF, eF, bil, Mv0, Mv1, Mv2, cub]
  ring

end EulerRouteA
