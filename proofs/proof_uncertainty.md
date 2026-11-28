# Trace condition against uniform Berry curvature: T·(1 + σ_F²) ≥ 2/3 asymptotically

Date: 2026-11-28. Companion to [proof_rigidity.md](proof_rigidity.md) (Lemma 0, Proposition 5, Theorems R and S). Written by the session lead (Fable). Review record: none yet.

Labels: [PROVEN], [INHERITED], [NUMERICAL], [OPEN].

## 0. Result in short

The two geometric indicators used for fractional Chern insulators are the trace condition violation T = (1/2π)∫tr g − |C| and the fluctuation of the Berry curvature. For a band with |C| = 1 on the Brillouin zone [0, 2π)², with F the Berry curvature (∫F = 2πC), the relative variance is

σ_F² = ⟨F²⟩/⟨F⟩² − 1 = ∫_{T²}F² d²k − 1.

**Theorem V.** For smooth P: T² → CP^{N−1} with |C| = 1 (that is, any isolated band of an N orbital model whose Bloch projector is periodic in k; no condition on the hopping range):

(a) [PROVEN] T·(1 + σ_F²) ≥ c′_N := min(1/4, πc_N/4) > 0, c_N the constant of Theorem R.

(b) [PROVEN] Along every sequence with T_j → 0: liminf T_j·(1 + σ_{F,j}²) ≥ 2/3. Equivalently, for fixed N and every ε > 0 there is T_ε(N) > 0 such that T ≤ T_ε implies σ_F² ≥ (2/3 − ε)/T − 1.

(c) [NUMERICAL] 2/3 is the value of the free bubble (T = s²/(2π), ∫F² = 4π/(3s²)). The explicit two orbital range one family of proof.md Theorem 1 has T·(1 + σ_F²) → 0.676 = (2/3)(31π/96) as T → 0. Along that family the product is not monotone: its minimum is 0.6655 near r = 0.04, below 2/3, so 2/3 is an asymptotic constant and not a bound for all T.

Reading: at a fixed number of orbitals a band cannot be both nearly ideal and nearly uniform. Making T small forces the curvature to concentrate, at the rate σ_F² ≳ 2/(3T). Both indicators are zero for a Landau level, so c′_N must tend to 0 as N → ∞; the rate is [OPEN].

## 1. Proof of (a)

Assume C = 1 by the reflection (N3), which changes neither T nor ∫F². Notation (R0), (R1) of proof_rigidity.md: tr g = 2(e_z + e_z̄), F = 2(e_z̄ − e_z) = tr g − 4e_z, T = (2/π)∫e_z.

If T ≥ 1/4: by Cauchy Schwarz ∫F² ≥ (∫F)²/(4π²) = 1, so T∫F² ≥ 1/4.

If T < 1/4: let λ = λ_π(P) < π and D a disc of radius λ with ∫_D tr g = π (Lemma 0; the disc is embedded in T²). Then

∫_D F = ∫_D tr g − 4∫_D e_z ≥ π − 4·(πT/2) = π(1 − 2T) ≥ π/2,

and by Cauchy Schwarz ∫_{T²}F² ≥ ∫_D F² ≥ (π/2)²/(πλ²) = π/(4λ²). By Theorem R, λ² ≤ T/c_N. So T∫F² ≥ πc_N/4. ∎

## 2. Proof of (b)

Let T_j → 0, λ_j = λ_π(P_j), c_j centres with E(P_j; D_{λ_j}(c_j)) = π. It suffices to show that every subsequence has a further subsequence along which liminf T_j∫F_j² ≥ 2/3. Take the subsequence of Proposition 5: λ_j → 0 and, for P̃_j(κ) = P_j(c_j + λ_jκ),

tr g(P̃_j) d²κ → 2(1 + |κ|²)^{−2} d²κ vaguely on R² (Proposition 5 (ii)).

Put F̃_j(κ) = F(P̃_j)(κ) = λ_j²F_j(c_j + λ_jκ) (N4). Since F̃_j = tr g(P̃_j) − 4e_z(P̃_j) and ∫_{D_R}e_z(P̃_j) ≤ πT_j/2 → 0 for every R with Rλ_j < π,

F̃_j d²κ → 2(1 + |κ|²)^{−2} d²κ vaguely on R². (2.1)

Let A = liminf_j λ_j²∫_{T²}F_j². If A = ∞ there is nothing to prove for the first factor. Otherwise pass to a subsequence with λ_j²∫F_j² → A. For fixed R and large j the disc D_{Rλ_j}(c_j) is embedded and

∫_{D_R}F̃_j² d²κ = λ_j²∫_{D_{Rλ_j}(c_j)}F_j² d²k ≤ λ_j²∫_{T²}F_j².

So F̃_j is bounded in L²(D_R); a subsequence converges weakly in L²(D_R), and by (2.1), tested against continuous functions with compact support in D_R, the weak limit is 2(1 + |κ|²)^{−2}. By weak lower semicontinuity of the norm,

∫_{D_R}4(1 + |κ|²)^{−4} d²κ ≤ A.

Let R → ∞: ∫_{R²}4(1 + |κ|²)^{−4}d²κ = 8π∫₀^∞ρ(1 + ρ²)^{−4}dρ = 4π/3. So in all cases

liminf λ_j²∫F_j² ≥ 4π/3. (2.2)

By Theorem S, liminf T_j/λ_j² ≥ 1/(2π). Both sequences are nonnegative, so liminf T_j∫F_j² ≥ (1/(2π))·(4π/3) = 2/3. ∎

Remarks.

1. The same argument with the sup norm gives liminf T_j·max F_j ≥ 1/π (max F̃_j ≥ 2 − o(1) by (2.1)); this is the statement liminf TΛ² ≥ 1/π of Theorem S with F in place of tr g.
2. (b) rests on Theorem S, hence on Hélein's theorem as cited in proof_rigidity.md and, for N ≥ 3, on its Step 3. (a) rests on Theorem R only.
3. Free bubble values, for the record: F = 2s²/(s² + |κ|²)², ∫F² = 4π/(3s²); T = s²/(2π) is the far field value of Theorem S with λ_π = s.
4. Neither statement involves the Hamiltonian, the gap or the hopping range. For a band of range d the earlier results add T ≥ 2c_N r²/d²; combined with (a) nothing new follows, but (b) says how the price of a small T is paid: in curvature concentration.

## 3. Numerical check [NUMERICAL]

`python uncertainty_check.py` (two orbital range one family, h = (ρq₁, ρq₂, p − ρ²/2), sum over a grid with spacing at most ρ/40 for ρ ≤ 0.1):

| ρ | r | T | ∫F² | T∫F² |
|---|---|---|---|---|
| 1.4 | 0.678 | 0.4662 | 2.21 | 1.032 |
| 1.0 | 0.326 | 0.1816 | 4.03 | 0.733 |
| 0.7 | 0.139 | 0.0810 | 8.37 | 0.678 |
| 0.5 | 0.067 | 0.0402 | 16.57 | 0.666 |
| 0.3 | 0.023 | 0.01436 | 46.35 | 0.666 |
| 0.2 | 0.010 | 0.00640 | 104.5 | 0.669 |
| 0.1 | 0.0025 | 0.001608 | 418.7 | 0.673 |
| 0.05 | 0.0006 | 0.000403 | 1675 | 0.675 |

The limit 0.6763 = (2/3)(31π/96) is the free bubble value times the factor by which this family exceeds the far field minimum of T (proof.md Theorem 1). The three orbital middle band family of three_band.md has T∫F² between 1.56 and 1.9 for ρ between 0.1 and 1 (coarser grid, `fci_three.py geom`).

## Review record and patches (2026-11-28)

Refereed by Codex (read only, hostile brief, `out_codex_referee_new.txt`). Verdict: (a) and (b) proven given Theorems R and S; flux, variance identity, limit passages and the integral 4π/3 rechecked. The statements below replace the corresponding ones above.

1. (c) and Remark 3 of Section 2: "the free bubble has T = s²/(2π)" is wrong as written. An exact planar bubble is ideal, T = 0. What is true: ∫F² = 4π/(3s²) for the planar bubble, and Theorem S gives liminf T/λ_π² ≥ 1/(2π) on the torus. So 2/3 is the product of two asymptotic lower bounds. That it is approached needs a family; the only evidence here is numerical (the range one family tends to 0.676, and Theorem 4 of proof.md suggests families of large range with T/λ_π² → 1/(2π), not checked for ∫F²). Sharpness of 2/3 is [OPEN, numerically within 1.5 percent].
2. The sentence "c′_N must tend to 0 as N → ∞ because both indicators vanish for a Landau level" is not a proof: a Landau level is not in the class of periodic projectors of finite rank N. Whether the best constant tends to 0 is [OPEN]; see the numerical values of the infimum for N = 2, 3, 4 in README when available.
3. Section 3: the grid spacing is 2π/L with L = max(600, 40/ρ) capped at 4000, that is ρ·2π/40 for small ρ, not ρ/40. The table gives sampled values; it does not establish a minimum. `uncertainty_opt.py 1` (L-BFGS over all range one two orbital models, converged, same value on grids 384 and 768) finds a local minimum T∫F² = 0.605939 at T = 0.0932, r = 0.135. So the infimum over two orbital models is at most 0.606 [NUMERICAL].

Second referee, Gemini 4 Neon through agy, reading only (`out_agy_referee_new.txt`). Verdict: no fatal finding; (a) proven; (b) proven after a one line addition; identity, limit passages and constants rechecked. Further patches:

4. Proof of (b), first line: apply the reflection (N3) to every P_j with C_j = −1 (it leaves T_j, λ_j and ∫F_j² unchanged), so that C_j = +1 for all j.
5. Remark 1 of Section 2: read max|F_j| (or max C_jF_j) in place of max F_j.
6. Notation: ⟨f⟩ = (4π²)^{−1}∫_{T²}f d²k. In Theorem V the Bloch projector is smooth and periodic in k.
7. The header line "Review record: none yet", the free bubble sentence in (c) and in Remark 3, the Landau level sentence after (c), the grid spacing in Section 3 and item 1 of Section 4 ("below 0.6655") are superseded by patches 1 to 3 above; the current numerical upper bound for the two orbital infimum is 0.606.

## 3b. The frontier T_min(σ_F) for two orbitals, range one [NUMERICAL]

`python uncertainty_frontier.py 1 128`: minimise T at fixed ∫F² over all two orbital models of box range one (L-BFGS, penalty for the constraint, continuation in the target from the minimiser of the product; values remeasured on a grid of 256; local optimiser, so every T is an upper bound for the true frontier).

| ∫F² | σ_F | T_min | T·∫F² | r |
|---|---|---|---|---|
| 6.5 | 2.35 | 0.0932 | 0.606 | 0.135 |
| 5.0 | 2.00 | 0.1216 | 0.608 | 0.184 |
| 4.0 | 1.73 | 0.1537 | 0.615 | 0.245 |
| 3.2 | 1.48 | 0.1966 | 0.629 | 0.335 |
| 2.6 | 1.26 | 0.2516 | 0.654 | 0.471 |
| 2.2 | 1.10 | 0.3132 | 0.689 | 0.657 |
| 1.9 | 0.95 | 0.3885 | 0.738 | 0.918 |
| 1.7 | 0.84 | 0.4671 | 0.794 | 0.746 |
| 1.5 | 0.71 | 0.5924 | 0.889 | 0.453 |
| 1.35 | 0.59 | 0.7521 | 1.016 | 0.257 |
| 1.2 | 0.45 | 1.0769 | 1.293 | 0.102 |

Reading: the product stays between 0.61 and 0.65 over the whole range σ_F from 2.3 down to 1.3, so T_min ≈ 0.6/(1 + σ_F²) there is not only an asymptotic statement; towards uniform curvature the price in T rises faster (T above 1 at σ_F = 0.45). Coefficient files `out_frontier_d1_F*.npy`.

## 3c. The two orbital infimum hardly depends on the range [NUMERICAL, CONJECTURE]

`python uncertainty_opt.py d` (L-BFGS over all two orbital models of box range d, converged, same value on two finer grids):

| d | min T·∫F² | at T | ∫F² | r |
|---|---|---|---|---|
| 1 | 0.605939 | 0.09319 | 6.5025 | 0.135 |
| 2 | 0.605043 | 0.09287 | 6.5148 | 0.064 |

The range two optimum is the continuation of the range one optimum and lowers the product by 1.5·10⁻³ relative. Models of range d are dense among smooth maps T² → S², so this suggests that J* := inf over all smooth degree one maps T² → S² of T·∫F² is a number close to 0.605, attained or approached at T ≈ 0.093, far from the bubble limit. [CONJECTURE] Every two orbital band with |C| = 1 on the square lattice, of any range, satisfies T·(1 + σ_F²) ≥ J* ≈ 0.605, with no smallness condition. Evidence: two ranges, one starting point each, local optimiser. Not proven; the proven statements are (a) with the non explicit constant and (b) asymptotically.

## 4. Open

1. The infimum of T∫F² over all smooth degree one maps T² → CP¹ (a number below 0.6655, by the table), and whether it is attained.
2. The decay of the best constant in (a) as N → ∞.
3. Whether 2/3 is approached from below or above along optimal families of large range (Theorem 4 of proof.md suggests the limit 2/3 exactly; not checked).
4. Prior work: not searched yet for this inequality.
