# Three bands: the middle band breaks the linear law

Date: 2026-11-27. No independent expert has read it. Update: the claims in Sections 2, 3 and 3b are now proven, [proof_three_band.md](proof_three_band.md) (written by a Fable agent; I read Theorem 1 line by line, the referee reading of the rest is ongoing). The [NUMERICAL] and [DRAFT] labels below changed with the theorems in that file: the gap is exactly ρ for every 0 < ρ ≤ ρ₁ = 2μ/((κ+3)μ² + c_κ) and only at k = 0; |C| = 1; T/ρ² → c(μ, κ) exact limit; in H + m·1 the band width is ≤ C ρ², the indirect gap of the lower band exactly ρ. The convergence rate is of order ρ² log(1/ρ) (numerical). Labels: [PROVEN], [NUMERICAL], [DRAFT] (written, no referee has read it), [CONJECTURE].

## 1. Result

With two bands (orbitals at the same position) T ≥ (2/(π d²))·Δ/W_tot is proven (proof_unconditional.md). With three orbitals, with nearest-neighbour hopping only, for the Chern band in the middle of the spectrum there is an explicit family giving

T ≈ 16.3 · (Δ/W)²

[NUMERICAL, formula verified to three digits]. So the exponent goes from 1 to 2. At r = Δ/W = 0.0058, T/r = 0.095; with two bands at the same range the lower bound is 4/π = 1.27 (nearest neighbour only) and 2/π = 0.64 (diagonal included). The crossing is at r ≈ 0.04: at larger r this family is worse than two bands (at r = 0.1, T ≈ 0.16).

The difference comes not from the number of bands but from the position of the band in the spectrum: in both cases T scales with the square of the bubble size λ. With two bands the gap closes with λ², in the middle band with λ.

## 2. Model

H(k) = [[m, 0, −q̄], [0, −m, ρ], [−q, ρ, −κm]], q = sin kx + i sin ky, m = μ(2 − cos kx − cos ky).

1. Near k = 0, m = O(|k|²) is neglected and the eigenvector of the middle band is exactly (ρ, q, 0): a bubble of size ρ, holomorphic in z = kx + i ky. The eigenvalues are −√(ρ²+|q|²), 0, +√(ρ²+|q|²). The gap is exactly ρ [PROVEN: 3×3 directly].
2. Far away the m term separates the three levels (for κ > 1 the order is −κm, −m, +m) and the middle band goes to e₂. The Chern number is +1 [NUMERICAL, in every row].
3. An exactly flat band with a polynomial spinor (H = [[0, w†],[w, c]]) always gives C = 0. The m term is needed to break this.

## 3. Coefficient

T/ρ² → c(μ, κ) = (2/π) ∫_{T²} (|∂_z̄ a|² + |∂_z̄ b|²) d²k + μ²/6,

a = q̄/D, b = 2m/D, D = |q|² + 2(κ−1)m².

Conditions: μ > 0, κ > 1 (at κ = 1, D vanishes at three points), W the total spectral width, T = (2/π)∫‖(1−P)∂_z̄u‖² d²k (the same as (1/2π)∫tr g − 1 with the orientation C = +1).

Derivation [DRAFT]: in the far field the middle band is e₂ + ρ(a e₁ + b e₃) + O(ρ²) (first-order perturbation theory), the excess is (2/π)∫|∂_z̄ w|², w = ρ(a, b). In the core (x = z/ρ) the unnormalized eigenvector is (1, x, ρμ x|x|²/(1+|x|²)) + O(ρ²); its contribution is (2/π)ρ²μ² ∫|x|⁴/(1+|x|²)⁵ d²x = ρ²μ²/6 (one power in the denominator comes from the norm).

Missing for a proof (agy referee reading, 2026-11-27): (i) a uniform estimate in the neck region Rρ ≤ |k| ≤ δ, (ii) a proof that C = +1 and the gap being globally ρ(1 + O(ρ²)) (currently numerical), (iii) a proof that H at ρ = 0 is gapped at k ≠ 0.

Test [NUMERICAL] (`three_band.py`, grids 2048 and 4096, Richardson; the error is pure dk²):

| μ, κ | ρ | r = Δ/W | T/ρ² | formula | T/r | T/r² |
|---|---|---|---|---|---|---|
| 0.3, 4 | 0.10 | 0.01662 | 0.4470 | 0.4512 | 0.269 | 16.18 |
| 0.3, 4 | 0.07 | 0.01164 | 0.4490 | | 0.189 | 16.24 |
| 0.3, 4 | 0.05 | 0.00831 | 0.4499 | | 0.135 | 16.27 |
| 0.3, 4 | 0.035 | 0.00582 | 0.4501 | | 0.095 | 16.28 |
| 1, 2 | 0.035 | 0.00292 | 0.714 | 0.7267 | | |

In the c·W² scan (`three_band_coeff.py`) the smallest value is 16.3 at μ = 0.3, κ = 4. Only two parameters were scanned; the forms of q and m were not left free, the constant may shrink.

Free optimization [NUMERICAL] (`nband_mid.py`, three bands, box hopping range 1, 81 parameters, starting from the family above, Adam 3000 steps, did not converge): at r = 0.0220, T = 3.34e-3, T/r = 0.151, T/r² = 6.87, C = +1 (grids 1024 and 2048, Richardson). 5000 more steps (second stage, again not converged): at r = 0.0220, T = 2.23e-3, T/r = 0.101, T/r² = 4.59. Third stage (8000 steps, still slowly decreasing): at r = 0.02205, T = 1.98e-3, T/r = 0.090, T/r² = 4.07 (`out_nband_mid_stage3.txt`). So the constant goes down from 16.3 to at least 4.1; at the same r this is seven times below the two-band lower bound (0.64). The proven floor is 2/π = 0.64 (proof_rigidity.md, for the r → 0 limit). This is a value at a single r, not the r → 0 limit. Records: `out_nband_mid_stage1.npy`, `out_nband_mid_stage2.npy`, `out_nband_mid_r0.022.npy`.

## 3b. Flat band in the same model [NUMERICAL]

The eigenvectors of H′ = H + m(k)·1 do not change T, C or the direct gap, and the range does not increase. The energy of the middle band goes from −m + O(ρ²) to O(ρ²). μ = 0.3, κ = 4, grid 600:

| ρ | band width | indirect gap | gap / width | T (Section 3) |
|---|---|---|---|---|
| 0.20 | 0.0220 | 0.178 | 8.1 | 0.018 |
| 0.10 | 0.0055 | 0.0945 | 17.1 | 0.0045 |
| 0.05 | 0.0014 | 0.0486 | 35.0 | 0.0011 |

Width ≈ 0.555ρ², gap ≈ ρ, T ≈ 0.45ρ². So as ρ → 0 the band both flattens and becomes ideal; the price is that the ratio of the gap to the hopping scale (ρ/6) shrinks. Three orbitals, nearest neighbour only, same position.

## 4. Why extremal bands cannot do it [DRAFT]

Claim: N orbitals at the same position, hopping range fixed at d, |C| = 1, W the total spectral width. For the lowest (or highest) band, along a sequence with T → 0, if λ = 1/max|∇P| then Δ/(Wλ) → 0. The fixed range condition is necessary: if the range is free, H = −P is a counterexample (Δ = W = 1, λ → 0).

Draft. If Δ ≥ cWλ held, the blow-up limit at scale λ would be the lowest eigenline of a linear Hermitian pencil A + xB₁ + yB₂, gapped and (because T → 0) holomorphic in z, not constant. Apply ∂_z̄ to Mv = Ev for a holomorphic lift v(z): (B₁ + iB₂)v/2 = (∂_z̄E)v. A constant matrix has finitely many eigenvalues, v is continuous, so ∂_z̄E is constant and E is linear. M − E is a linear pencil that is positive semidefinite at every x, hence constant, and its kernel is constant too. Contradiction.

For the middle band the last step does not work (M − E is indefinite) and Section 2 shows that this really happens.

What is needed to turn the draft into a proof (agy referee reading; it found the pencil step itself correct): (i) a proof that λ → 0: if λ stayed bounded, finite-dimensional compactness would give a limit that is gapped with T = 0, and for |C| = 1 this is impossible because there is no degree 1 holomorphic map from the torus to CP^{N−1}; (ii) for N ≥ 3 the far levels go to infinity at scale λ, the pencil converges only after reducing to the low-energy subspace by a Schur complement, and this subspace has dimension at least 2; (iii) C¹ convergence of the projectors (Riesz projector) and the existence of a local holomorphic lift; (iv) conjugate orientation for C = −1.

One numerical point [NUMERICAL, weak]: a three-band, box hopping range 1, 81-parameter free optimization (`nband_opt.py 0 0.03`, starting from the two-band optimum, Adam 4000 steps, did not fully converge) gave T/r = 0.61 for the lowest band at r = 0.0299 (grids 256 and 512, Richardson). The two-band curve is about 0.615 at the same r. So for the lowest band the third orbital gave no clear gain. One start, one r; it does not show that nothing better exists. Second test (2026-11-28, `nband_low.py`, fourth-order metric estimate, Adam 6000 steps, remeasured on grids 512 and 1024): T/r = 0.609 at r = 0.0301, T/r = 0.641 at r = 0.0126 (the second is noisy, did not converge). The two-band curve is about 0.615 and 0.63 at the same places. So for the lowest band T/r does not decrease as r shrinks and cannot be distinguished from the two-band value: consistent with the linear law and the same constant for an extremal band. The local optimization starts from the two-band optimum; it does not show that this is the global minimum.

## 5. Lower bounds and open items

[proof_nband.md](proof_nband.md) (2026-11-27, a Fable agent wrote it, I read it once, Gemini 4 Neon read it as referee via agy: no fatal finding, two repairable gaps and five small points were patched). r = Δ/W, Λ² = max tr g, |C| = 1, hopping range d, every N:

1. For every band T ≥ 2c₀ r²/(d² log(πe d²/r²)), c₀ an absolute constant, not computed (Corollary A1). So one can go below r² by at most a logarithm. The full inequality behind it: T ≥ λ₀/Λ², λ₀ the ground state energy of the magnetic Schrödinger operator of the Berry connection (with the Berry curvature as potential) (Theorem A0).
2. If the bubble is at the gap scale (a disc of radius K·r carries energy π), T ≥ c(N, d, K) r², without the logarithm (Theorem C). The family of Section 2 is in this class, so for the middle band exponent 2 is the best.
3. Extremal bands: as T → 0, r·Λ → 0 (Theorem D, the full proof of the draft in Section 4). Consequence: for an extremal band T·log(1/r)/r² → ∞ and a bubble at the gap scale cannot exist. At N = 3 the holomorphic bubble band of an affine pencil is always the middle band.

Open:

1. The bound without the logarithm is now written: [proof_rigidity.md](proof_rigidity.md), T ≥ c_N λ_π², hence T ≥ 2c_N r²/d² and liminf T/r² ≥ 2/(πd²); for extremal bands T/r² → ∞. One referee (Neon, highest effort) read it, no fatal finding, six patches. It relies on a citation of Hélein's theorem. The second referee Codex also found no fatal finding (2026-11-28). 2/(πd²) is an asymptotic lower bound, it is not proven that it is attainable.
2. The linear law for extremal bands, T ≥ c·Δ/W (N ≥ 3). Partial result ([proof_extremal.md](proof_extremal.md), 2026-11-28, Opus wrote it; Neon read it as referee: Lemma G and Theorem E accepted, two repairable gaps and four small points were patched): the bands from 2 to m stay within Δ/8 of each other and if the (m+1)-th band is at least ηW above, then T ≥ c(N, d, η)·r (Theorem E; at m = 2 the r → 0 constant is 1/(2πd²(1 + η⁻²))). If a counterexample exists, the third band must approach the second to within o(W) near 3λ_π of the bubble (Corollary E2). The general case was reduced to a single estimate, that estimate was not proven (Theorem F). It was shown with an explicit pencil example that it cannot be proven by a local argument; a global reason is at the level of a conjecture.
3. Constants: c₀, c(N, d, K) were not computed. Conjecture: liminf T/r² ≥ 2/(πd²). The family gives 16.3, far above this.
4. Closed: the proof of Section 3 is proof_three_band.md Theorem 3. Corollary 5 there: for three orbitals, same position, nearest neighbour, the smallest T is between c′ r²/log(1/r) and C₁ r²; for bands with a bubble at the gap scale it is two-sided without the logarithm.

## 6. Prior work

Abstract-level scan (14 searches): the scaling of the trace condition violation with the gap for the middle band and the extremal/middle distinction were not found. The closest: 2107.09039 (Kähler band flatness improves with the number of bands, no quantitative gap law), 2607.20624 (no ideal band at finite range), 2107.06902 (constant curvature is impossible with two bands, possible with three and more), 2004.03609 (metric at a threefold node). A chiral structure with a threefold node is a known structure; what is new is the scaling and the distinction.

Full text scan (2026-11-27, one Sonnet, nine papers and ten extra searches; reading through a summarizing model, not verbatim, the ends of long pages may be missing): the (Δ/W)² scaling and the middle/extremal band distinction were found in none; also no lower bound on T proportional to Δ/W was found for two bands. The closest: 2607.08702 (middle band in an N = 3 sublattice model is a generalized first Landau level; no trace violation scaling), 2004.03609 and 2102.04470 (metric of the middle band at multifold nodes, continuum model), 2610.36738 (trace excess of the central band in a seven-orbital model is numerical, no scaling), 1703.08006 and 2107.06902 (a constant lower bound on the Berry curvature fluctuation with two bands, not dependent on the gap).
