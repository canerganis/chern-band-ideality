# Proof attempt: bounds on the limit of T*(r)/r

Status (2026-11-27): Theorem 1 is unconditional. Theorem 2 holds under an explicitly stated nondegeneracy assumption. The weak conclusion of Theorem 2, liminf T/r ≥ 2/(πd²), is now proved without assumptions: [proof_unconditional.md](proof_unconditional.md) (Theorem U). The sentences below that say "the lower bound is not proved for sequences outside (H)" were written before this result; they still hold only for the sharp reduced bound (a/(πℓ²)) J(q, f). Neither result was read by an independent expert. Unproved items are in Section 5.

## 0. Setup and two identities

h: T² → R³ \ {0} is a real trigonometric polynomial of degree at most d (harmonics |rx|, |ry| ≤ d). n = h/|h|, |deg n| = 1. T = (1/8π) ∫ |∇n|² − 1, r = min|h| / max|h|. T*(r) is the infimum of T over models whose gap ratio is exactly r.

Write h = (m, h₃), m = h₁ + i h₂. D = |h| + h₃ and w = m/D (stereographic coordinate from the north pole). z = kx + i ky. If necessary we fix the orientation by the reflection ky → −ky:

(I1) T = ∫ e d²k, e = (2/π) |∂_z w|² / (1 + |w|²)² ≥ 0.

This is the Bogomolny identity E − 4π·deg = ∫ 8|∂_z w|²/(1+|w|²)². Since 1 + |w|² = 2|h|/D, for m = ρq we get

(I2) e = (ρ²/2π) |N|² / (|h|² D²), N = D ∂_z q − q ∂_z D.

The density e is invariant under conformal transformations of the k plane (e d²k is preserved).

## 1. The exact integral

p = 3/2 − (cos kx + cos ky)/2 − (cos kx cos ky)/2, q_b = (1−b)(sin kx + i sin ky) + b(sin kx cos ky + i sin ky cos kx), J(b) = ∫_{T²} |∂_z (q_b/p)|² d²k.

**Proposition 1.** J(b)/π = 23/40 − (22/15) b + (32/15) b². The minimum is at b = 11/32, with J = 31π/96.

Proof. With t = tan(kx/2), s = tan(ky/2) the integrand becomes rational on R², with denominator (1+s²)(1+t²)(s²t²+s²+t²)⁴. The s integral is taken by residues at the two poles in the upper half plane (s = i simple, s = i t/√(1+t²) of fourth order), and the t integral, after the substitution c = t/√(1+t²) = 2u/(1+u²), is taken as the integral of a rational function. The computation was done in `exact_J.py` in exact rational arithmetic, with no numerical recognition. Output: 23/40, −22/15, 32/15, b* = 11/32, 2J/π = 31/48. ∎

## 2. Theorem 1 (upper bound, unconditional)

**Theorem 1.** For hopping range 1, limsup_{r→0} T*(r)/r ≤ 31/48.

Proof. Take b = 11/32, q = q_b, μ = ρ²/2 and h_ρ = (ρ Re q, ρ Im q, p − μ). Since p = 2(1 − cos²(kx/2) cos²(ky/2)), we have p ≥ 0, its only zero is k = 0, and max p = 2. The zeros of q are the points with sin kx = sin ky = 0 (1 − b + b cos ≥ 1 − 2b > 0). Near k = 0, q = z + O(|z|³), p = |z|²/2 + O(|z|⁴).

Step 1, gap. |h|² − μ² = ρ²(|q|² − p) + p². Near k = 0, |q|² − p = |z|²/2 + O(|z|⁴) ≥ 0. Far away p ≥ c > 0, so on the whole torus there is a K with |q|² − p ≥ −K p². Hence for ρ² ≤ 1/K we have |h| ≥ μ, with equality at k = 0. That is, min|h| = ρ²/2 exactly. max|h| = 2 + O(ρ²). Consequently r(ρ) = (ρ²/4)(1 + O(ρ²)), continuous in ρ and tending to zero, so every small value of r is attained.

Step 2, Chern number. n = −ẑ only at points with m = 0 and h₃ < 0. Of the four zeros of q, p − μ < 0 only at k = 0. There Dm is invertible, so −ẑ is a regular value with a single preimage: |deg n| = 1.

Step 3, uniform bound in the core. Let H₀ = |z|²/2 + μ. For |z| ≤ δ₀ and small ρ, with O constants independent of ρ:

1. |h|² = 2μ|q|² + (p − μ)² = H₀² + O(H₀|z|⁴), that is |h| = H₀(1 + O(|z|²)).
2. D = |h| + p − μ = |z|² + O(H₀|z|²).
3. Using ∂_z|h| = (ρ² ∂_z|q|² + 2(p−μ) ∂_z p)/(2|h|), |h| N = D(|h| ∂_z q − q ∂_z p) − μ q ∂_z|q|².
4. |h| ∂_z q − q ∂_z p = μ + O(H₀|z|²) and q ∂_z|q|² = |z|² + O(|z|⁴).
5. On multiplying, the μ|z|² terms cancel: |h| N = O(H₀|z|⁴ + μH₀|z|²) = O(H₀²|z|²).

Substituting into (I2), for z ≠ 0, e ≤ C ρ² H₀⁴|z|⁴ / (H₀⁴|z|⁴) = C ρ² (at z = 0, D = 0 so (I2) has the form 0/0; since e is continuous the bound holds there too). So e/ρ² is uniformly bounded on the disc |z| ≤ δ₀. The cancellation expresses the fact that N = 0 in the exact Belavin Polyakov core, and it requires the choice μ = ρ²/2.

Step 4, outer region. For |z| ≥ δ, p ≥ c_δ > 0, |h| → p, D → 2p, ∂D → 2∂p uniformly. From (I2), e/ρ² → (1/2π)|∂_z(q/p)|² uniformly.

Steps 3 and 4 together: T(ρ)/ρ² → J/2π (the contribution of the inner disc is at most Cπδ², with δ arbitrary). With Step 1, T(ρ)/r(ρ) → 2J/π = 31/48. ∎

Numerical check (`check_proof.py`): for ρ = 0.4, 0.2, 0.1, 0.05, T/r = 0.6147, 0.6337, 0.6413, 0.6432; sup(e)/ρ² stays constant; min|h|/(ρ²/2) = 1.

## 3. Theorem 2 (lower bound, nondegenerate sequences)

Let h_j have degree at most d, |deg n_j| = 1, max|h_j| = 1 (scaling does not change T or r), r_j → 0.

**Assumption (H).** h_j → (0, 0, f) (in the coefficients), f ≥ 0, f has a unique zero k₀ and Hess f(k₀) is positive definite. Writing m_j = ρ_j q_j, ‖q_j‖ = 1, q_j → q, Dq(k₀) (as a 2×2 real matrix) is invertible.

**Theorem 2.** (Orbitals at the same position.) Under (H), liminf T_j/r_j ≥ (a/(πℓ²)) J(q, f) ≥ 1/(πa) ≥ 2/(πd²). Here Hess f(k₀) = a·I, |∂_z q(k₀)| = ℓ, J(q,f) = ∫|∂_z(q/f)|². Isotropy and conformality are not assumptions but conclusions.

Proof. If the liminf is infinite there is nothing to prove. Otherwise, along a subsequence T_j ≤ C r_j → 0 and E_j = 4π(1 + T_j) is bounded.

Step 1, location of the core. Since deg ≠ 0, n_j is surjective, so there is a point with m_j(k*_j) = 0 and f_j(k*_j) < 0 (f_j is the third component of h_j). f_j → f uniformly and f vanishes only at k₀, hence k*_j → k₀ and q(k₀) = 0. By the implicit function theorem f_j has a unique critical point k_j near k₀, a local minimum. ν_j = −f_j(k_j) > 0, ν_j → 0. λ_j = √ν_j. f_j(k_j + λ_j κ)/ν_j = −1 + Q_j(κ)/2 + O(λ_j|κ|³), Q_j → Q = Hess f(k₀). Since {f_j < 0} ⊂ B(k_j, Cλ_j), κ*_j = (k*_j − k_j)/λ_j is bounded; along a subsequence κ*_j → κ*.

Step 2, blow-up. σ_j = ρ_j/√ν_j, L_j = Dq_j(k_j) → L = Dq(k₀). Since q_j(k*_j) = 0,

ĥ_j(κ) = h_j(k_j + λ_j κ)/ν_j = ( σ_j [L_j(κ − κ*_j) + O(λ_j)], −1 + Q_j(κ)/2 + O(λ_j) ),

uniformly in C¹ on compact sets. n̂_j = ĥ_j/|ĥ_j|. By conformal invariance the energy of n̂_j on B_R is at most E_j, and its excess is at most 4πT_j → 0.

Step 3, σ_j → 0 is impossible. If it happened, n̂_j would converge locally uniformly to −ẑ inside the ellipse {Q = 2} and to +ẑ outside it. Along every line segment of length 2ε perpendicular to the ellipse, n̂_j turns through an angle π − o(1), and by Cauchy Schwarz ∫|∂_ν n̂_j|² ≥ (π − o(1))²/(2ε). Integrating along the ellipse gives energy ≥ c/ε, which exceeds the bound on E_j as ε → 0. Contradiction.

Step 4, σ_j → ∞ is impossible. If it happened, ĥ_j/σ_j → (L(κ − κ*), 0) and n̂_j → (cos φ, sin φ, 0), φ = arg L(κ − κ*), locally in C¹ for κ ≠ κ*. The excess of the limit must vanish: ∂_x n = ∓ n × ∂_y n. For a map with values in the equator the left side is horizontal and the right side points in the ẑ direction, so ∇φ = 0. Since L is invertible, φ is not constant. Contradiction.

Step 5, σ_j → σ ∈ (0, ∞). The limit is H(κ) = (σ L(κ − κ*), Q(κ)/2 − 1), a quadratic polynomial map. On the open dense set where H ≠ 0, n = H/|H| has zero excess: ∂_x n ± n × ∂_y n = 0. Multiplying by H and rearranging,

|H| (H × ∂_x H) = ∓ ( |H|² ∂_y H − (H·∂_y H) H ).

H × ∂_x H is not identically zero (L is invertible). Therefore |H| is a rational function, |H|² is the square of a rational function, hence the square of a polynomial: |H| = S, with S quadratic. Write S = Q/2 + l(κ) + c (l linear). Then

(S − Q/2 + 1)(S + Q/2 − 1) = σ² |L(κ − κ*)|².

The right side is of second degree and the second factor on the left is of second degree, so the first factor is constant: l = 0. (c + 1)(Q(κ) + c − 1) = σ²|L(κ − κ*)|². The left side has no linear term and the right side vanishes at κ*: κ* = 0, c = 1 and

Q(κ) = (σ²/2) |Lκ|², |H| = Q/2 + 1.

With ξ = σLκ/2, H = (2ξ, |ξ|² − 1), |H| = |ξ|² + 1: n is the standard Belavin Polyakov map composed with the linear map κ ↦ ξ. The stereographic coordinate is w = 1/ξ̄. With the orientation of (I1), zero excess means ∂_κ w = 0, that is ξ is complex linear: Lκ = ℓ e^{iφ} κ. From this Q = (σ²ℓ²/2)|κ|², that is

a = σ²ℓ²/2, equivalently ν_j = ρ_j² ℓ² / (2a) · (1 + o(1)).

Step 6, upper bound on the gap. ĥ_j(0) → H(0) = (0, 0, −1), that is |h_j(k_j)| = ν_j(1 + o(1)). Since max|h_j| = 1, r_j ≤ ν_j(1 + o(1)) = (ρ_j² ℓ²/2a)(1 + o(1)).

Step 7, lower bound on T. Fix δ > 0. On |k − k₀| ≥ δ, f ≥ c_δ > 0, and as in Step 4 of Theorem 1, e_j/ρ_j² → (1/2π)|∂_z(q/f)|² uniformly. Since e ≥ 0, T_j ≥ (ρ_j²/2π) J_δ (1 − o(1)), J_δ = ∫_{|k−k₀|≥δ} |∂_z(q/f)|². With Step 6, liminf T_j/r_j ≥ (a/(πℓ²)) J_δ, for every δ, hence for J(q,f) = sup_δ J_δ.

Step 8, lower bound on J. ζ = z − z₀. From Step 5, q = ℓe^{iφ}ζ + O(|ζ|²), f = (a/2)|ζ|²(1 + O(|ζ|)), so u = q/f = c₀/ζ̄ + O(1), |c₀| = 2ℓ/a. Stokes: ∫_{|ζ|≥δ} ∂_z u d²k has magnitude equal to 1/2 times the integral of u dz̄ over the circle |ζ| = δ, which is π|c₀| + O(δ). Cauchy Schwarz (area 4π²): J_δ ≥ (π|c₀| − O(δ))²/(4π²), so J(q,f) ≥ c₀²/4 = ℓ²/a². Conclusion: liminf T_j/r_j ≥ 1/(πa).

Step 9, Bernstein. g(t) = f(k₀ + t·e_x) is a one-variable trigonometric polynomial of degree at most d, 0 ≤ g ≤ 1 (f ≥ 0, max f ≤ 1), g''(0) = a. Bernstein's inequality twice: |g''| ≤ d² ‖g − 1/2‖_∞ ≤ d²/2. So a ≤ d²/2 and liminf T_j/r_j ≥ 2/(πd²). ∎

Numerical check (`check_proof.py`, Step 5): with the Hessian ratio set to 1:1.5, the best T over μ is 0.019, 0.016, 0.015 for ρ = 0.2, 0.1, 0.05. With Dq deviated from conformality by a factor 1.5, 0.043, 0.035, 0.033. In neither case does T go to zero. In the isotropic case 0.0064, 0.0016, 0.0004, and the best μ/ρ² = 0.5.

## 4. What the two theorems say together

1. For hopping range 1: limsup T*(r)/r ≤ 31/48 unconditionally.
2. For every sequence satisfying (H), liminf T/r ≥ (a/(πℓ²)) J(q,f). With f = a·p and the normalisation ℓ = 1, the right side is the reduced functional max(p)·J(q,p)/π from `notes/project_log.md`. So the lower direction of the matched asymptotics is proved in the class (H). The upper direction is proved only for the explicit family. Step 3 of Theorem 1 uses parity (q odd, p even); the same proof applies to pairs with this symmetry; for pairs without the symmetry the error terms worsen by one order and the proof as written does not go through.
3. In the class (H), liminf ≥ 2/(πd²). For hopping range 1, the best limit over (H) sequences lies between 0.63662 and 0.645833.
4. Hopping range 2: the old numerical minimum of the reduced problem (0.16085) was a grid error, see `notes/project_log.md`. What is proved: limsup T*/r ≤ 31/192 (product family, proof_general.md Section 8).
5. The relaxed form of (H) and the degenerate cases: [proof_general.md](proof_general.md). This file was checked there line by line and no error was found (the two models checked each other, not an outside expert).

## 4b. Theorem 3: upper bound for every hopping range

**Theorem 3.** For every d ≥ 1, limsup_{r→0} T*_d(r)/r ≤ 31/(48 d²). Moreover the infimum of liminf T/r over (H) sequences lies in the interval [2/(π d²), 31/(48 d²)] (Corollary below), with ratio at most 31π/96 = 1.0145. For the true T*_d the lower end is also proved: liminf T*_d(r)/r ≥ 2/(π d²), for every sequence (proof_unconditional.md, Theorem U).

Proof. Let g_ρ be the family of Theorem 1 (hopping range 1, p = 2 − (1+cos kx)(1+cos ky)/2). Write w = cos²(kx/2) cos²(ky/2), c = 2w − 1, so that p = 1 − c. The multiplier:

s_d(c) = (1 − T_d(c)) / (d² (1 − c)), T_d the Chebyshev polynomial.

s_d is a polynomial of degree d−1 in c, s_d ≥ 0 on [−1, 1], s_d(1) = T_d′(1)/d² = 1. Since w has hopping range 1, h = (s_d(c) + ε) g_ρ has hopping range d. Take ε = ρ²/(2 sin²(π/d)) (for d = 1 the multiplier is 1).

1. Since the multiplier is positive, n = h/|h| and hence T are the same as for g_ρ: T/ρ² → 31/192.
2. Maximum: |g_ρ| = p + O(ρ) uniformly, and s_d · p = (1 − T_d(c))/d² ≤ 2/d², with equality at the points where T_d(c) = −1. So max|h| = 2/d² + O(ρ) (at finite ρ it may exceed 2/d²; equality holds for the limit profile f = s_d p). This is the smallest value that Bernstein's inequality allows under the normalisation ∂²f(0) = 1.
3. Minimum: at k = 0, |h| = (1 + ε) ρ²/2. That it is larger elsewhere is seen in three regions. In the core (|z| ≤ δ₀), s_d ≥ 1 − C|z|² and |g_ρ| ≥ (|z|²/2 + μ)(1 − C|z|²), and the product is (1+ε)μ + |z|²(1/2 − O(μ + δ₀²)). In the outer region where s_d ≥ η, |h| ≥ η (min p − μ) > (1+ε)μ (the min is taken outside the core). The region s_d < η is near the zeros of s_d, where c ≤ cos(2π/d) + o(1) (the o(1) is for η → 0: first η small for fixed d, then ρ small), so p ≥ 2 sin²(π/d) − o(1), and |h| ≥ ε (p − μ) = ρ²(1 − o(1)) > (1+ε) ρ²/2.
4. r = (ρ² d²/4)(1 + o(1)), T/r → (31/192) · 4/d² = 31/(48 d²). ∎

**Corollary (within (H)).** If ε > 0 is kept fixed, the limit f_ε = (s_d + ε) p has its only zero at k = 0, its Hessian is (1+ε)·I, so the sequence satisfies (H). By the same proof (in step 3, |h| ≥ ε · min p suffices in the outer region), T/r → (31/96) · max(f_ε)/(1+ε), and max f_ε ≤ 2/d² + 2ε. As ε → 0 the infimum over (H) is at most 31/(48 d²).

Numerical (`cheb_family.py`, r computed from the proved minimum, since the grid does not contain k = 0): T/r · d², for ρ = 0.05, 0.025, 0.0125 respectively. d = 2: 0.6457, 0.6457, 0.6458. d = 3: 0.6530, 0.6476, 0.6462. d = 4: 0.6649, 0.6505, 0.6470. d = 5: 0.7002, 0.6594, 0.6492. Limit 0.6458. For large d convergence is slow; for d = 5 the figures show a trend.

Note. The limit of the ε → 0 family is f = (1 − T_d(c))/d²; for d = 2 it has two zero lines, for d ≥ 3 it has zero curves, so it lies outside (H). It was not shown that this family is the best one for d ≥ 2: the condition max f = 2/d² determines f only on the axes.

Optimality check (`cheb_opt.py`, hopping range 2, 75 free parameters, started from the Chebyshev family, measured at L = 512, 1024): at r = 0.0192, 0.0099, 0.0049, T/r = 0.16071, 0.16089, 0.16114. The values rise as r decreases; linear extrapolation in r gives 0.1614, in √r gives 0.1617, consistent with 31/192 = 0.16146. So at finite r there are models better than the family by 0.5 to 2 percent, but there is no sign of going below 31/192 in the limit. This is not a proof, only a local search from a single start.

The same multiplier also applies to displaced orbitals (n and δ unchanged, T unchanged). With d = 2, s = w: limsup T*/r ≤ M(A)(J_min(A) − 1)/π, M(A) = max(w · p_A). With A = 0.6561, witness b = 0.311, the bound is 1.957e-4 (`cheb_disp.py`), one fifth of the 9.727e-4 for hopping range 1; it was not shown to be the best over A. M(A) is closed form: with u = cos²(kx/2), v = cos²(ky/2), w p_A = uv[4A + (2 − 4A)(u + v) − 4(1 − A)uv]; for A > 1/2 the maximum at fixed uv is at u = v = t (u + v ≥ 2√(uv), the coefficient is negative), and t is the positive root of 8A + 6(2 − 4A)t − 16(1 − A)t² = 0. At A = 0.6561, t = 0.69388, M = 0.527485, slope 1.95666e-4 (Codex referee reading, 2026-11-27). Gap minimum: take the multiplier w + ρ². On the line kx = π, p_A = 2A + 1 + (1 − 2A) cos ky ≥ 2 (A ≥ 1/2), and the same for ky = π; in a fixed neighbourhood of the lines p_A > 3/2, and there |h| ≥ ρ²(3/2 − μ) > (1 + ρ²)μ. Near the origin the core estimate (w = 1 + O(|k|²)) gives a strict increase, and on the remaining compact region w p_A has a positive lower bound. So the minimum is only at the origin, with value (1 + ρ²)ρ²/2. Direct computation: at ρ = 0.05, 0.025, 0.0125, T/r = 2.38e-4, 2.06e-4, 1.98e-4.

## 4c. Theorem 4: at large hopping range the constant descends to 2/π (2026-11-27)

In this section p₀ = 2 − (1+cos kx)(1+cos ky)/2 = 1 − c (the p of Theorem 3). J(q) = ∫_{T²} |∂_z(q/p₀)|² d²k. Q_m: complex trigonometric polynomials with harmonics |rx|, |ry| ≤ m, odd (q(−k) = −q(k)), with ∂_z q(0) = 1, ∂_z̄ q(0) = 0. J_m = min_{Q_m} J. κ⁺_d = limsup_{r→0} T*_d(r)/r, κ⁻_d = liminf.

**Theorem 4.**
(a) For every q ∈ Q_m and D ≥ 1, the family h = (s_D(c) + ε)(ρ Re q, ρ Im q, p₀ − ρ²/2), with the choice ε = ε_D(ρ) = ρ²/(2 sin²(π/D)) (D ≥ 2; for D = 1 the multiplier is 1), has hopping range d = m + D − 1 and T/r → 2J(q)/(π D²). (If ε is kept fixed the limit is J(q) max((s_D+ε)p₀)/(π(1+ε)), which is larger.) J_m is a minimum: Q_m is a finite-dimensional affine space and J is a quadratic form on it. Hence for every 1 ≤ m ≤ d, κ⁺_d ≤ 2 J_m / (π (d − m + 1)²).
(b) J_m ≥ 1 and J_m → 1 (m → ∞).
(c) lim_{d→∞} d² κ⁺_d = lim_{d→∞} d² κ⁻_d = 2/π.

So the lower bound of Theorem U is sharp at large hopping range, and the hopping range 1 family with Chebyshev multiplier (31/48) is not the best at large d.

Proof.

(a) The proof of Theorem 1 uses only the following about q: q = z + O(|z|³) (being odd there is no second order term, and the first order term is z by the conditions), and that k = 0 is an isolated zero of q. Step 1: near k = 0, |q|² − p₀ = |z|²/2 + O(|z|⁴) ≥ 0, and far away, since p₀ ≥ c > 0, |q|² − p₀ ≥ −p₀ ≥ −p₀²/c; so min|g_ρ| = ρ²/2, only at k = 0. Step 2: for small ρ, in {p₀ < μ} the only zero of q is k = 0, where Dq is invertible, |deg| = 1. Steps 3 and 4 carry over unchanged. The result is T/ρ² → J(q)/2π. The multiplier part is identical to the proof of Theorem 3 (n and T do not change, max|h| → 2/D², min|h| = (1+ε)ρ²/2; the estimates used, |g_ρ| ≥ (μ + |z|²/2)(1 − C|z|²) in the core and |g_ρ| = p₀ + O(ρ) outside, both hold for a general q): r = (ρ²D²/4)(1 + o(1)), T/r → (J/2π)(4/D²). Harmonic degree: q has at most m, s_D(c) at most D − 1, p₀ s_D(c) at most D ≤ m + D − 1.

(b) Lower bound: ∫_{T²} ∂_z(q/p₀) d²k = −2π (residue of the 2/z̄ singularity at k = 0, disp_theory.md Lemma 1) and Cauchy Schwarz: J ≥ (2π)²/(4π²) = 1.

Upper bound. Let ζ be the Weierstrass zeta function of the lattice 2πZ + 2πiZ. By the square symmetry (ζ(iz) = −iζ(z)) and the Legendre relation, ζ(z + 2π) = ζ(z) + 1/2, ζ(z + 2πi) = ζ(z) − i/2. Hence Z(z) = ζ(z) − z̄/(4π) is doubly periodic, odd, real analytic away from the lattice points, ∂_z̄ Z = −1/(4π), and Z = 1/z − z̄/(4π) + O(|z|³). Taking φ = 2·conj(Z), φ is periodic, odd, ∂_z φ = −1/(2π) is constant, φ = 2/z̄ − z/(2π) + O(|z|³). Define ψ = φ p₀. Then ∫|∂_z(ψ/p₀)|² = 4π² · (1/2π)² = 1.

Smoothness of ψ: p₀ = |z|²/2 + p₄ + O(|z|⁶), p₄ homogeneous of fourth degree. ψ = z + 2p₄/z̄ − z|z|²/(4π) + R₅, |D^j R₅| ≤ C|z|^{5−j} (j ≤ 3). 2p₄/z̄ is homogeneous of third degree and smooth away from the origin: its second derivatives are homogeneous of degree one and its third derivatives are bounded. So ψ ∈ C^{2,1}(T²), odd, ∂_z ψ(0) = 1, ∂_z̄ ψ(0) = 0.

Approximation. Let σ_m ψ be the two-variable Fejér mean: harmonics |rx|, |ry| ≤ m, it preserves oddness and commutes with derivatives. Since D²ψ is Lipschitz, σ_m D²ψ → D²ψ uniformly and the Lipschitz constants are uniformly bounded; by interpolation ‖ψ − σ_m ψ‖_{C^{2,1/2}} → 0. Since e = ψ − σ_m ψ is odd, e(0) = 0 and D²e(0) = 0. For the first derivatives, adding α sin kx + β sin ky makes ∂_z e(0) = ∂_z̄ e(0) = 0 (the determinant of the 2×2 system is i/2 ≠ 0, |α| + |β| ≤ C‖e‖_{C¹}). For the resulting q_m ∈ Q_m (m ≥ 1) and ẽ = ψ − q_m, ε_m = ‖ẽ‖_{C^{2,1/2}} → 0, ẽ(0) = 0, Dẽ(0) = 0, D²ẽ(0) = 0. From this |D²ẽ| ≤ ε_m|k|^{1/2}, |Dẽ| ≤ ε_m|k|^{3/2}, |ẽ| ≤ ε_m|k|^{5/2}. With p₀ ≥ c|k|² and |∂_z p₀| ≤ C|k| (on the fundamental square),

|∂_z(ẽ/p₀)| ≤ |∂_z ẽ|/p₀ + |ẽ||∂_z p₀|/p₀² ≤ C ε_m |k|^{−1/2},

which is in L²: ‖∂_z(ẽ/p₀)‖_{L²} ≤ C ε_m. Triangle inequality: J(q_m)^{1/2} ≤ 1 + C ε_m. So J_m → 1.

(c) Upper: for ε > 0 fix m with J_m ≤ 1 + ε; from (a), d² κ⁺_d ≤ (2/π)(1 + ε)(d/(d − m + 1))² → (2/π)(1 + ε). Lower: Theorem U, d² κ⁻_d ≥ 2/π. ∎

Numerical (`jm_range.py`, least squares, L = 384 and 768 Richardson): J_1 = 1.01447263 (exact value 31π/96 = 1.01447263), J_2 = 1.003393, J_3 = 1.001412, J_4 = 1.000755, J_5 = 1.000467. J_m − 1 falls roughly like m^{−2.1}. Direct test (`jm_check.py`, T/ρ² at ρ = 0.2, 0.1, 0.05): for m = 2, 0.15806, 0.15898, 0.15944 (limit J_2/2π = 0.15969), for m = 1, 0.15995, 0.16078, 0.16121 (limit 0.16146). The J_m values are numerical; what is proved is (a), (b), (c). I wrote this section and Codex read it as referee (2026-11-27): "proved" for (b) and (c); for (a) it asked that the choice of ε be written into the statement, which is done above. No outside expert has read it.

Reading. (1) The constant d² κ_d descends, as d → ∞, from the interval [2/π, 31/48] at d = 1 to exactly 2/π. (2) At finite d this family beats 31/(48 d²) only when J_m/J_1 < ((d − m + 1)/d)²: for m = 2, d ≥ 183. For small and medium d the best proved upper bound is still 31/(48 d²). With the numerical rate J_m − 1 ≈ C m^{−2} the best m is about d^{1/3} and d² κ_d − 2/π = O(d^{−2/3}); this rate is not proved. (3) p₀ was held fixed; if p is also left free, better bounds may appear at medium d; not tried.

## 5. Unproved items

1. Sequences outside (H). Compactness always gives a limit h_∞, but these cases were not treated: several zeros of f, zero curves (for hopping range 1 an example is (1 − cos kx)(1 − cos ky)), higher order zeros, Dq(k₀) singular, the limit being of the form (0,0,f). The expectation is that in these cases T/r is larger, in most of them infinite. Sketched route: classify the general blow-up limits as s·N (s a polynomial, N Belavin Polyakov); if s is not constant, Bernstein for the fourth derivative pushes r to order λ⁴. This was not written out and not checked.
2. That the global minimum of the reduced problem for hopping range 1 is 31/48. There is a numerical scan (5268 points, six starts), no proof. So "the limit = 31/48" is still a numerical claim; the proved interval is [2/π, 31/48] and only in the class (H).
3. The correction term in T*(r) = (31/48) r − O(r^{3/2}) is numerical.
4. In Step 8, if f had another zero the residues could cancel each other and J ≥ ℓ²/a² would fail. (H) rules this out. In the general case the excess near the second zero must be bounded from below separately.
