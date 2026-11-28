# Hypothesis (H) of Theorem 2: what can be removed

Date: 2026-11-27. Companion to [proof.md](proof.md). Nothing here was read by an independent expert.

Labels used on every claim: [PROVEN] means every step is written out below and I checked it line by line. [CITED] means a classical theorem is quoted and not reproved. [SKETCH] means an argument that is not complete. [NUMERICAL] means computed, not proven.

## 0. Result in short

1. No counterexample was found. The specific worry (two zeros of f with cancelling residues) cannot lower the limit: in that configuration T/ρ² and T/r go to infinity (Proposition D, [PROVEN], with a numerical check).
2. Lemma A [PROVEN]: if T_j → 0 then every limit of h_j is f·e with a fixed unit vector e and f ≥ 0. This removes the assumption "the limit has the form (0,0,f)" from (H).
3. Lemma B [PROVEN, constant not explicit]: in a fixed gauge, liminf T_j/ρ_j² ≥ J(q,f)/2π > 0 for every sequence with T_j → 0, and the infimum of the right side over all admissible (q,f) is a positive number c_d. I only have c_d by compactness, not in closed form.
4. Theorem A [PROVEN]: (H) can be replaced by "the zero of f at which the bubble forms is nondegenerate, and n_j stays away from −e outside a fixed disc around it". No assumption on Dq. The second condition holds automatically when all zeros of f are nondegenerate (any number of them), and also whenever f_j ≥ 0 outside the disc, whatever the zero set of f looks like there. Conclusion as before: liminf T/r ≥ 1/(πa) ≥ 2/(πd²).
5. Theorem C [PROVEN, conditional]: for an arbitrary limit f, if (P1) one Belavin Polyakov bubble forms at some scale and (P2) the image of the rest of the torus misses an open set of the sphere, then liminf T/r ≥ 2/(πd²), and the liminf is finite only if the bubble sits at a nondegenerate isotropic zero of f.
6. [Superseded 2026-11-27: (P1) and (P2) are now proved or bypassed for every sequence in proof_unconditional.md; Section 7 below describes the state before that.] Was open: (P1) and (P2) themselves when the bubble sits at a degenerate point of the zero set of f, or when n_j comes close to every point of the sphere near a degenerate part of the zero set. Range 1 is not closed. Section 7 states this precisely.
7. No error was found in Theorem 1 or Theorem 2 of proof.md (Section 9 lists what was checked).
8. Two side results on range 2 (Section 7). The stored reduced optimum has p nearly zero along a whole line, not at a second point, and its value 0.16085 is a grid artifact: on finer grids the same pair gives about 0.183 [NUMERICAL]. An explicit product family gives limsup T*(r)/r ≤ 31/192 = 0.16146 in range 2, 1.45 percent above the bound.

## 1. Setup, notation, four identities

As in proof.md: h_j real trigonometric polynomials of degree at most d, h_j ≠ 0, |deg n_j| = 1, max|h_j| = 1, r_j = min|h_j| → 0. If liminf T_j/r_j = ∞ there is nothing to prove. Otherwise pass to a subsequence with T_j ≤ C r_j, so T_j → 0 and E_j = (1/2)∫|∇n_j|² = 4π(1 + T_j) → 4π. The coefficients are bounded, so a further subsequence converges in every C^k norm to some h_∞ with max|h_∞| = 1 and min|h_∞| = 0. The orientation is fixed as in (Ö1) of proof.md, so the excess density e_j is nonnegative.

For a map written as h = (m, h₃), w = m/D, D = |h| + h₃:

(I1) |w|² = (|h| − h₃)/(|h| + h₃). In particular |w| ≤ 1 exactly where h₃ ≥ 0.

(I2) Cauchy Schwarz. If w is smooth on an open set Ω (that is, n ≠ −ẑ on the closure of Ω), then ∫_Ω e d²k ≥ (2/π) |∫_Ω ∂_z w d²k|² / ∫_Ω (1 + |w|²)² d²k. This is (Ö1) and Cauchy Schwarz for the product of ∂_z w/(1+|w|²) and (1+|w|²).

(I3) Stokes. d(g dz̄) = ∂_z g dz∧dz̄ = −2i ∂_z g dx∧dy, hence |∫_Ω ∂_z g d²k| = (1/2) |∮_{∂Ω} g dz̄|.

(I4) Frame invariance. e is unchanged if n is replaced by Rn with R a rotation of the sphere. So (I2) may be applied to the stereographic coordinate of Rn for any R.

Proof of (I1): |w|² = |m|²/D² = (|h|² − h₃²)/(|h| + h₃)².

## 2. Lemma A: the limit is always f·e with f ≥ 0

**Lemma A.** [PROVEN, uses [CITED] facts in A2 and A5] Let h_j be as in Section 1 with T_j → 0 and h_j → h_∞. Then there are a unit vector e and a real trigonometric polynomial f of degree at most d with f ≥ 0, max f = 1, min f = 0, such that h_∞ = f·e.

Proof. Let Z = {h_∞ = 0}. h_∞ is real analytic and not identically zero, so Z is closed and has measure zero. Let U = T² \ Z and n_∞ = h_∞/|h_∞| on U.

A1. On compact subsets of U, h_j → h_∞ in C¹ and |h_∞| is bounded below, so n_j → n_∞ in C¹ and e_j → e_∞ uniformly, where e_∞ is the excess density of n_∞. By Fatou, ∫_U e_∞ ≤ liminf T_j = 0 and (1/2)∫_U |∇n_∞|² ≤ liminf E_j = 4π. So n_∞ is conformal on U with the orientation of (Ö1): in any stereographic chart its coordinate is antiholomorphic in z.

A2. Local factorisation. [CITED: the ring of convergent real power series in two variables is a unique factorisation domain; two germs without common factor have, after complexification, an isolated common zero.] Near every point k₁ of T² one can write h_∞ = s·g with s a real analytic scalar (the greatest common divisor of the three components) and g a real analytic vector whose only possible zero near k₁ is k₁ itself. Let F be the set of points k₁ for which g(k₁) = 0 in such a factorisation. Every k₁ has a neighbourhood containing no other point of F, so F is finite. [Patch 2026-11-27: the cited fact is for two germs, and three germs without common factor need not be pairwise coprime. Pick g_a ≢ 0; for t ∈ R³ outside finitely many proper subspaces, g_a and Σ t_i g_i are coprime, and the zeros of g are among their common zeros. See proof_unconditional.md Section 10b, P1.]

A3. s does not change sign near a point of Z \ F. This uses only that E_j is bounded. Let k₁ ∈ Z \ F and let W be a convex neighbourhood of k₁ on which h_∞ = s·g, g ≠ 0, and the angle between g/|g| and N₀ = g(k₁)/|g(k₁)| is less than 0.1. Suppose s takes both signs in W. Choose a, b ∈ W and ϱ > 0 with s > 0 on the disc D(a,ϱ) ⊂ W and s < 0 on D(b,ϱ) ⊂ W. Put v = b − a, let Σ be the diameter of D(a,ϱ) perpendicular to v, and γ_x(t) = x + tv for x ∈ Σ, t ∈ [0,1]. For η > 0 smaller than the minimum of |s| on the two discs let Z_η = {k ∈ W : |s(k)| < η}. On W \ Z_η we have |h_∞| ≥ η·min_W|g| > 0, so n_j → n_∞ = sign(s)·g/|g| uniformly there. Hence for j ≥ j(η) the angle between n_j and sign(s)·N₀ is below 0.2 on W \ Z_η. Fix x ∈ Σ. Let t₂ = inf{t : s(γ_x(t)) ≤ −η} and t₁ = sup{t < t₂ : s(γ_x(t)) ≥ η}. On (t₁,t₂) we have |s| < η, and n_j turns by at least π − 0.4 between γ_x(t₁) and γ_x(t₂). If ℓ_x denotes the length of this piece of the segment, Cauchy Schwarz gives ∫ |∇n_j|² ds ≥ (π − 0.4)²/ℓ_x along the piece. Integrating over x ∈ Σ and using ∫_Σ dx/ℓ_x ≥ (2ϱ)²/∫_Σ ℓ_x dx and ∫_Σ ℓ_x dx ≤ |Z_η|:

∫_W |∇n_j|² d²k ≥ 4ϱ²(π − 0.4)² / |Z_η| for j ≥ j(η).

As η → 0, |Z_η| → |Z ∩ W| = 0. This contradicts the bound on E_j.

A4. By A3 we may take s ≥ 0 on each such W. Then n_∞ = g/|g| on W \ Z, and g/|g| is real analytic on W. So n_∞ extends to a real analytic map ñ: T² \ F → S². Its excess density vanishes on the dense set U, hence everywhere, and its energy is at most 4π because Z has measure zero.

A5. Removable singularities. [CITED: a holomorphic map from a punctured disc to the Riemann sphere with finite spherical area extends holomorphically over the puncture; otherwise the puncture is an essential singularity and by the great Picard theorem the area is infinite.] So ñ extends to an antiholomorphic map T² → S².

A6. Such a map has E = 4π|deg| ≤ 4π. Degree ±1 would give a biholomorphism between a torus and a sphere, which does not exist. So the degree is 0, E = 0 and ñ is a constant e. Then h_∞ = |h_∞|·e on U, hence on T², and f = h_∞·e = |h_∞| ≥ 0 is a trigonometric polynomial of degree at most d with max f = 1 and min f = lim r_j = 0. ∎

Remarks. The lemma needs T_j → 0. That is not an extra assumption for the question at hand, because it follows from liminf T/r < ∞ and r_j → 0. The degree of n_j is not used. From now on the target is rotated so that e = ẑ, and h_j = (m_j, f_j) with m_j → 0 and f_j → f. Z = {f = 0}.

## 3. Lemma B: T is at least of order ρ² for every sequence

Gauge. The splitting h_j = (m_j, f_j) depends on the frame: a rotation by a small angle changes m_j by a multiple of f_j. Fix it as follows. Let e_j be a unit eigenvector for the largest eigenvalue of the matrix ∫ h_j h_jᵀ d²k. This matrix tends to (∫f²)·ẑẑᵀ, whose largest eigenvalue is simple, so e_j → ẑ with the right sign. Rotate h_j by a rotation R_j → 1 taking e_j to ẑ. T_j and r_j do not change. The eigenvector equation gives

∫ f_j m_j d²k = 0.

m_j is not identically zero, since otherwise n_j = ±ẑ and deg n_j = 0. Put ρ_j = ‖m_j‖ (L² norm on the torus), q_j = m_j/ρ_j. On a subsequence q_j → q with ‖q‖ = 1 and ∫ f q = 0.

**Lemma B1.** [PROVEN] Let f be a real and q a complex trigonometric polynomial, f not identically zero. If ∂_z(q/f) = 0 on a nonempty open set where f ≠ 0, then q = c·f for a constant c.

Proof. The trigonometric polynomial f ∂_z q − q ∂_z f vanishes on an open set, hence identically, also for its extension to complex (kx, ky). Use the complex coordinates ζ = kx + i ky, η = kx − i ky on C² (on real points ζ = z, η = z̄, ∂_z = ∂_ζ). A harmonic becomes exp(i(m kx + n ky)) = exp(a_{mn} ζ + b_{mn} η) with a_{mn} = (n + im)/2, b_{mn} = (−n + im)/2. Write F = Σ f_{mn} exp(a_{mn}ζ + b_{mn}η) for f and G = Σ g_{mn} exp(a_{mn}ζ + b_{mn}η) for q. Then F ∂_ζ G − G ∂_ζ F = 0 on C². Fix η₀. The numbers a_{mn} are pairwise distinct, so F(·,η₀) is an exponential polynomial in ζ with at least one nonzero coefficient f_{mn}exp(b_{mn}η₀), hence not identically zero. Where it is nonzero, ∂_ζ(G/F) = 0, so G(ζ,η₀) = c(η₀)·F(ζ,η₀) for all ζ. Exponentials with distinct frequencies are linearly independent, so g_{mn} = c(η₀) f_{mn} for all (m,n). Choosing (m,n) with f_{mn} ≠ 0 shows that c(η₀) does not depend on η₀. So G = cF and q = cf. ∎

**Lemma B.** [PROVEN; the constant c_d is not explicit] In the gauge above, for every sequence with T_j → 0,

liminf T_j/ρ_j² ≥ J(q,f)/2π, J(q,f) = ∫_{f>0} |∂_z(q/f)|² d²k ∈ (0, ∞].

Moreover c_d = (1/2π)·inf J(q,f) > 0, the infimum taken over all pairs with deg ≤ d, f ≥ 0, max f = 1, min f = 0, ‖q‖ = 1, ∫fq = 0. Hence liminf T_j/ρ_j² ≥ c_d for every such sequence.

Proof. On a compact K ⊂ {f > 0}: |h_j| → f, D_j → 2f, ∂_z D_j → 2∂_z f uniformly (use ∂_z|h| = (ρ²∂_z|q|² + 2f_j∂_z f_j)/(2|h|)). By (Ö2), e_j/ρ_j² → (1/2π)|∂_z(q/f)|² uniformly on K. Since e_j ≥ 0, liminf T_j/ρ_j² ≥ (1/2π)∫_K |∂_z(q/f)|², and K is arbitrary. Positivity: if J(q,f) = 0 then ∂_z(q/f) = 0 on {f>0}, so q = cf by Lemma B1, and ∫fq = 0 forces c = 0, contradicting ‖q‖ = 1. For the infimum: the set of admissible pairs is compact. If (q_n, f_n) → (q,f) and K ⊂ {f>0} is compact, then f_n > 0 on K for large n and the integrands converge uniformly on K, so ∫_K|∂_z(q/f)|² ≤ liminf J(q_n,f_n). So J is lower semicontinuous and positive on a compact set, and its infimum is attained and positive. ∎

Remarks. (1) Without the gauge the statement is false: q = cf gives J = 0. The inequality liminf T_j/ρ_j² ≥ J(q,f)/2π itself holds in any frame, only its positivity needs the gauge. (2) J is lower semicontinuous but not continuous (Section 6), so J(q,f) of the limit pair can be strictly smaller than the limit of T_j/ρ_j². (3) I did not obtain c_d in closed form. That part of the request is not met.

## 4. Theorem C: a conditional bound for arbitrary f

N_μ(κ) = (2μκ, |μκ|² − 1)/(1 + |μκ|²) for μ ∈ C \ {0} is the Belavin Polyakov map. Its stereographic coordinate is w = 1/(μ̄κ̄), N_μ(0) = −ẑ, N_μ(∞) = ẑ. B_μ(κ) = (2μκ, |μκ|² − 1) is its polynomial numerator.

(P1) There are points c_j ∈ T², scales λ_j → 0 and μ ≠ 0 with n_j(c_j + λ_j κ) → N_μ(κ) locally uniformly in κ ∈ R².

(P2) There are R₀ > 0 and a nonempty open set V ⊂ S² such that n_j(k) ∉ V for all k ∈ T² \ B(c_j, R₀λ_j) and all large j.

(P1) says that one bubble forms at one scale and that its value at infinity equals the value ẑ of the background. (P2) says that the rest of the torus is not mapped densely onto the sphere.

**Theorem C.** [PROVEN, given (P1) and (P2)] Let h_j → f·ẑ be as in Sections 1 and 2 and assume (P1), (P2). Then

T_j ≥ (λ_j²/(2π|μ|²))(1 − o(1)), r_j ≤ (d²λ_j²/(4|μ|²))(1 + o(1)), so liminf T_j/r_j ≥ 2/(πd²).

No assumption on the zero set of f or on q is made.

Proof.

Step 1, lower bound for T. ẑ ∉ V: otherwise, for a fixed k with f(k) > 0 and k ≠ lim c_j, n_j(k) → ẑ ∈ V while k lies outside B(c_j, R₀λ_j) for large j. Choose p ∈ V and ε > 0 with the cap of angular radius ε around p inside V. Let R₁ be a rotation with R₁p = −ẑ and w'_j the stereographic coordinate of R₁n_j. For R ≥ R₀ let Ω_j = T² \ B(c_j, Rλ_j). On Ω_j, w'_j is smooth and |w'_j| ≤ W = cot(ε/2). Almost everywhere w'_j → c, the coordinate of R₁ẑ, and 1 + |c|² = 2/(1 − p·ẑ). By dominated convergence

∫_{Ω_j} (1 + |w'_j|²)² d²k → 4π²(1 + |c|²)².

On the circle |κ| = R, R₁n_j(c_j + λ_jκ) → R₁N_μ(κ) uniformly. The coordinate of R₁N_μ is a Möbius image of w = 1/(μ̄κ̄): w' = (αw + β)/(−β̄w + ᾱ) with |α|² + |β|² = 1. At w = 0 this gives c = β/ᾱ, so 1 + |c|² = 1/|α|² and α ≠ 0. Explicitly

w' = β/ᾱ + 1/(ᾱ²μ̄(κ̄ − κ̄_p)), κ̄_p = β̄/(ᾱμ̄),

(check: (α + βμ̄κ̄)/(ᾱμ̄κ̄ − β̄) − β/ᾱ = (|α|² + |β|²)/(ᾱ(ᾱμ̄κ̄ − β̄))). κ_p is the point with N_μ(κ_p) = p. |κ_p| ≤ R₀, since otherwise n_j(c_j + λ_jκ_p) → p ∈ V at a point outside B(c_j, R₀λ_j). Take R > R₀. Then ∮_{|κ|=R} w' dκ̄ = −2πi/(ᾱ²μ̄), and by (I3)

|∫_{Ω_j} ∂_z w'_j d²k| = (λ_j/2)·|∮_{|κ|=R} w'_j(c_j + λ_jκ) dκ̄| = (πλ_j/(|α|²|μ|))(1 + o(1)).

The boundary of Ω_j is this circle only. By (I2) and (I4),

T_j ≥ (2/π)·(π²λ_j²/(|α|⁴|μ|²))·(|α|⁴/4π²)·(1 − o(1)) = (λ_j²/(2π|μ|²))(1 − o(1)).

The factors |α|⁴ cancel, so the choice of p does not matter.

Step 2, blow-up of h_j itself.

Lemma C1. [PROVEN] For λ ∈ (0,1] let V_λ be the complex span of the functions exp(iλ(aκ_x + bκ_y)), |a|,|b| ≤ d, and V₀ the polynomials of degree at most 2d in κ_x and at most 2d in κ_y. Then there is C such that every g ∈ V_λ, λ ∈ (0,1], is a combination Σ c_{ab}E^λ_{ab} with |c| ≤ C·sup_{|κ|≤1}|g|, where E^λ_{ab}(κ) = exp(−iλd(κ_x + κ_y))·θ_λ(κ_x)^a θ_λ(κ_y)^b, θ_λ(t) = (exp(iλt) − 1)/(iλ), θ₀(t) = t, 0 ≤ a,b ≤ 2d.

Proof. For λ > 0 the E^λ_{ab} span V_λ (binomial expansion, a triangular change of basis from the exponentials). They depend continuously on λ ∈ [0,1] together with all κ derivatives, locally uniformly, and E⁰_{ab} = κ_x^a κ_y^b. For each λ ∈ [0,1] they are linearly independent on the unit disc (monomials for λ = 0, exponentials with distinct frequencies for λ > 0). So (λ, c) ↦ sup_{|κ|≤1}|Σ c_{ab}E^λ_{ab}| is continuous and positive on the compact set [0,1] × {|c| = 1}, and has a positive minimum. ∎

Let M_j = sup_{|κ|≤1}|h_j(c_j + λ_jκ)| > 0 and g_j(κ) = h_j(c_j + λ_jκ)/M_j. The components of g_j lie in V_{λ_j}. By Lemma C1 their coefficients are bounded, so on a subsequence g_j → G in C^∞ on compact sets, where G is a real polynomial map R² → R³ with components in V₀ and sup_{|κ|≤1}|G| = 1.

Lemma C2. [PROVEN] G = S·B_μ with a real polynomial S ≥ 0, S not identically zero.

Proof. {G ≠ 0} is open and dense. There G/|G| = lim g_j/|g_j| = lim n_j(c_j + λ_jκ) = N_μ by (P1). So G = S̃·B_μ with S̃ = |G|/(1 + |μκ|²) ≥ 0 continuous. Use real coordinates x + iy = μκ. Then 2S̃x = G₁, 2S̃y = G₂, S̃(x² + y² − 1) = G₃, where G₁ + iG₂ is the transverse part of G. So 2x·G₃ = (x² + y² − 1)·G₁ as polynomials. x is prime in R[x,y] and does not divide x² + y² − 1, so x divides G₁. Hence S̃ = G₁/(2x) is a polynomial S. ∎

Step 3, the gap. r_j = min|h_j| ≤ |h_j(c_j + λ_jκ)| = M_j|g_j(κ)| for every κ. So r_j ≤ M_j for all j, and r_j ≤ M_j(S(0) + o(1)) because |G(0)| = S(0).

Step 4, Bernstein. From f_j(c_j + λ_jκ) = M_j g_{j,3}(κ): λ_j^{|α|} ∂^α f_j(c_j) = M_j(∂^α G₃(0) + o(1)) for every multi-index α.

Case S = S₀ constant (then S₀ > 0). G₃ = S₀(|μ|²|κ|² − 1), ∂²G₃/∂κ_x² = 2S₀|μ|². The function t ↦ f_j(c_j + t e_x) is a trigonometric polynomial of degree at most d with values in [min f_j, max f_j], and max f_j − min f_j → max f − min f = 1. Bernstein's inequality applied twice to this function minus the midpoint of its range gives ∂_x²f_j ≤ (d²/2)(1 + o(1)). Hence 2M_jS₀|μ|²(1 + o(1)) ≤ λ_j²(d²/2)(1 + o(1)), that is M_jS₀ ≤ (d²λ_j²/(4|μ|²))(1 + o(1)). With Step 3 this is the stated bound on r_j, and with Step 1, T_j/r_j ≥ (2/(πd²))(1 − o(1)).

Case S not constant. Then G₃ = S·(x² + y² − 1) has degree D ≥ 3. Choose α with |α| = D and ∂^αG₃ a nonzero constant. By Bernstein in each variable |∂^α f_j| ≤ d^D max|f_j| ≤ d^D. So M_j = O(λ_j^D) = o(λ_j²), r_j ≤ M_j, and T_j/r_j → ∞. ∎

**Corollary C3.** [PROVEN, given (P1) and (P2)] Under (P1) and (P2), if liminf T_j/r_j < ∞ then S is constant, k₀ = lim c_j is a zero of f, and Hess f(k₀) = a·I with a > 0. In range 1, S is always constant.

Proof. S is constant by the second case of Step 4. Then λ_j² Hess f_j(c_j)/M_j → 2S₀|μ|²·I, so Hess f_j(c_j) is asymptotically a positive multiple of the identity, and Hess f_j(c_j) → Hess f(k₀). So Hess f(k₀) = a·I with a ≥ 0. If a = 0 then ∂_x²f_j(c_j) → 0, so M_jS₀ = o(λ_j²) by the identity of Step 4 and T_j/r_j → ∞. Also f_j(c_j) = M_j(G₃(0) + o(1)) → 0, so f(k₀) = 0. For range 1: G₃ = S·(|μ|²κ_x² + |μ|²κ_y² − 1) has degree at most 2 in κ_x and at most 2 in κ_y, so S depends on neither variable. ∎

So under (P1) and (P2) the picture is complete: the bound 2/(πd²) holds, and a finite limit occurs only with the bubble at a nondegenerate isotropic zero. The case S not constant is the "s·N" family mentioned in proof.md Section 5: there r is of order λ⁴ or smaller while T is of order λ².

## 5. Theorem A: nondegenerate bubble zero, no condition on q

Since deg n_j ≠ 0, n_j is onto, so there are points k*_j with m_j(k*_j) = 0 and f_j(k*_j) < 0 ("south pole points"). f_j → f ≥ 0 uniformly, so every limit point of k*_j lies in Z.

**Theorem A.** [PROVEN] Let h_j → f·ẑ be as in Sections 1 and 2. Assume, along the subsequence,

(a) k*_j → k₀ and Hess f(k₀) is positive definite;

(b) there are δ > 0 and W < ∞ with |w_j| ≤ W on T² \ B(k₀, δ) for all large j.

Then Hess f(k₀) = a·I and liminf T_j/r_j ≥ 1/(πa) ≥ 2/(πd²).

**Corollary A1.** [PROVEN] (b) holds if f_j ≥ 0 on T² \ B(k₀, δ) for large j, by (I1) with W = 1. The zero set of f outside B(k₀, δ) may then be arbitrary: further isolated zeros, degenerate zeros, curves.

**Corollary A2.** [PROVEN] If all zeros of f are nondegenerate (finitely many, any number), then (a) and (b) hold on a subsequence. So liminf T_j/r_j ≥ 1/(π·max_i a_i) ≥ 2/(πd²), where a_i runs over the Hessian eigenvalues of f at its zeros.

Compared with (H) this removes: the form (0,0,f) of the limit (Lemma A), uniqueness of the zero of f, and invertibility of Dq(k₀). What is kept is nondegeneracy of the Hessian at the bubble zero, plus (b).

Proof of Theorem A.

Step 1, normal form. As in proof.md Step 1: for small δ and large j, f_j has exactly one critical point k_j in B(k₀, δ), a nondegenerate minimum, k_j → k₀. ν_j = −f_j(k_j) ≥ −f_j(k*_j) > 0, ν_j → 0, λ_j = √ν_j. f_j(k_j + ζ) = −ν_j + Q_j(ζ)/2 + O(|ζ|³) uniformly in j, Q_j → Q₀ = Hess f(k₀). There is C₀ with {f_j < 0} ∩ B(k₀, δ) ⊂ B(k_j, C₀λ_j). So κ*_j = (k*_j − k_j)/λ_j is bounded.

Step 2, rescaling. ĥ_j(κ) = h_j(k_j + λ_jκ)/ν_j = (m̂_j, f̂_j), n̂_j = ĥ_j/|ĥ_j|. Then f̂_j → Q₀(κ)/2 − 1 in C¹ on compact sets. Taylor expansion of q_j at k*_j (where q_j vanishes) gives, with σ_j = ρ_j/λ_j,

m̂_j(κ) = Λ_j(κ − κ*_j) + ρ_j·B_j(κ − κ*_j) + O(ρ_jλ_j), Λ_j = σ_j·Dq_j(k*_j),

where Λ_j is a real 2×2 matrix (R² → C) and B_j are quadratic maps with bounded coefficients. So m̂_j = Λ_j(κ − κ*_j) + o(1) in C¹ on compact sets. Nothing is assumed about the size of Λ_j: Dq_j(k*_j) may be invertible with a singular value tending to zero. By conformal invariance the energy of n̂_j on any disc is at most E_j and its excess at most 4πT_j → 0. Pass to a subsequence with κ*_j → κ* and one of the following.

Case (i): Λ_j → 0. Then m̂_j → 0 uniformly on compact sets, so n̂_j → −ẑ inside the ellipse {Q₀ = 2} and +ẑ outside, locally uniformly away from the ellipse. Now repeat A3 in the κ plane with W a fixed disc meeting the ellipse, s replaced by Q₀/2 − 1, N₀ replaced by ẑ, and n_j replaced by n̂_j: the limit direction is sign(s)·ẑ, the convergence is uniform on W \ {|s| < η}, and the measure of {|s| < η} ∩ W tends to 0. The estimate of A3 gives ∫_W |∇n̂_j|² ≥ 4ϱ²(π − 0.4)²/|{|s| < η} ∩ W| for large j, which is unbounded as η → 0. (This is also proof.md Step 3.) Contradiction with the energy bound.

Case (ii): |Λ_j| → ∞. On a subsequence Λ_j/|Λ_j| → M with |M| = 1, and ĥ_j/|Λ_j| → (M(κ − κ*), 0) in C¹ on compact sets. If M is invertible, proof.md Step 4 applies and gives a contradiction. If M has rank 1, M(κ − κ*) = (v·(κ − κ*))·e₁ with v ∈ R² \ {0} and a fixed unit e₁ ∈ C. Then n̂_j → ±(e₁, 0) on the two sides of the line v·(κ − κ*) = 0, locally uniformly away from it. Repeat A3 as in case (i), now with s = v·(κ − κ*) and N₀ = (e₁, 0) on a disc W centred at κ*. Again the energy is unbounded. Contradiction.

Case (iii): Λ_j → Λ ≠ 0. Then ĥ_j → H = (Λ(κ − κ*), Q₀(κ)/2 − 1) in C¹ on compact sets, and n = H/|H| has zero excess on {H ≠ 0}.

If Λ has rank 1, H takes values in the plane spanned by (e₁,0) and ẑ, so n maps into a great circle. Then the area density of n vanishes and its excess density equals its energy density. So n is locally constant on {H ≠ 0}, which is the plane minus at most two points, hence connected. But n = +ẑ at the points of the line v·(κ − κ*) = 0 far from the origin, and n ≠ ±ẑ off that line. Contradiction.

If Λ is invertible, proof.md Step 5 applies word for word with σL replaced by Λ. It yields κ* = 0, Q₀(κ) = |Λκ|²/2, and Λ complex linear. Write Λκ = 2μκ. Then

H = B_μ, Q₀(κ) = 2|μ|²|κ|², so Hess f(k₀) = a·I with a = 2|μ|².

Only this last case survives. H has no zeros, so n̂_j → N_μ in C¹ on compact sets. This is (P1) with c_j = k_j and the scale λ_j.

Step 3, (P2). On B(k₀, δ) \ B(k_j, C₀λ_j) we have f_j ≥ 0, so |w_j| ≤ 1 by (I1). On T² \ B(k₀, δ), |w_j| ≤ W by (b). So n_j avoids a fixed cap around −ẑ outside B(k_j, C₀λ_j): (P2) holds with R₀ = C₀.

Step 4. Theorem C, Step 1 gives T_j ≥ (λ_j²/(2π|μ|²))(1 − o(1)) = (ν_j/(πa))(1 − o(1)). Also r_j ≤ |h_j(k_j)| = ν_j|ĥ_j(0)| = ν_j(1 + o(1)). So liminf T_j/r_j ≥ 1/(πa). Finally a ≤ d²/2 by Bernstein, exactly as in proof.md Step 9 (which uses only f ≥ 0, max f = 1 and a = ∂_x²f(k₀)). ∎

Two by-products of Step 2. First, k*_j = k_j + o(λ_j). Second, σ_j·∂_z q_j(k*_j) → 2μ, so ν_j = (ρ_j²|∂_z q_j(k*_j)|²/(2a))(1 + o(1)). If ∂_z q(k₀) = 0 this says ν_j = o(ρ_j²), and then T_j/r_j → ∞ by Lemma B. So a finite limit needs ∂_z q(k₀) ≠ 0 after all, but this is now a conclusion. (For this remark work in the gauge of Section 3. The rotations R_j → 1 do not affect hypotheses (a) and (b), up to the value of W.)

Proof of Corollary A2.

**Lemma A3.** [PROVEN] Let k₁ be a nondegenerate zero of f. On any subsequence one of the following holds. (α) There is δ > 0 with sup over B(k₁, δ) of |w_j| bounded in j. (β) On a further subsequence n_j(k¹_j + λ¹_jκ) → N_{μ₁}(κ) in C¹ on compact sets, where k¹_j is the minimum point of f_j near k₁ and λ¹_j = |f_j(k¹_j)|^{1/2}.

Proof. If (α) fails there are y_j → k₁ with |w_j(y_j)| → ∞. By (I1), f_j(y_j) < 0 and ρ_j|q_j(y_j)|/|f_j(y_j)| → 0. Repeat Steps 1 and 2 with y_j in place of k*_j and κ^y_j = (y_j − k¹_j)/λ¹_j, which is bounded. The only change is that m̂_j(κ^y_j) = ε_j with |ε_j| = ρ_j|q_j(y_j)|/ν¹_j ≤ ρ_j|q_j(y_j)|/|f_j(y_j)| → 0 instead of 0, so that m̂_j = ε_j + Λ_j(κ − κ^y_j) + o(1) with Λ_j = σ_j·Dq_j(y_j). Cases (i), (ii), (iii) go through unchanged, and the surviving case is (β). ∎

Now let all zeros of f be nondegenerate. They are isolated, so finitely many. A subsequence of k*_j converges to one of them, k₀, so (a) holds and Step 2 gives a bubble at k₀. Suppose (β) held at another zero k₁. For every R the energy of n_j on B(k_j, Rλ_j) tends to the energy of N_μ on the disc of radius R, and likewise at k₁, and these discs are disjoint for large j. The energy of N_μ on the disc of radius R tends to 4π as R → ∞. So liminf E_j ≥ 8π, contradicting E_j → 4π. Hence (α) holds at every zero other than k₀. Away from Z, w_j → 0 uniformly. Together this is (b). ∎

## 6. Proposition D: a second pole costs infinitely much

**Proposition D.** [PROVEN] In the situation of Theorem A let k₁ ≠ k₀ be a nondegenerate zero of f (then (α) of Lemma A3 holds at k₁). If q(k₁) ≠ 0 or Dq(k₁) ≠ 0, then T_j/ρ_j² → ∞ and T_j/r_j → ∞.

Proof. Write ζ = k − k₁, Q₁ = Hess f(k₁), L₁ = Dq(k₁), u = q/f.

Case 1, q(k₁) ≠ 0. ∂_z u = (f∂_z q − q∂_z f)/f² with |∂_z f| = |∇f|/2 ≥ c|ζ| and f ≤ C|ζ|², so |∂_z u| ≥ c'|ζ|⁻³ near k₁ and J(q,f) = ∞. Lemma B (first inequality, valid in any frame) gives T_j/ρ_j² → ∞.

Case 2, q(k₁) = 0 and L₁ ≠ 0. Then u = u₀ + O(1) and ∂_z u = ∂_z u₀ + O(|ζ|⁻¹), where u₀ = 2L₁ζ/Q₁(ζ) is homogeneous of degree −1. If ∂_z u₀ is not identically zero it is homogeneous of degree −2, not square integrable at 0, so J(q,f) = ∞ and again T_j/ρ_j² → ∞. If ∂_z u₀ = 0, then u₀ is antiholomorphic and homogeneous of degree −1, so u₀ = c₁/ζ̄ with c₁ ≠ 0. (This is the case L₁ complex linear and Q₁ isotropic.) Then ∮_{|ζ|=δ} u dz̄ = −2πi·c₁ + O(δ). By (α), |w_j| ≤ W on B(k₁, δ₁). For δ ≤ δ₁ apply (I2) and (I3) on B(k₁, δ). On the circle w_j/ρ_j → u/2 uniformly, so

liminf T_j/ρ_j² ≥ (2/π)·(1/16)|∮_{|ζ|=δ} u dz̄|² / (πδ²(1 + W²)²) = (2π|c₁| − O(δ))² / (8π²δ²(1 + W²)²).

The right side tends to infinity as δ → 0.

In both cases T_j/ρ_j² → ∞. By the by-product of Theorem A, r_j ≤ ν_j(1 + o(1)) = O(ρ_j²). So T_j/r_j → ∞. ∎

Consequence for the cancellation worry (proof.md Section 5 item 4, README "iki sıfır varsa kalıntılar birbirini götürebilir"). Take f with two nondegenerate isotropic zeros and q conformal at both with opposite residues. For the pair (q,f) the Stokes sum over both poles vanishes, the estimate J ≥ ℓ²/a² fails, and J(q,f) is finite. But J(q,f)/2π is then not the limit of T_j/ρ_j². The true limit is +∞ by Proposition D, because the excess concentrates at the second zero at a scale the reduced integral does not see. Theorem A never uses the residue at the second zero: its Stokes boundary is the bubble circle only.

How the reduced functional sees this. [SKETCH, leading order only, with a numerical check in Section 8] Lift the second zero by c: near k₁, f_c = c + a₁|ζ|²/2 and q = αζ. Then q/f_c has no pole, ∂_z(q/f_c) = αc/(c + a₁|ζ|²/2)², and its square integrates to 2π|α|²/(3a₁c). So J(q, f_c) grows like 2π|α|²/(3a₁c) as c → 0, although J(q, f₀) is finite. J is lower semicontinuous but not continuous at this boundary. In a minimisation of the reduced functional, a pair approaching a second zero of p is therefore pushed to have q and Dq vanish there. The stored range 2 optimum does exactly that (Section 7).

## 7. What remains open

The statement "liminf T/r ≥ 2/(πd²) along every sequence with r → 0" is now reduced to the following. [OPEN]

(O1) Does (P1) hold for every sequence with T_j ≤ C r_j? Theorem A proves it when a south pole point converges to a nondegenerate zero of f. It is unproven when the south pole points converge to a degenerate zero of f or to a point on a zero curve. What would have to be excluded: a bubble whose value at infinity differs from ẑ and is joined to the background by a long neck, or concentration at several scales at once.

(O2) Does (P2) hold? Theorem A proves it when the rest of Z consists of nondegenerate zeros, or when f_j ≥ 0 there. It is unproven when f_j becomes negative near a degenerate part of Z away from the bubble. A map can reach from ẑ to −ẑ on a thin region with arbitrarily small energy and excess (logarithmic cut-off), so no soft argument excludes this. The exclusion would have to use that h_j is a polynomial of bounded degree. Note that (P2) only fails if the image of the outer region becomes dense in the whole sphere.

If (O1) and (O2) are answered yes, Theorem C and Corollary C3 give the full statement for all d, with T/r → ∞ in every degenerate case.

A route I did not complete. [SKETCH] Lemma C1 works at any centre and any scale, so every blow-up limit of h_j is a polynomial map G. Its direction G/|G| has zero excess and finite energy, so as in Lemma A it is S·g with g/|g| constant or a degree one bubble. An induction over scales, using that the degree of S drops when one zooms into a zero of S, might prove (O1) and (O2). I have not written this and I do not know whether it closes.

I did not use the quantitative rigidity theorems for degree one maps (closeness to the Belavin Polyakov family in terms of the excess). They are stated for the plane or the sphere, I have not checked a torus version, and I am not citing them from memory as a proof of (P1).

Range 1 is not closed. The admissible limits f in range 1 include, besides those with nondegenerate zeros:

1. f = (1 − cos kx)/2, zero circle kx = 0.
2. f = (1 − cos kx)(1 − cos ky)/4, two zero circles (the example in proof.md Section 5).
3. f_ε = [(1 − cos kx)(1 − cos ky)/4 + ε(1 − cos(kx − ky))]/max, ε > 0. Both terms are nonnegative and vanish together only at k = 0, so the zero is isolated. Its Hessian is proportional to [[1, −1], [−1, 1]], rank 1.

For sequences converging to these, with the bubble on the degenerate set, Corollary C3 says: if (P1) and (P2) hold then T/r → ∞ (in range 1 S is constant, and then the Hessian at the bubble point would have to be isotropic, which it is not for 1 and 3, and is zero at the crossing point and rank 1 elsewhere for 2). So a finite limit at these f requires a failure of (P1) or (P2). I could neither prove nor refute such a failure.

The range 2 optimum. [NUMERICAL, `gen_inspect_d2.py` on the stored `out_kappa_general_d2.npy`] The second near zero of p is not an isolated point. p is below 10⁻² max p on 9.4 percent of the torus and below 10⁻³ max p on 2.6 percent. Along the whole line ky = π, p/max p stays below 5·10⁻⁴. Along kx = π it is at the 10⁻² level (maximum 0.010). On both lines |q|/(p/max p) stays between about 2.0 and 2.2, so q becomes small together with p, and |Dq| is of order 10⁻⁴ to 10⁻³ at the grid minima. At k = 0 the Hessian of p is the identity. So the pair is close to a limit with a zero circle ky = π on which q vanishes with q/f bounded, and a nondegenerate isotropic bubble zero. A limit of this type is covered by Theorem A with Corollary A1 for every sequence whose third component stays nonnegative away from k = 0, in particular for h_j = (ρ_j q_j, p_j − μ_j) with p_j ≥ μ_j outside a disc around 0. So the bound 2/(4π) = 0.15915 holds for these sequences, and the item "Teorem 2 erim 2 optimumunu kapsamıyor" in proof.md Section 4 is settled for them. Not covered: sequences whose third component becomes negative near the zero circle; that is (O2).

The stored value 0.16085 is a grid artifact. [NUMERICAL] Recomputing max(p)·J/π for the stored pair on finer midpoint grids gives 0.16119 (L = 192), 0.16085 (L = 256, the grid of the optimiser, same as the README), 0.17870 (L = 512), 0.18181 (L = 1024), 0.18261 (L = 2048). The share of J coming from the strip |ky − π| < 0.15 grows from 4.5 percent to 14.5 percent. So the optimiser moved p towards a zero line where the integrand of J is not resolved at L = 256, in line with the discontinuity described in Section 6. The converged value for this pair is about 0.183. This concerns the README table entry "0.1592 ile 0.1609" for the reduced problem. It does not concern proof.md, and I did not recheck the direct range 2 curve of `twoband.py`.

An explicit range 2 family with a zero curve in the limit. h = (S + ε)·g with S = cos²(kx/2)cos²(ky/2), ε = ρ², and g = (ρq_b, p − ρ²/2) the range 1 family of proof.md Theorem 1. The limit of h/max|h| is proportional to S·p, which vanishes on the circles kx = π and ky = π and has a nondegenerate zero at 0. n is the same as for g, so T is the same and the degree is 1. The third component (S + ε)(p − ρ²/2) is nonnegative outside a small disc around 0, so Corollary A1 applies. [PROVEN] The gap: |h| = (S + ε)|g|. At k = 0 it equals (1 + ε)ρ²/2. Near 0, S ≥ 1 − |k|²/2 and |g| ≥ (|k|²/2 + ρ²/2)(1 − C|k|²), so the product is not smaller. Away from 0, |g| ≥ p/2 for small ρ and (S + ε)p ≥ ε·p + S·p, where S·p = 2S(1 − S) is small only near S = 0, and there p is close to 2 and ε·p is close to 2ρ². So min|h| = (1 + ε)ρ²/2 for small ρ. [SKETCH, confirmed numerically in Section 8 B] max|h| → max 2S(1 − S) = 1/2. Hence T/r → (31/48)/4 = 31/192 = 0.16146, which is 1.0145 times the bound. With Theorem 1 this gives limsup T*(r)/r ≤ 31/192 in range 2, an upper bound that does not depend on the optimiser.

## 8. Numerical checks

All on CPU. `gen_twozero.py` runs in about 15 seconds, `gen_inspect_d2.py` in about a minute, `gen_search.py` in about 6 minutes. The grid convergence numbers for the stored range 2 pair in Section 7 are printed by `gen_inspect_d2.py` as well.

A. Two nondegenerate zeros with cancelling residues, range 1 (`gen_twozero.py`, part A). f = (1 − cos kx cos ky)/2 has zeros at (0,0) and (π,π), both with Hessian (1/2)·I. q = sin kx + i sin ky has ∂_z q = +1 and −1 there, so the residues of q/f are +4 and −4. Sequence h = (ρq, f − μ + c·g), g = (2 − cos kx − cos ky)/4, μ = ρ²/(1 + c/2). Prediction from Section 6: T/ρ² ≈ 1/(3a₁c') with a₁ = 1/2 − c/4, c' = c − μ, as c → 0.

| ρ | c | T/ρ² | 1/(3a₁c') | T/r |
|---|---|---|---|---|
| 0.05 | 0.40 | 1.826 | 2.094 | 2.63 |
| 0.05 | 0.20 | 3.633 | 3.746 | 4.39 |
| 0.05 | 0.10 | 7.120 | 7.189 | 7.83 |
| 0.05 | 0.05 | 14.03 | 14.38 | 14.70 |
| 0.025 | 0.10 | 7.093 | 7.060 | 7.82 |
| 0.025 | 0.05 | 13.89 | 13.84 | 14.58 |

T/ρ² doubles when c is halved and agrees with the prediction to within 3 percent at the smallest ρ and c. T/r is far above 2/π = 0.6366 and grows without bound as c → 0. |deg| = 1 in every row. So this configuration is not a counterexample; it is as far from one as possible.

B. Range 2 product family (`gen_twozero.py`, part B). T/r = 0.16646, 0.16243, 0.16162 for ρ = 0.2, 0.1, 0.05, approaching 31/192 = 0.16146 from above. Bound: 0.15915.

C. Search aimed at the open cases, range 1 (`gen_search.py`, grid 96, checked on grid 192 with the true minimum and maximum of |h|). Starts whose third component is close to the degenerate limits 1 and 3 of Section 7 and to the two zero configuration of part A were given to the constrained optimiser of `twoband.py` at fixed r₀. Baseline is the explicit family of proof.md optimised at the same r₀.

| r₀ | start | end state | T/r at end |
|---|---|---|---|
| 0.04 | baseline | r = 0.0329 | 0.6113 |
| 0.04 | zero circle, ε = 0.2 | same point as baseline | 0.6113 |
| 0.04 | rank 1 zero, ε = 0.05 | same point as baseline | 0.6113 |
| 0.04 | two zeros, c = 0.1 | same point as baseline | 0.6113 |
| 0.04 | rank 1 zero, ε = 0.2 | other local minimum | 1.446 |
| 0.04 | zero circle, ε = 0.05 | other local minimum | 126.7 |
| 0.02 | baseline | r = 0.0161 | 0.6277 |
| 0.02 | two zeros, c = 0.3 and 0.1 | same point as baseline | 0.6277 |
| 0.02 | rank 1 zero, ε = 0.2 | other local minimum | 1.102 |

Four further runs left the degree 1 sector and are invalid. No start ended below the baseline. The baseline values 0.6113 and 0.6277 are below 2/π, as is every finite r value in the README table; that is not a violation, since the bound concerns the limit r → 0 and the baseline rises to 31/48 there. This search is small and local. It is evidence of absence only in the weak sense that the obvious degenerate starts do not lead anywhere new.

## 9. Audit of proof.md

I found no error in Theorem 1 or Theorem 2. Checked line by line:

1. (Ö1), (Ö2) and the identity 1 + |w|² = 2|h|/D (lines 11 to 15).
2. Theorem 1, Step 1 (line 33): |h|² − μ² = ρ²(|q|² − p) + p², the sign near k = 0, min|h| = ρ²/2, max|h| = 2 + O(ρ²). Step 2 (line 35). Step 3 (lines 39 to 45): I rederived item 3 in the equivalent form |h|N = (D/2)(D∂_z q − 2q∂_z f) − (ρ²/2)q²·conj(∂_z̄ q) and checked the cancellation of the μ|z|² terms and the bound O(H₀²|z|²). Step 4 and the limit 2J/π = 31/48 (lines 47 to 49). I did not rerun `exact_J.py`.
3. Theorem 2, Steps 1 to 9 (lines 63 to 97): the rescaling, both energy contradictions, the algebra of Step 5 (|H| is a quadratic polynomial, l = 0, κ* = 0, c = 1, Q = (σ²/2)|Lκ|²), the residue |c₀| = 2ℓ/a, the Stokes and Cauchy Schwarz constants, and Bernstein a ≤ d²/2. The chain liminf T/r ≥ aJ/(πℓ²) ≥ 1/(πa) is correct.

Remarks, none of them an error:

1. Line 77 displays the zero excess identity with the roles of x and y exchanged relative to the equation quoted in line 75. The two are the two components of the same condition, so nothing changes.
2. Step 3 (line 71) is used in proof.md only with L invertible, but it needs only m̂_j → 0 uniformly on compact sets. Theorem A above uses it in that generality.
3. Step 8 as written proves J(q,f) ≥ ℓ²/a² only for f with one zero, as line 113 says. Proposition D shows that the case excluded there never gives a finite limit, and Theorem A avoids the issue by integrating over the actual map.
4. proof.md Section 5 item 1 expects "T/r larger, mostly infinite" outside (H) and sketches the s·N classification with a fourth derivative Bernstein step. Lemma C2 and Step 4 of Theorem C are a written version of that sketch, conditional on (P1) and (P2).

## 10. Files

1. `proof_general.md`: this file.
2. `gen_twozero.py`: checks A and B of Section 8.
3. `gen_inspect_d2.py`: structure of the stored range 2 optimum.
4. `gen_search.py`: search C of Section 8.

No existing file was modified.
