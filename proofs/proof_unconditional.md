# The lower bound 2/(πd²) without any nondegeneracy hypothesis

Date: 2026-11-27. Companion to [proof.md](proof.md) and [proof_general.md](proof_general.md). Nothing here was read by an independent expert.

Labels on every claim. [NEW, PROVEN]: every step is written out below and was checked line by line; the statement is not in the two earlier files. [INHERITED]: proved in proof_general.md, rechecked here, not new. [CITED]: a classical theorem, quoted and not reproved. [NUMERICAL]: computed, not proven.

## 0. Result in short

1. **Theorem U** [NEW, PROVEN, uses the INHERITED and CITED items listed in Section 7]. For every d ≥ 1 and every sequence of real trigonometric polynomial maps h_j: T² → R³ \ {0} of degree at most d with |deg n_j| = 1 and r_j → 0,

   liminf T_j / r_j ≥ 2/(πd²).

   No hypothesis on the limit field or on its zero set. Consequently liminf_{r→0} T*_d(r)/r ≥ 2/(πd²), and with Theorem 3 of proof.md, 2/(πd²) ≤ liminf ≤ limsup ≤ 31/(48d²) for every d.
2. **Refinement** [NEW, PROVEN]. Along any subsequence with T_j/r_j bounded, a Belavin Polyakov bubble forms at a point k₀ with f(k₀) = 0 and Hess f(k₀) = a·I, a > 0, and liminf T_j/r_j ≥ 1/(πa) ≥ 2/(πd²). If the bubble point is a degenerate zero of f (zero curve, rank 1 Hessian, higher order zero), then T_j/r_j → ∞. The zero set of f away from the bubble point is unrestricted.
3. Items (O1) and (O2) of proof_general.md Section 7 are settled. (O1), existence of a bubble, is Proposition 4. (O2), the image of the rest of the torus, is no longer needed: Lemma 5 shows that whatever the map does there costs nothing at the order that matters.
4. The three new steps are: a degree descent over scales that finds the bubble (Section 4); an area argument for the parts of the torus that re-enter a cap of the sphere with degree zero (Lemma 5); a generic choice of the pole that avoids the zeros of the scalar factor S and handles a bubble whose value at infinity is not the background direction (Section 5, Steps 2 and 3).
5. **Scope.** h is a trigonometric polynomial with harmonics |rx|, |ry| ≤ d, T = (1/8π)∫|∇n|² − 1 with n = h/|h|, r = min|h|/max|h|. This is the model of proof.md Sections 0 to 4b up to Theorem 3 (orbitals at the same position). The shifted orbital variant in the last paragraph of proof.md Section 4b uses a different functional and reaches values near 2·10⁻⁴; that is not a counterexample, it is outside the statement.
6. Still open: the exact value of the limit between 2/(πd²) and 31/(48d²) (ratio 1.0145), and whether the limit exists. Section 8.
7. No counterexample was found. The stored optimiser curves stay above the bound as r decreases (Section 9) [NUMERICAL].

## 1. Setup and conventions

(S1) Sequence. h_j as in Theorem U, scaled so that max|h_j| = 1; then r_j = min|h_j| → 0. Let L = liminf T_j/r_j. If L = ∞ there is nothing to prove. Otherwise pass to a subsequence along which T_j/r_j → L. Then T_j ≤ C·r_j, so T_j → 0 and E_j = (1/2)∫|∇n_j|² = 4π(1 + T_j) → 4π. All statements below are along subsequences of this one, and T_j/r_j → L along each of them. Only finitely many further subsequences are taken. Sections 2 to 4 and Steps 1 to 3 of Section 5 use only T_j → 0 and r_j → 0, not the convergence of T_j/r_j.

(S2) Densities. For a smooth map n to the sphere with stereographic coordinate w = (n₁ + i n₂)/(1 + n₃) and z = kx + i ky,

(1/2)|∇n|² = J + 4π·e, J = 4(|∂_z̄ w|² − |∂_z w|²)/(1 + |w|²)², e = (2/π)|∂_z w|²/(1 + |w|²)².

J is the pulled back area density with the orientation in which antiholomorphic w counts positively. ∫_{T²} J = ±4π·deg n. As in proof.md (Ö1), replace h_j(kx, ky) by h_j(kx, −ky) for those j where the sign is negative. Then for all j

∫ J_j = 4π, T_j = ∫ e_j, e_j ≥ 0.

Both J and e are unchanged when n is replaced by Rn for a rotation R (rotations act on w by Möbius maps (αw + β)/(−β̄w + ᾱ), which are holomorphic isometries of the metric 4|dw|²/(1 + |w|²)²). The inversion v = 1/w is the coordinate of a rotated frame, so the same formulas hold with v in place of w, and they define J and e smoothly where n = −ẑ. Consequences used below:

1. For a regular value q of n_j, the number of preimages counted with the sign of J is +1.
2. A map with e = 0 has J = (1/2)|∇n|² ≥ 0 and its coordinate is antiholomorphic in z.
3. J·d²k and e·d²k are invariant under k ↦ c + λk.

(S3) Limit. [INHERITED: Lemma A of proof_general.md.] A subsequence of h_j converges in every C^k norm to h_∞ = f·e_∞ with a unit vector e_∞ and a real trigonometric polynomial f of degree at most d, f ≥ 0, max f = 1, min f = 0. In particular n_j → e_∞ at every point with f > 0, hence almost everywhere. I rechecked steps A1 to A6 of that proof. It uses two cited facts: unique factorisation in the ring of convergent real power series in two variables, and the removable singularity statement (C2) below.

(S4) Blow-up. For points c_j ∈ R² and scales λ_j ∈ (0, 1] put

M_j = sup_{|κ|≤1} |h_j(c_j + λ_jκ)|, g_j(κ) = h_j(c_j + λ_jκ)/M_j, n̂_j(κ) = n_j(c_j + λ_jκ) = g_j(κ)/|g_j(κ)|.

If g_j → G in C^∞ on compact sets I call G the blow-up limit at (c_j, λ_j). A blow-up of a blow-up is a blow-up: g_j(κ_j + τ_jξ)/sup_{|ξ|≤1}|g_j(κ_j + τ_j·)| is the function g_j of the pair (c_j + λ_jκ_j, λ_jτ_j).

(S5) Belavin Polyakov map. [INHERITED notation.] For μ ∈ C \ {0}: B_μ(κ) = (2μκ, |μκ|² − 1), N_μ = B_μ/|B_μ|, |B_μ| = 1 + |μκ|². Its coordinate is w = 1/(μ̄κ̄), N_μ(0) = −ẑ, N_μ(∞) = ẑ, and N_μ is a diffeomorphism of R² onto S² \ {ẑ}.

(S6) Cited facts.

(C1) Two polynomials in R[x, y] without common factor have finitely many common zeros in R². [CITED, for example Fulton, Algebraic Curves, Section 1.6.]

(C2) A holomorphic map from a punctured disc to the Riemann sphere with finite spherical area (counted with multiplicity) extends holomorphically over the puncture. [CITED: otherwise, by the great Picard theorem, all values with at most two exceptions are taken infinitely often and the area is infinite.]

(C3) Bernstein: a real trigonometric polynomial g of degree at most d in one variable satisfies max|g′| ≤ d·max|g|.

(C4) Sard's theorem, the area formula ∫_X det Dv d²k = ∫ deg(v, X, y) dy for a smooth map v of a compact surface with boundary into R², and Stokes' theorem.

## 2. Lemma 1: blow-up limits are polynomials whose top part is a Taylor form

For a real analytic G ≢ 0 and a point κ₀ let ord_{κ₀}G be the smallest m such that some derivative ∂^αG(κ₀) with |α| = m is nonzero, and G_{(m)}(ξ) = Σ_{|α|=m} ∂^αG(κ₀) ξ^α/α! the Taylor form of that order.

**Lemma 1.** [NEW, PROVEN] Let g_j: R² → R³ be smooth, g_j → G in C^∞ on compact sets, κ_j → κ₀, τ_j → 0, τ_j > 0, and m = ord_{κ₀}G < ∞. Put P_j(ξ) = g_j(κ_j + τ_jξ) and M′_j = sup_{|ξ|≤1}|P_j(ξ)|. Then:

1. M′_j ≥ c·τ_j^m for large j, with c > 0.
2. A subsequence of P_j/M′_j converges in C^∞ on compact sets to a polynomial map G′: R² → R³ of total degree at most m with sup_{|ξ|≤1}|G′| = 1.
3. Along that subsequence c′ = lim τ_j^m/M′_j exists in [0, ∞), and the homogeneous part of G′ of degree m equals c′·G_{(m)}.

Proof. Taylor's formula at κ_j: P_j = Π_j + R_j with Π_j(ξ) = Σ_{|α|≤m} a_{j,α} τ_j^{|α|} ξ^α, a_{j,α} = ∂^αg_j(κ_j)/α!. The derivatives of g_j up to any fixed order are bounded on a fixed neighbourhood of κ₀ uniformly in j, so for every ϱ and k the C^k norm of R_j on |ξ| ≤ ϱ is at most C_{k,ϱ}·τ_j^{m+1}. On the finite dimensional space of R³ valued polynomials of degree at most m the sup norm on the unit disc and the largest coefficient norm are equivalent. Choose α* with |α*| = m and ∂^{α*}G(κ₀) ≠ 0. Then a_{j,α*} → ∂^{α*}G(κ₀)/α*! ≠ 0, so sup_{|ξ|≤1}|Π_j| ≥ c₁τ_j^m and M′_j ≥ c₁τ_j^m − Cτ_j^{m+1}. This is item 1. Now P_j/M′_j = Π_j/M′_j + O(τ_j) in every C^k on compact sets, and Π_j/M′_j is bounded in the finite dimensional space (its sup on the unit disc is at most 1 + O(τ_j)). A subsequence converges; the limit is a polynomial of degree at most m with sup norm 1 on the unit disc. Its coefficients of degree m are lim a_{j,α}τ_j^m/M′_j = (∂^αG(κ₀)/α!)·lim τ_j^m/M′_j, and τ_j^m/M′_j ≤ 2/c₁ is bounded. ∎

Remark. With g_j = h_j, G = h_∞ and τ_j = λ_j → 0 this shows that every blow-up limit at scales λ_j → 0 is a polynomial map, of degree at most ord_{k₀}f where k₀ = lim c_j. This replaces Lemma C1 of proof_general.md in what follows.

## 3. Lemmas 2 and 3: a blow-up limit is a constant direction or one bubble

**Lemma 2 (sign).** [INHERITED: step A3 of proof_general.md, restated because it is applied at every scale.] Let W ⊂ R² be an open disc, s: W̄ → R and g: W̄ → R³ continuous, g ≠ 0 on W̄, the angle between g/|g| and a fixed unit vector N₀ less than 0.1 on W̄, and {s = 0} of measure zero. Let n̂_j: W → S² be smooth with sup_j ∫_W |∇n̂_j|² < ∞ and n̂_j → sign(s)·g/|g| uniformly on {|s| ≥ η} for every η > 0. Then s does not take both signs in W.

Proof. Suppose s > 0 on a disc D(a, ϱ) ⊂ W and s < 0 on D(b, ϱ) ⊂ W. Let v = b − a, Σ the diameter of D(a, ϱ) perpendicular to v, γ_x(t) = x + tv for x ∈ Σ. For η below the minimum of |s| on the two discs let Z_η = {|s| < η}. For j ≥ j(η) the angle between n̂_j and sign(s)·N₀ is below 0.2 on W \ Z_η. On each segment γ_x there is a piece inside Z_η, of length ℓ_x, between a last point with s ≥ η and a first later point with s ≤ −η, across which n̂_j turns by at least π − 0.4. Cauchy Schwarz on the piece gives ∫|∂_t n̂_j|² ≥ (π − 0.4)²/ℓ_x. Integrating over x ∈ Σ, with ∫_Σ dx/ℓ_x ≥ (2ϱ)²/∫_Σ ℓ_x dx and ∫_Σ ℓ_x dx ≤ |Z_η|, gives ∫_W |∇n̂_j|² ≥ 4ϱ²(π − 0.4)²/|Z_η| for j ≥ j(η). As η → 0, |Z_η| → 0. Contradiction. ∎

**Lemma 3 (structure).** [NEW as a statement at arbitrary centre and scale, PROVEN; the method is that of Lemma A and Lemma C2 of proof_general.md.] Let c_j ∈ R², λ_j → 0, and let G be a blow-up limit at (c_j, λ_j) (a polynomial map by Lemma 1, G ≢ 0). Then exactly one of the following holds.

(i) G = S·e with a unit vector e and a real polynomial S ≥ 0.

(ii) There are a rotation R, a point κ₁ ∈ R², μ ≠ 0 and a real polynomial S ≥ 0, S ≢ 0, with R·G(κ₁ + κ) = S(κ)·B_μ(κ) for all κ.

Proof.

Step a, factorisation. R[x, y] is a unique factorisation domain. Let S₀ be the greatest common divisor of the three components of G and G = S₀·g. The components of g have no common factor. The set F = {g = 0} is finite: if it were infinite, take a component g_a ≢ 0; infinitely many points of F lie on the zero set of one irreducible factor p of g_a; by (C1) p divides every component of g, a contradiction.

Step b, energy and excess. Let U = {G ≠ 0}, open and of full measure. On a compact K ⊂ U, g_j → G in C¹ and |G| is bounded below, so n̂_j → G/|G| in C¹(K). Since λ_j → 0, the map κ ↦ c_j + λ_jκ is injective modulo 2π on K for large j, so by (S2) item 3 the energy of n̂_j on K is at most E_j and its excess ∫_K ê_j is at most T_j. Hence G/|G| has excess density zero on U and energy at most 4π on U. The same bound shows sup_j ∫_K |∇n̂_j|² < ∞ for every compact K ⊂ R².

Step c, sign of S₀. Let x ∈ R² \ F. If S₀(x) ≠ 0, S₀ has one sign near x. If S₀(x) = 0, Lemma 2 applies on a small disc W around x (with s = S₀, g = g, n̂_j as above: on {|S₀| ≥ η} ∩ W̄ we have |G| ≥ η·min|g| > 0, so the directions converge uniformly to sign(S₀)·g/|g|). So every point of R² \ F has a neighbourhood on which S₀ ≥ 0 or S₀ ≤ 0. The two sets of such points are open, cover R² \ F, and are disjoint because S₀ vanishes on no open set. R² \ F is connected. So S₀ has one sign; replacing (S₀, g) by (−S₀, −g) if necessary, S₀ ≥ 0.

Step d, the direction is antiholomorphic. N = g/|g| is real analytic on R² \ F and equals G/|G| on U. By Step b and continuity it has excess density zero on R² \ F and energy at most 4π. By (S2) item 2 the conjugate φ of its stereographic coordinate is a holomorphic map R² \ F → Ĉ (use the coordinate v where N = −ẑ), with spherical area ∫J = ∫(1/2)|∇N|² ≤ 4π.

Step e, removable singularities. By (C2), φ extends holomorphically over each point of F and over ∞. So φ is a rational function, and its area is 4π·deg φ ≤ 4π. Hence deg φ is 0 or 1.

Step f. If deg φ = 0, N is a constant e, g = (g·e)·e with g·e = |g| > 0 off F, and G = S·e with S = S₀·(g·e) ≥ 0. This is (i). If deg φ = 1, N extends to a diffeomorphism of R² ∪ {∞} onto S². Let e′ = N(∞) and R a rotation with Re′ = ẑ. The coordinate of RN is an antiholomorphic Möbius function of κ that vanishes at ∞, so it equals a/(κ̄ − κ̄₁) with a ≠ 0. With μ = 1/ā, RN(κ₁ + κ) = N_μ(κ). Then Lemma C2 of proof_general.md [INHERITED; its proof uses only that the map is a polynomial whose direction is N_μ on a dense open set] gives R·G(κ₁ + κ) = S·B_μ with a polynomial S ≥ 0. This is (ii). The two cases exclude each other. ∎

In case (i), n̂_j → e locally uniformly on {S > 0}, hence almost everywhere. In case (ii), n̂_j → N = R⁻¹N_μ(· − κ₁) in C¹ on compact subsets of {S(· − κ₁) > 0}.

## 4. Proposition 4: a bubble exists

**Proposition 4.** [NEW, PROVEN] Let h_j be as in (S1), (S3), and let k*_j ∈ [−π, π]² be any points with n_j(k*_j) = e₁ for a fixed unit vector e₁ ≠ e_∞ (they exist because n_j is onto; for example e₁ = −e_∞). Then there are a subsequence and scales λ_j → 0 such that the blow-up limit at (k*_j, λ_j) exists and is of type (ii) in Lemma 3.

Proof. A finite descent. Pass to a subsequence with k*_j → k₀.

Stage i ≥ 0 consists of: a subsequence; scales λ^i_j ∈ (0, 1]; the functions g^i_j(κ) = h_j(k*_j + λ^i_jκ)/M^i_j with g^i_j → G^i in C^∞ on compact sets; and G^i = S^i·e^i with S^i ≥ 0 real analytic, S^i ≢ 0, e^i a unit vector, e^i ≠ e₁. Write n̂^i_j = g^i_j/|g^i_j|, so n̂^i_j(0) = e₁ for all j and n̂^i_j → e^i almost everywhere.

Stage 0 is λ⁰_j = 1, G⁰(κ) = f(k₀ + κ)·e_∞/M⁰ with M⁰ = sup_{|κ|≤1} f(k₀ + κ) > 0, e⁰ = e_∞. It has the required form by (S3).

Property of every stage: S^i(0) = 0. Indeed g^i_j(0) = (|h_j(k*_j)|/M^i_j)·e₁ converges to S^i(0)·e^i. If S^i(0) > 0 this forces e^i = e₁. So d_i = ord₀G^i ≥ 1, and d_i is finite because S^i ≢ 0.

Step from stage i. Let a_i = |e₁ − e^i|²/4 ∈ (0, 1] and, for τ ∈ (0, 1],

ψ_j(τ) = (1/(πτ²)) ∫_{|κ|<τ} |n̂^i_j(κ) − e^i|² d²κ.

ψ_j is continuous on (0, 1] and ψ_j(τ) → |e₁ − e^i|² = 4a_i as τ → 0. For every δ > 0, sup_{δ≤τ≤1} ψ_j(τ) ≤ (1/(πδ²))∫_{|κ|<1}|n̂^i_j − e^i|² → 0 by dominated convergence. So for large j the number τ_j = max{τ ∈ (0, 1]: ψ_j(τ) ≥ a_i} exists, ψ_j(τ_j) = a_i, and τ_j → 0.

Apply Lemma 1 with g_j = g^i_j, G = G^i, κ_j = κ₀ = 0, m = d_i. On a subsequence g^i_j(τ_jξ)/M′_j → G′, a polynomial map of degree at most d_i whose part of degree d_i is c′·S^i_{(d_i)}(ξ)·e^i, where S^i_{(d_i)} ≢ 0 is the Taylor form of S^i at 0. By (S4), G′ is the blow-up limit at (k*_j, λ^i_jτ_j), and λ^i_jτ_j → 0. By Lemma 3, G′ is of type (i) or (ii).

If G′ is of type (ii), stop: the proposition holds with λ_j = λ^i_jτ_j.

If G′ is of type (i), G′ = S′·e′ with S′ ≥ 0, and n̂^i_j(τ_jξ) → e′ for almost every ξ. Then

a_i = ψ_j(τ_j) = (1/π)∫_{|ξ|<1} |n̂^i_j(τ_jξ) − e^i|² d²ξ → |e′ − e^i|².

So |e′ − e^i|² = a_i. Since 0 < a_i ≤ 1 < 4, e′ ≠ ±e^i. Since |e₁ − e^i|² = 4a_i ≠ a_i, e′ ≠ e₁. Every homogeneous part of G′ = S′·e′ is a scalar polynomial times e′. The part of degree d_i is c′·S^i_{(d_i)}·e^i. As e′ ≠ ±e^i and S^i_{(d_i)} ≢ 0, this forces c′ = 0. So deg G′ ≤ d_i − 1. Now (λ^i_jτ_j, G′, S′, e′) is stage i + 1, and by the property above 1 ≤ d_{i+1} = ord₀G′ ≤ deg G′ ≤ d_i − 1.

Termination. The integers d₀ > d₁ > … are all at least 1 and d₀ = ord_{k₀}f < ∞. So the descent cannot continue for more than d₀ steps. A step can end only in a new stage or in type (ii). Hence type (ii) occurs after at most d₀ steps. ∎

Remarks. (1) The only place where T_j → 0 enters is Lemma 3. The descent itself is a statement about directions of polynomial maps: if the direction at the centre differs from the direction of the limit, the limit loses at least one degree at the critical scale. A polynomial of bounded degree cannot interpolate between two directions through infinitely many scales. This is how the bounded degree excludes the logarithmic necks named in (O1) and (O2) of proof_general.md. (2) The proposition holds for any e₁ ≠ e_∞: every point k*_j with n_j(k*_j) = e₁ is the centre of a type (ii) blow-up at some scale. [SKETCH, not used] Together with the energy count (each bubble carries energy 4π and E_j → 4π) this suggests that all such points lie within O(λ_j) of one bubble, so that the sets X_j of Section 5 are empty for large j when S is constant. I did not write this out. Lemma 5 makes it unnecessary.

## 5. Theorem U

**Lemma 5 (degree zero pieces).** [NEW, PROVEN] Let n: T² → S² be smooth with the orientation of (S2), p ∈ S², W > 0, R₁ a rotation with R₁p = −ẑ, w′ the stereographic coordinate of R₁n and v = 1/w′. Let X ⊂ T² be a compact surface with smooth boundary such that |w′| ≥ W on X, |w′| = W on ∂X, and such that for almost every q in the cap {|w′| > W} the preimages of q in X, counted with the sign of J, add up to 0. Then

|∮_{∂X} w′ dz̄| ≤ 2W²·|X|^{1/2}·(π/2)^{1/2}·(1 + W⁻²)·(∫_X e d²k)^{1/2}.

Proof. v is smooth on X, |v| ≤ 1/W, and on ∂X, w′ = 1/v = W²·v̄. So ∮_{∂X} w′ dz̄ = W²·conj(∮_{∂X} v dz). By Stokes, ∮_{∂X} v dz = ∫_X ∂_z̄v dz̄∧dz = 2i∫_X ∂_z̄v d²k. By Cauchy Schwarz |∫_X ∂_z̄v| ≤ |X|^{1/2}(∫_X|∂_z̄v|²)^{1/2}. Now det Dv = |∂_zv|² − |∂_z̄v|² = −(1 + |v|²)²J/4. By the area formula (C4), ∫_X det Dv d²k = ∫_{|y|<1/W} deg(v, X, y) dy, and deg(v, X, y) is minus the signed count of preimages, which is 0. So ∫_X|∂_z̄v|² = ∫_X|∂_zv|². Finally |∂_zv|² = (π/2)(1 + |v|²)²·e ≤ (π/2)(1 + W⁻²)²·e on X. ∎

**Theorem U.** [NEW, PROVEN] Let h_j be real trigonometric polynomial maps T² → R³ \ {0} of degree at most d with |deg n_j| = 1 and r_j → 0. Then liminf T_j/r_j ≥ 2/(πd²). More precisely, along any subsequence with T_j → 0 and h_j → f·e_∞:

0. On a further subsequence there is a bubble datum: points c_j → k₀, scales λ_j → 0, a rotation R and μ ≠ 0 such that the blow-up limit of R·h_j at (c_j, λ_j) is S·B_μ with a polynomial S ≥ 0, S ≢ 0.

For every bubble datum along a subsequence:

1. If S is not constant, or if R·e_∞ ≠ ẑ, then T_j/r_j → ∞ along it.
2. If S is constant and R·e_∞ = ẑ, then f(k₀) = 0, Hess f(k₀) = a·I with a ≥ 0, and liminf T_j/r_j ≥ 1/(πa) ≥ 2/(πd²) along it, with the value ∞ if a = 0.

Proof.

Step 1, the bubble. By Proposition 4 and Lemma 3 there are a subsequence, points k*_j, scales λ_j → 0, a rotation R, κ₁ and μ with R·G(κ₁ + κ) = S(κ)·B_μ(κ), G the blow-up limit at (k*_j, λ_j). Replace h_j by R·h_j (T_j, r_j, max|h_j| are unchanged; the background direction becomes R·e_∞, again written e_∞) and put c_j = k*_j + λ_jκ₁. After renormalising by the constant sup_{|κ|≤1}|G(κ₁ + κ)| > 0, the blow-up limit at (c_j, λ_j) is G = S·B_μ with a polynomial S ≥ 0, S ≢ 0. So

n̂_j(κ) = n_j(c_j + λ_jκ) → N_μ(κ) in C¹ on compact subsets of {S > 0},

and N_μ(∞) = ẑ. The background direction e_∞ may or may not equal ẑ. Let k₀ = lim c_j. This is item 0. Steps 2 to 4 use nothing about (c_j, λ_j) except that it is a bubble datum in this normal form, so they hold for every bubble datum.

Step 2, lower bound for T. Choose p ∈ S² and then ε > 0 such that

(p1) p ≠ e_∞ and p ≠ ẑ;

(p2) κ_p = N_μ⁻¹(p) satisfies S(κ_p) > 0;

(p3) the closed cap V̄ of angular radius ε around p contains neither e_∞ nor ẑ, and N_μ⁻¹(V̄) is contained in an open disc D′ with D̄′ ⊂ {S > 0}.

The admissible p are dense in S², because N_μ maps the zero set of S, a proper algebraic subset of R², to a set of measure zero. Let R₁ be a rotation with R₁p = −ẑ, w′_j the stereographic coordinate of R₁n_j, and for ε′ ∈ [ε/2, ε] let V̄_{ε′} be the closed cap of radius ε′ around p. Then n_j ∈ V̄_{ε′} exactly where |w′_j| ≥ cot(ε′/2). By Sard (C4) choose ε_j ∈ [ε/2, ε] such that cos ε_j is a regular value of the function n_j·p on T². Put W_j = cot(ε_j/2) ∈ [W, W̄], W = cot(ε/2), W̄ = cot(ε/4), and Y_j = n_j⁻¹(V̄_{ε_j}), a compact surface with smooth boundary {|w′_j| = W_j}.

On D̄′, n̂_j → N_μ in C¹, N_μ is an embedding, and N_μ(∂D′) has positive distance from V̄. So for large j: n̂_j(∂D′) does not meet V̄; n̂_j restricted to D̄′ is an embedding; and every q ∈ V̄ has exactly one preimage in D′, with J > 0 there (N_μ has zero excess, so J = (1/2)|∇N_μ|² > 0). Split

Y_j = Y^b_j ∪ X_j, Y^b_j = Y_j ∩ (c_j + λ_jD′), X_j = Y_j \ (c_j + λ_jD̄′).

Both are compact surfaces with smooth boundary, at positive distance from the circle c_j + λ_j∂D′. By (S2) item 1 every regular value q of n_j in the open cap has signed preimage count +1 on T², and its preimages lie in Y_j. One of them, with sign +, lies in Y^b_j. So the signed count in X_j is 0, and Lemma 5 applies to X_j:

|∮_{∂X_j} w′_j dz̄| ≤ C_ε·|X_j|^{1/2}·T_j^{1/2}, C_ε = 2W̄²(π/2)^{1/2}(1 + W⁻²).

Moreover |X_j| ≤ |{k: n_j(k) ∈ V̄}| → 0, because n_j → e_∞ almost everywhere and e_∞ ∉ V̄.

Let Ω_j = T² \ ((c_j + λ_jD̄′) ∪ X_j). On Ω_j, |w′_j| < W_j ≤ W̄; in particular all poles of w′_j lie in the removed sets and w′_j is smooth on the closure of Ω_j. The boundary of Ω_j is the circle c_j + λ_j∂D′ together with ∂X_j. Since d(w′ dz̄) = −2i·∂_zw′ dx∧dy,

|∫_{Ω_j} ∂_zw′_j d²k| ≥ (1/2)|∮_{c_j+λ_j∂D′} w′_j dz̄| − (1/2)|∮_{∂X_j} w′_j dz̄|.

The circle term. ∮_{c_j+λ_j∂D′} w′_j dz̄ = λ_j∮_{∂D′} w′_j(c_j + λ_jκ) dκ̄, and w′_j(c_j + λ_j·) converges uniformly on ∂D′ to the coordinate w′_N of R₁N_μ. With w = 1/(μ̄κ̄) and R₁ acting as w′ = (αw + β)/(−β̄w + ᾱ), |α|² + |β|² = 1,

w′_N = β/ᾱ + 1/(ᾱ²μ̄(κ̄ − κ̄_p)), κ̄_p = β̄/(ᾱμ̄)

(check: (α + βμ̄κ̄)/(ᾱμ̄κ̄ − β̄) − β/ᾱ = (|α|² + |β|²)/(ᾱ(ᾱμ̄κ̄ − β̄))). κ_p is the point of (p2); it lies in D′, and α ≠ 0 because p ≠ ẑ. So ∮_{∂D′} w′_N dκ̄ = −2πi/(ᾱ²μ̄), and β/ᾱ is the coordinate of R₁ẑ, whence 1/|α|² = 1 + |β/ᾱ|² = 2/(1 − p·ẑ) (for a unit vector u with coordinate w_u, 1 + |w_u|² = 2/(1 + u₃), and (R₁ẑ)₃ = −p·ẑ). Therefore

(1/2)|∮_{c_j+λ_j∂D′} w′_j dz̄| = (πλ_j/|μ|)·(2/(1 − p·ẑ))·(1 + o(1)).

The weight. On Ω_j, (1 + |w′_j|²)² ≤ (1 + W̄²)². Almost everywhere R₁n_j → R₁e_∞, whose coordinate c_∞ is finite (p ≠ e_∞) with 1 + |c_∞|² = 2/(1 − p·e_∞), and |T² \ Ω_j| → 0. By dominated convergence

I_j = ∫_{Ω_j} (1 + |w′_j|²)² d²k → 4π²·(2/(1 − p·e_∞))².

Cauchy Schwarz. By (S2), e_j = (2/π)|∂_zw′_j|²/(1 + |w′_j|²)², so |∫_{Ω_j}∂_zw′_j| ≤ (π/2)^{1/2}·T_j^{1/2}·I_j^{1/2}. Combining,

T_j^{1/2}·[(π/2)^{1/2}·I_j^{1/2} + (C_ε/2)|X_j|^{1/2}] ≥ (πλ_j/|μ|)·(2/(1 − p·ẑ))·(1 + o(1)),

and the bracket equals (π/2)^{1/2}·2π·(2/(1 − p·e_∞)) + o(1). Squaring:

T_j ≥ (λ_j²/(2π|μ|²))·A(p)²·(1 − o(1)), A(p) = (1 − p·e_∞)/(1 − p·ẑ). (5.1)

This holds for every admissible p. If e_∞ = ẑ then A(p) = 1. If e_∞ ≠ ẑ, let p tend to ẑ through admissible points: A(p) → ∞, so T_j/λ_j² → ∞.

Step 3, upper bound for r. Let φ_j = h_j·ẑ, the third component in the present frame. It is a real trigonometric polynomial of degree at most d, |φ_j| ≤ 1, and φ_j → f·(e_∞·ẑ) uniformly, so max φ_j − min φ_j → |e_∞·ẑ| ≤ 1. From φ_j(c_j + λ_jκ) = M_j·g_{j,3}(κ) and g_j → G in C^∞,

λ_j^{|α|}·∂^αφ_j(c_j) = M_j·(∂^αG₃(0) + o(1)) for every multi-index α, G₃ = S·(|μ|²|κ|² − 1). (5.2)

Also r_j = min|h_j| ≤ |h_j(c_j)| = M_j|g_j(0)| ≤ M_j, and |g_j(0)| → |G(0)| = S(0).

Case S = S₀ constant, S₀ > 0. Then ∂²G₃/∂κ_x² = 2S₀|μ|². Bernstein (C3) applied twice to t ↦ φ_j(c_j + t·e_x) minus the midpoint of its range gives ∂_x²φ_j ≤ (d²/2)(max φ_j − min φ_j). With (5.2): 2M_jS₀|μ|²(1 + o(1)) ≤ λ_j²(d²/2)(|e_∞·ẑ| + o(1)). Hence

r_j ≤ M_j(S₀ + o(1)) ≤ (d²λ_j²/(4|μ|²))·(|e_∞·ẑ| + o(1)). (5.3)

Case S not constant. Then G₃ has total degree D ≥ 3. Choose α with |α| = D and ∂^αG₃ a nonzero constant. By (C3) in each variable, |∂^αφ_j| ≤ d^D. With (5.2), M_j = O(λ_j^D), so r_j ≤ M_j = o(λ_j²).

Step 4, conclusion.

If S is not constant: r_j = o(λ_j²) and, by (5.1) with any fixed admissible p, T_j ≥ c·λ_j² with c > 0. So T_j/r_j → ∞.

If S is constant and e_∞ ≠ ẑ: r_j = O(λ_j²) by (5.3) and T_j/λ_j² → ∞ by Step 2. So T_j/r_j → ∞.

If S is constant and e_∞ = ẑ: (5.1) with A = 1 and (5.3) give

T_j/r_j ≥ (1/(2π|μ|²))·(4|μ|²/d²)·(1 − o(1)) = (2/(πd²))·(1 − o(1)).

In this case (5.2) for |α| ≤ 2 reads φ_j(c_j) = −M_j(S₀ + o(1)) and λ_j²·Hess φ_j(c_j) = M_j(2S₀|μ|²·I + o(1)). Since φ_j → f in C², f(k₀) = 0 (M_j → 0 by (5.3)) and Hess f(k₀) = a·I with a = lim 2S₀|μ|²M_j/λ_j² ≥ 0, the limit existing because the left side converges. Then r_j ≤ M_j(S₀ + o(1)) = (λ_j²/(2|μ|²))(a + o(1)), and with (5.1), liminf T_j/r_j ≥ 1/(πa), which is ∞ if a = 0. The Bernstein step above is the statement a ≤ d²/2.

This proves items 1 and 2. For the first statement take the subsequence of (S1), along which T_j/r_j → L < ∞, and the bubble datum of Step 1 on a further subsequence. T_j/r_j → L along it as well, so the cases of item 1 and the case a = 0 cannot occur, and item 2 gives L ≥ 1/(πa) ≥ 2/(πd²). ∎

**Corollary U1.** [NEW, PROVEN] liminf_{r→0} T*_d(r)/r ≥ 2/(πd²) for every d ≥ 1.

Proof. Take r_i → 0 realising the liminf and maps h_i with gap ratio r_i and T(h_i) ≤ T*_d(r_i) + r_i/i. Theorem U applies to h_i. [Patch 2026-11-27] If T*_d(r₀) is defined with the constraint r(h) ≥ r₀ (as in twoband.py) instead of r(h) = r₀, take near minimisers h_i with r(h_i) ≥ r_i. If r(h_i) → 0 along a subsequence, Theorem U gives liminf T(h_i)/r(h_i) ≥ 2/(πd²) and T(h_i)/r_i ≥ T(h_i)/r(h_i). If r(h_i) ≥ c > 0, the normalised maps lie in a compact set of nonvanishing polynomial maps of degree ±1, on which T is continuous and positive (T = 0 would give a degree one conformal map from the torus to the sphere), so T(h_i) ≥ c′ > 0 and T(h_i)/r_i → ∞. ∎

**Corollary U2.** [NEW, PROVEN] If T_j/r_j stays bounded along a subsequence, then on a further subsequence: the limit f has a zero k₀ with Hess f(k₀) = a·I, a > 0; there are c_j → k₀ and λ_j → 0 with n_j(c_j + λ_jκ) → N_μ(κ) in C¹ on all compact subsets of R² in the frame where e_∞ = ẑ, with a = lim 2|μ|²·|h_j(c_j)|/λ_j²; and liminf T_j/r_j ≥ 1/(πa). Every bubble datum along such a subsequence is of this kind.

Proof. Theorem U, items 0 to 2. For constant S the limit S₀B_μ has no zeros, so the convergence of directions is C¹ on all compact sets. ∎

**Corollary U3 (degenerate zero sets).** [NEW, PROVEN] Let h_j be as in Theorem U with h_j → f·e_∞. If f has no zero at which the Hessian is a positive multiple of the identity, then T_j/r_j → ∞.

Proof. Otherwise T_j/r_j is bounded along a subsequence, and Corollary U2 produces a zero k₀ of f with Hess f(k₀) = a·I, a > 0. ∎

This settles the three range 1 cases listed as open in proof_general.md Section 7. For f = (1 − cos kx)/2 the Hessian on the zero circle is diag(1/2, 0). For f = (1 − cos kx)(1 − cos ky)/4 the Hessian on the zero circles has rank at most 1. For f_ε the only zero has a rank 1 Hessian. In all three T_j/r_j → ∞ for every sequence converging to f·e_∞. More generally a zero with Hessian a·I, a > 0, is a nondegenerate minimum and hence isolated, so no point of a zero curve qualifies, and neither does a zero of order higher than 2 or one with a rank 1 or anisotropic Hessian. So finite T/r requires at least one nondegenerate isotropic zero of f, and the bubble sits at such a zero.

## 5b. Theorem U′: any lattice, any finite hopping set (added 2026-11-27 by the main session)

Setting. Λ ⊂ R² a lattice with cell area A_cell, Λ* its dual, BZ = R²/2πΛ* of area A_BZ = 4π²/A_cell. S ⊂ Λ a finite set of hopping vectors with −S = S and 0 ∈ S. h: BZ → R³ \ {0} with h(k) = Σ_{R∈S} c_R e^{ik·R}, c_{−R} = conj(c_R) ∈ C³ (two orbitals at the same position). T = (1/8π)∫_BZ |∇_k n|² d²k − 1 with the Euclidean metric in k, r = min|h|/max|h|, |deg n| = 1.

Definition. a*(S) = max{a ≥ 0 : there is a real f with Fourier support in S, 0 ≤ f ≤ 1 on BZ, f(0) = 0, Hess f(0) = a·I}. The maximum exists (closed bounded set in a finite dimensional space). For the square lattice and S = {|rx|, |ry| ≤ d}, a* = d²/2 (Bernstein, attained by (1 − T_d(c))/d² after scaling).

**Theorem U′.** [NEW, PROVEN by the modifications below] For every sequence h_j as above with r_j → 0,

liminf T_j/r_j ≥ 4π/(A_BZ·a*(S)) = A_cell/(π·a*(S)),

with the convention that the right side is +∞ when a*(S) = 0, that is T_j/r_j → ∞. (a* = 0 does occur for nonempty model classes: S = {0, ±(1,0), ±(1,1)} on the square lattice forces an anisotropic Hessian, and h = (sin u, sin v, m + cos u + cos v), u = kx, v = kx + ky, 0 < m < 2, has this support and degree ±1.)

Proof. The proof of Theorem U goes through with the changes below. Items 0 and 3 include two repairs from a hostile referee reading (Codex, 2026-11-27).

0. Orientation. The reflection k_y ↦ −k_y of (S2) need not preserve the torus or S. Instead replace h_j by −h_j for those j with the wrong sign: the antipodal map reverses the sign of J and preserves T, r and the Fourier support.
1. Sections 1 to 4 and Lemma 5 are local or use only: finite dimension of the space of maps (compactness), real analyticity, the torus being a compact Riemann surface of genus one (Lemma A, step A6), conformal invariance of J·d²k and e·d²k under k ↦ c + λk, and uniform bounds on all derivatives of h_j (finite Fourier support, |h_j| ≤ 1). None uses the square shape of the torus or the box shape of S.
2. Step 2: the only global quantity is I_j → A_BZ·(2/(1 − p·e_∞))². With A_BZ in place of 4π², (5.1) becomes T_j ≥ (2πλ_j²/(A_BZ|μ|²))·A(p)²·(1 − o(1)).
3. Step 3: for a nonconstant bubble factor the bound M_j = O(λ_j^D), D ≥ 3, follows from (5.2) and the uniform derivative bounds ‖∂^αφ_j‖_∞ ≤ Σ_{R∈S}|R_x|^{α_x}|R_y|^{α_y}. For a constant factor S₀ > 0, (5.2) gives λ_j²∂_xxφ_j(c_j) = M_j(2S₀|μ|² + o(1)), and the left side is O(λ_j²) by the same derivative bound, so r_j ≤ M_j = O(λ_j²). This replaces (5.3): if e_∞ ≠ ẑ, Step 2 gives T_j/λ_j² → ∞ and hence T_j/r_j → ∞; if e_∞ = ẑ it gives the boundedness of M_j/λ_j² needed for the Hessian limit. In that aligned case Step 4 gives f(k₀) = 0, Hess f(k₀) = a·I and r_j ≤ (λ_j²/(2|μ|²))(a + o(1)). The function f(k₀ + ·) has Fourier support in S, 0 ≤ f ≤ 1, so a ≤ a*(S) by definition. Hence T_j/r_j ≥ (2π/(A_BZ|μ|²))·(2|μ|²/a)·(1 − o(1)) ≥ 4π/(A_BZ a*(S))·(1 − o(1)). If a*(S) = 0 the aligned case with a > 0 cannot occur, so T_j/r_j → ∞. ∎

Values of a*(S) [NUMERICAL, linear program, `astar.py`, 60 × 60 grid; a finite grid relaxes the constraints, so the grid value is an upper bound for a* and the bound column errs on the weak side. The referee recomputed all rows independently; on finer grids the two non-round values become 1.92505 and 1.45247. Nearest neighbour values are exact by hand: square f = b(2 − cos u − cos v), triangular f = b(3 − cos u − cos v − cos(u − v)) with maximum 9b/2 and Hessian (3b/2)·I.] The last column is the numerically identified slope of the reduced problem, not a proven value.

| lattice, hopping set | a* (grid 60) | bound A_cell/(π a*) | numerical slope |
|---|---|---|---|
| square, nearest neighbour only | 1/4 | 4/π = 1.2732 | 5/3 (Qi Wu Zhang class, genellemeler.md) |
| square, box d = 1 | 1/2 | 0.6366 | at most 31/48 = 0.6458 |
| square, \|m\| + \|n\| ≤ 2 | 1 | 0.3183 | not measured |
| square, \|R\|² ≤ 5 | 1.9267 | 0.1652 | not measured |
| square, box d = 2 | 2 | 0.1592 | at most 31/192 = 0.1615 |
| triangular, nearest neighbour | 1/3 | √3/(2π)·3 = 0.8270 | 5/6 = 0.8333 (genellemeler.md) |
| triangular, \|R\|² ≤ 3 | 1 | 0.2757 | not measured |
| triangular, \|R\|² ≤ 4 | 1.4526 | 0.1898 | not measured |

The triangular nearest neighbour value 5/6 found earlier is 0.77 percent above the bound. The square nearest neighbour value 5/3 is 31 percent above it: there f is forced and q has only two harmonics, and the Cauchy Schwarz step is far from saturated.

Physical reading. For H = h₀(k)·1 + h(k)·σ with any identity term h₀ and a positive band gap, the gap Δ satisfies Δ ≤ 2 min|h| and the total spectral width W_tot of the two bands satisfies W_tot ≥ 2 max|h|, so Δ/W_tot ≤ r. T does not depend on h₀. With T* defined under the constraint r(h) ≥ r₀ (nondecreasing in r₀), every model has T ≥ T*(Δ/W_tot), hence T ≥ (A_cell/(π a*(S)) − o(1))·Δ/W_tot as Δ/W_tot → 0. Also max|h| ≤ Σ_{R∈S}|c_R|, the sum of the hopping amplitudes.

## 6. Relation to the earlier files

1. The conclusions liminf T_j/r_j ≥ 1/(πa) ≥ 2/(πd²) of Theorem 2 of proof.md and of Theorem A, Corollaries A1, A2, Theorem C, Corollary C3 of proof_general.md are recovered without their hypotheses (H), (a), (b), (P1), (P2). Hypothesis (P1) is now Proposition 4 together with Lemma 3. Hypothesis (P2) is replaced by Lemma 5. The sharper reduced bound liminf T_j/r_j ≥ (a/(πℓ²))·J(q, f) of Theorem 2 does not follow from Theorem U; it stands as it is, under (H).
2. What Theorem U takes over without change: Lemma A (the limit is f·e_∞), step A3 (Lemma 2 here), Lemma C2 (S is a polynomial), the Stokes and Cauchy Schwarz computation on the bubble circle and the Bernstein step (Theorem C, Steps 1 and 4).
3. Lemma B and Proposition D of proof_general.md are not used.
4. Why the earlier Stokes argument needed (P2) and this one does not. There the outer domain was the complement of a disc, and |w′| had to be bounded on it. Here the outer domain is the complement of the full preimage of the cap, so |w′| ≤ W̄ holds by construction, and the price is the extra boundary ∂X_j. Lemma 5 shows this boundary term is at most C·|X_j|^{1/2}·T_j^{1/2}, which is o(T_j^{1/2}) and is absorbed on the left side of the Cauchy Schwarz inequality.

## 7. Dependency list

Theorem U depends on, and only on:

1. Lemma A of proof_general.md [INHERITED], which uses unique factorisation of convergent power series [CITED] and (C2) [CITED].
2. Lemma 1 [NEW, PROVEN], elementary.
3. Lemma 2 [INHERITED], elementary.
4. Lemma 3 [NEW, PROVEN], which uses (C1), (C2) [CITED] and Lemma C2 of proof_general.md [INHERITED].
5. Proposition 4 [NEW, PROVEN], which uses Lemmas 1 and 3.
6. Lemma 5 [NEW, PROVEN], which uses the area formula and Stokes [CITED].
7. The identities of (S2) [INHERITED from proof.md (Ö1)], Sard and Bernstein [CITED].

No numerical input enters the proof.

## 8. What remains open

1. The value of the limit. Proven: 2/(πd²) ≤ liminf T*_d(r)/r ≤ limsup T*_d(r)/r ≤ 31/(48d²). The two ends differ by the factor 31π/96 = 1.0145. Whether the limit exists and what it is, is open for every d. The lower bound uses Cauchy Schwarz with the constant weight 4π² in Step 2 and Bernstein's extremal value a = d²/2 in Step 3; I do not know whether both can be nearly saturated by the same sequence at fixed d.
2. A sharp reduced variational problem that covers all sequences is not formulated here. By Corollary U2 every sequence with bounded T/r has its bubble at a nondegenerate isotropic zero k₀ of f, but f may have further zeros (for example the zero curves of the Chebyshev family in proof.md Section 4b). Lemma B of proof_general.md gives liminf T_j/ρ_j² ≥ J(q, f)/2π with J taken over {f > 0}; how the infimum of the resulting reduced functional over all admissible pairs compares with 2/(πd²) and 31/(48d²) is not worked out.
3. The statement is for |deg n| = 1 and for h a trigonometric polynomial (same position orbitals). Higher Chern number and shifted orbitals are not treated.
4. Nothing here was checked by an independent expert.

## 9. Numerical sanity checks

None of this is part of the proof. All on CPU, a few seconds.

A. Stored optimiser curves [NUMERICAL, read from `out_twoband_d1.json`, `out_twoband_d2.json`, `out_twoband_d3.json`]. If Theorem U were false one would expect T/r at the smallest stored r to head below 2/(πd²).

| d | 2/(πd²) | 31/(48d²) | smallest stored r | T/r there | trend as r decreases |
|---|---|---|---|---|---|
| 1 | 0.63662 | 0.64583 | 0.00450 | 0.64314 | rising (0.6399, 0.6418, 0.6431) |
| 2 | 0.15915 | 0.16146 | 0.00819 | 0.16148 | rising (0.16084, 0.16091, 0.16148; one outlier 0.17083 at r = 0.00955) |
| 3 | 0.07074 | 0.07176 | 0.04340 | 0.07296 | falling with shrinking steps (0.07340, 0.07316, 0.07296), geometric extrapolation about 0.0720 |

Values below the bound at larger r (for example 0.6157 at r = 0.028 for d = 1) are not violations; the bound concerns r → 0.

B. A family that re-enters a cap away from the bubble [NUMERICAL, `uncond_check.py`]. Range 1, f = (1 − cos kx cos ky)/2, h = (ρ·Re q, ρ·Im q, f − μ − η·g₂) with q = sin kx + i sin ky + (2 − cos kx − cos ky)/4, g₂ = (1 − cos kx)(1 − cos ky)/4, μ = η = ρ². The transverse part does not vanish at the second zero (π, π) of f, so the degree stays 1, but n passes through the cap of radius 0.4 around an equatorial point p a second time there. This is the configuration of Lemma 5 with X nonempty.

| ρ | \|deg\| | T | ∫_X|∂_z̄v|² / ∫_X|∂_zv|² | degree of bubble part over the cap | |∫_X ∂_z̄v| | Lemma 5 bound | T/r |
|---|---|---|---|---|---|---|---|
| 0.2 | 1.00000 | 0.6868 | 0.99824 | 0.99783 | 0.334 | 1.081 | 16.6 |
| 0.1 | 1.00000 | 0.4346 | 1.00045 | 0.99431 | 0.156 | 0.585 | 43.1 |
| 0.05 | 1.00000 | 0.3352 | 1.00037 | 1.00390 | 0.0725 | 0.343 | 133.7 |

The two integrals over X agree to grid accuracy (degree zero over the cap), the bubble part has degree one, the inequality of Lemma 5 holds, T computed from ∇n equals ∫e computed in the v coordinate to all printed digits, and T/r is far above 2/π and grows. In this family T does not tend to zero at the rate of r (the limit pair has q(π, π) ≠ 0, the case of Proposition D), so it tests the identities of Lemma 5, not the asymptotic regime of Theorem U. I did not find a family that re-enters a cap and has T = O(r); the sketch in Remark (2) after Proposition 4 suggests there is none.

## 10. Where an error would most likely be

In decreasing order of my own doubt.

1. Lemma A [INHERITED]. Everything rests on the limit being f·e_∞ with f ≥ 0. Its proof depends on the local factorisation h_∞ = s·g with g having isolated zeros (cited algebra) and on removable singularities. I rechecked it but did not write it.
2. Lemma 3, Steps d and e: that zero excess density plus area at most 4π on R² minus a finite set gives a rational map of degree at most 1. The argument is standard, but it is the place where T_j → 0 is turned into rigidity, and it is used at every stage of the descent.
3. Proposition 4, the sentence "the part of degree d_i is c′·S^i_{(d_i)}·e^i, hence c′ = 0". It is the whole reason the descent terminates. It needs Lemma 1 item 3 exactly as stated, with the centre of the sub blow-up equal to the point κ₀ = 0 at which the order d_i is taken.
4. Lemma 5 and Step 2: the sign bookkeeping (signed count +1 on the torus, +1 in the bubble disc, hence 0 on X_j) and the claim that X_j and the bubble disc have disjoint smooth boundaries. The numerical check B supports the identities but only on one family.
5. Step 2, the choice of p near ẑ when e_∞ ≠ ẑ. Each fixed admissible p gives a valid inequality; the supremum is taken afterwards. I see no uniformity problem, because no limit in p is interchanged with the limit in j.

## 10b. Review record and patches (added 2026-11-27)

Two readings after the text was written, neither by an outside expert. (1) The main session model read Sections 1 to 5 and Lemma A of proof_general.md line by line and recomputed the constants in (5.1) and (5.3); no error found. (2) A different model (Codex) was asked to act as a hostile referee and to look for a counterexample; verdict: no fatal finding, one gap, three minor points. The patches:

P1 (gap, Lemma A step A2 of proof_general.md). "No common factor of the three components" does not make any two of them coprime (example xy, x(x+y), y(x+y)), and the cited intersection fact is for two germs. Repair: pick a component g_a ≢ 0. For each irreducible factor p of g_a the set of t ∈ R³ with p | Σ t_i g_i is a proper linear subspace, since otherwise p divides all three components. For t outside these finitely many subspaces, g_a and Σ t_i g_i are coprime, and the common zeros of the triple are among the common zeros of this pair, hence isolated. Lemma 3 Step a here is not affected: it argues with (C1) directly.

P2 (minor, Lemma 2). With γ_x(t) = x + tv the bound (π − 0.4)²/ℓ_x holds for the arclength parameter. The two dimensional inequality that follows is as stated.

P3 (minor, Step 2, limit of I_j). Pointwise convergence of the indicator of Ω_j: a point k ≠ k₀ is outside the shrinking disc for large j, and if f(k) > 0 then n_j(k) → e_∞ ∉ V̄, so k ∉ X_j for large j. With the bound (1 + W̄²)² dominated convergence applies.

P4 (minor, orientation). If the reflection k_y ↦ −k_y of (S2) was applied, the bubble profile in the original coordinates is the conjugate one. T, r, d and the property Hess f = a·I are unchanged.

Counterexample attempt by the reviewer: the range 1 family composed with the torus automorphism (x, y) ↦ (x + y, y) has the same r and degree, harmonic degree at most 2, and an anisotropic bubble; its T stays above 1/2, so T/r → ∞, consistent with Corollary U3.

## 11. Files

1. `proof_unconditional.md`: this file.
2. `uncond_check.py`: check B of Section 9 (about 10 seconds).

No existing file was modified.
