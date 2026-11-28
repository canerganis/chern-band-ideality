# Displaced orbitals: asymptotic law, corrected mechanism, exact reduced constant

Status (2026-11-27). Companion to [proof.md](proof.md) and [genellemeler.md](genellemeler.md) section 3. Nothing here was read by an outside expert.

Labels used below.

1. **[P]** proven here, every step written out and checked by me line by line.
2. **[C]** proven under an explicitly stated hypothesis, and relying on proof.md Theorem 2 (itself unreviewed).
3. **[D]** derived, not rigorous.
4. **[N]** numerical only.

## 0. Result in brief

1. **[P]** For every admissible pair (q, p) of section 2 and every tilt angle θ in (0, π) there is an explicit family of models with T/r → (P/π)(J − 1) as r → 0 (Theorem D). Hence limsup T*(r)/r ≤ (P/π)(J − 1) with displaced orbitals.
2. **Correction to the conjectured mechanism.** The far field does not have to lie on the equator. At the order that defines the constant, only the transverse displacement |δ| sin θ is fixed: |δ| sin θ = ρℓ/(πa) = √(2Pr/a)/π. Every tilt gives the same limit **[P]**. The equator is selected one order later: in parity symmetric models the cost of a tilt θ at fixed |δ| sin θ is exactly (|δ|² cos²θ / 8π) ∫(n₁² + n₂²), which is (2P²/π²) r² cot²θ log(1/r) to leading order **[P for the identity, D for the asymptotic form]**. So the law |δ| → √(2Pr/a)/π for the true optimum is a statement about a subleading term. It holds in the saved optima to 0.35 percent at r = 0.0028 **[N]**.
3. **No further terms at order r** inside the class (H′) of section 5: there liminf T/r ≥ (P/π)(J − 1) for the limit pair **[C]**. At range 1 this lower bound and the upper bound of item 1 have the same infimum, inf over A of the explicit function κ_disp(A) **[C]**. Outside (H′) (for example δ not tending to 0) nothing is shown.
4. **[P]** The reduced integral for the range 1 family is elementary: J(A, b)/π = j₀ + j₁b + j₂b² with j_k rational in A plus rational in A times L = arctan(√(2A−1))/√(2A−1). Formulas in section 6.
5. The constant is not a closed form in the usual sense. A* is the root of an explicit equation Φ(A, L(A)) = 1/π, with Φ rational. A* = 0.654693270624064…, b* = 0.311312049377753…, κ_disp = 0.000972704996761711…, √(8A*)/π = 0.728474005588688…. No algebraic relation was found for A* or κ_disp (integer polynomials up to degree 10 and coefficients up to 10⁴) **[N]**. A proof that A* is transcendental would need algebraic independence of π and a logarithm of an algebraic number, which is open. Under Schanuel's conjecture A* is transcendental **[D]**.
6. The three parameter minimisation over (A, s₁, s₂) reduces exactly to one variable: J = +∞ whenever (s₁, s₂) ≠ 0 (Lemma 2) **[P]**, and for s = 0 the minimum over q is the closed form **[P]**. What stays numerical is only that the explicit one variable function κ_disp(A) has its global minimum at A* (scan; one local minimum) **[N]**. The curvature in (s₁, s₂) seen by `kappa_disp_scan.py` is a grid artifact of a logarithmic divergence. The same holds for the same site scan behind 31/48 (section 6, by-product).
7. **[N]** T*(r)/r approaches κ_disp from below. An 11 parameter parity symmetric family reproduces the 27 parameter optimum at r = 0.0028 to 5 digits (9.2839e-4 against 9.2837e-4) and continues it to r = 3e-4, where T/r = 9.6535e-4. The explicit family of Theorem D approaches from above, T/r = κ_disp + 0.42 r.

## 1. Setup and three exact identities

Notation of proof.md: h real trigonometric polynomial of range d, n = h/|h|, |deg n| = 1, r = min|h|/max|h|, z = kx + i ky, m = h₁ + i h₂, D = |h| + h₃, w = m/D. The second orbital is displaced by δ = (δx, δy), δ_c = δx + i δy. The position aware Bloch vector is ñ(k) = R_z(k·δ) n(k), and

T(h, δ) = (1/8π) ∫ |∇ñ|² d²k − |deg n|.

r and deg n do not depend on δ. T*(r) below means the infimum of T(h, δ) over range 1 models with gap ratio r and over δ.

**Lemma 0 [P] (T is quadratic in δ, and is an excess).** With j_μ = n₁∂_μn₂ − n₂∂_μn₁,

(1/8π) ∫ |∇ñ|² = (1/8π) ∫ [ |∇n|² + 2 δ·j + |δ|² (n₁² + n₂²) ],

and ñ·(∂_xñ × ∂_yñ) = n·(∂_xn × ∂_yn) + δx ∂_y n₃ − δy ∂_x n₃. So the Jacobian integral of ñ equals 4π deg n, T(h, δ) = (1/8π) ∫ |∂_xñ ± ñ × ∂_yñ|² ≥ 0 for the sign fixed by deg n, and for fixed h the best displacement is

δ = − ∫j / ∫(n₁² + n₂²), min_δ T = T(h, 0) − |∫j|² / (8π ∫(n₁² + n₂²)).

Proof. ∂_μñ = R_z(k·δ)(∂_μn + δ_μ ẑ × n). Then |∂_μn + δ_μ ẑ×n|² = |∂_μn|² + 2δ_μ ẑ·(n × ∂_μn) + δ_μ²|ẑ × n|², and ẑ·(n × ∂_μn) = j_μ, |ẑ × n|² = n₁² + n₂². For the Jacobian use n·(∂_xn × (ẑ×n)) = −∂_xn₃ and n·((ẑ×n) × ∂_yn) = ∂_yn₃ (both from a × (b × c) and n·∂n = 0), and (ẑ×n) × (ẑ×n) = 0. The extra terms are derivatives of the periodic function n₃. ∎

**Identity (I1) [P] (excess density of a tilted, displaced model).** Let h = R_y(θ) h⁰, w⁰ the stereographic coordinate of h⁰, and assume the orientation of (Ö1) in proof.md (T(h⁰, 0) = ∫ (2/π)|∂_z w⁰|²/(1+|w⁰|²)²). Then T(h, δ) = ∫ e d²k with

e = (2/π) | ∂_z w⁰ + (i δ̄_c / 2) ( (sin θ / 2)(1 − w⁰²) + cos θ · w⁰ ) |² / (1 + |w⁰|²)².

Proof. The coordinate of ñ is w̃ = e^{i k·δ} w, and k·δ = Re(z δ̄_c), so ∂_z w̃ = e^{i k·δ}(∂_z w + (i δ̄_c/2) w) and |w̃| = |w|. The pointwise identity behind (Ö1) holds for any map into the sphere, and by Lemma 0 the degree of ñ is that of n, so e = (2/π)|∂_z w + (iδ̄_c/2) w|²/(1+|w|²)². The rotation R_y(θ) acts as w = (w⁰ + t)/(1 − t w⁰), t = tan(θ/2) (it sends 0 to t, ∞ to −1/t and fixes i). Then ∂_z w = (1+t²) ∂_z w⁰/(1 − t w⁰)² and 1 + |w|² = (1+t²)(1+|w⁰|²)/|1 − t w⁰|². Dividing,

|∂_z w + (iδ̄_c/2) w| / (1+|w|²) = |∂_z w⁰ + (iδ̄_c/2)(w⁰ + t)(1 − t w⁰)/(1+t²)| / (1+|w⁰|²),

and (w⁰+t)(1−t w⁰)/(1+t²) = (sin θ/2)(1 − w⁰²) + cos θ · w⁰. ∎

**Identity (I2) [P] (tilt in parity symmetric models).** If h⁰₁, h⁰₂ are odd and h⁰₃ is even under k → −k, then for all θ and δ

T(R_y(θ)h⁰, δ) = T_⊥(δ_c sin θ) + (|δ|² cos²θ / 8π) ∫ (n⁰₁² + n⁰₂²) d²k,

T_⊥(c) = ∫ (2/π) |∂_z w⁰ + (i c̄/4)(1 − w⁰²)|² / (1+|w⁰|²)² d²k.

So at fixed transverse displacement δ sin θ the minimum over θ is at θ = 90 degrees, and the minimum over all (θ, δ) is min_c T_⊥(c).

Proof. w⁰ is odd, so X = ∂_z w⁰ + (iδ̄_c sin θ/4)(1 − w⁰²) and the denominator are even, and Z = (iδ̄_c cos θ/2) w⁰ is odd. The cross term 2 Re(X Z̄)/(1+|w⁰|²)² is odd and integrates to zero. The Z term gives (2/π)(|δ|² cos²θ/4)|w⁰|²/(1+|w⁰|²)², and 4|w⁰|²/(1+|w⁰|²)² = n⁰₁² + n⁰₂². ∎

## 2. Reduced quantities

**Definition (admissible pair, normalised).** p is a real even trigonometric polynomial of range d, p ≥ 0, with k = 0 its only zero, and p = |z|²/2 + O(|z|⁴). q is a complex odd trigonometric polynomial of range d with q = z + O(|z|³). P = max p, u = q/p, a = ∂_z u, J = ∫_{T²} |a|² d²k.

**Lemma 1 [P].** a is bounded on T² minus the origin, ∫ a d²k = −2π, and for every complex κ

∫ |a + κ|² d²k = J − 1 + 4π² |κ − 1/(2π)|².

In particular J ≥ 1, and J − 1 = ∫ |a + 1/(2π)|².

Proof. a = (p ∂_z q − q ∂_z p)/p². Writing q = z + q₃, p = |z|²/2 + p₄ with q₃ = O(|z|³), p₄ = O(|z|⁴) smooth, the numerator is (|z|²/2)∂_z q₃ + p₄(1 + ∂_z q₃) − z ∂_z p₄ − q₃ z̄/2 − q₃ ∂_z p₄ = O(|z|⁴), and p² ≥ c|z|⁴ near 0. So a is bounded. By Stokes on the torus minus the disc |z| < ε (the outer boundary cancels by periodicity), ∫_{|z|>ε} ∂_z u = (1/2i) ∮_{|z|=ε} u dz̄ with the circle counterclockwise. u = 2/z̄ + O(|z|) and ∮ dz̄/z̄ = −2πi give −2π + O(ε²). The last formula is the expansion of the square with area 4π². ∎

**Lemma 2 [P] (finite J kills the cubic term of p).** Let p and q be smooth near 0 with p = |z|²/2 + p₃ + O(|z|⁴), p₃ = c₃z³ + c₁z²z̄ + c̄₁zz̄² + c̄₃z̄³, and q = z + q₂ + O(|z|³), q₂ = αz² + βzz̄ + γz̄². Then

∫_{ε<|z|<δ₀} |∂_z(q/p)|² = 2π (64|c₃|² + |2α − 4c₁|² + |2γ − 4c̄₃|²) log(1/ε) + O(√log(1/ε)),

so J is finite if and only if c₃ = 0, α = 2c₁ and γ = 0. In the range 1 family of section 6, c₃ = −(s₁ + i s₂)/16 and c₁ = (s₁ − i s₂)/16, so finite J forces s₁ = s₂ = 0, and then α = γ = 0.

Proof. Expanding 1/p, q/p = 2/z̄ + g + R with g = 2q₂/|z|² − 4z p₃/|z|⁴ homogeneous of degree 0 and R = O(|z|), ∇R = O(1). From z p₃ = c₃z⁴ + c₁z³z̄ + c̄₁z²z̄² + c̄₃zz̄³,

g = −4c₃ (z/z̄)² + (2α − 4c₁)(z/z̄) + (2β − 4c̄₁) + (2γ − 4c̄₃)(z̄/z),

∂_z g = −8c₃ z/z̄² + (2α − 4c₁)/z̄ − (2γ − 4c̄₃) z̄/z².

The three terms have angular dependence e^{3iφ}, e^{iφ}, e^{−3iφ} over |z| and are orthogonal on circles, which gives the logarithm; ∂_z R is bounded, which gives the remainder. If the three coefficients vanish, ∂_z(q/p) = ∂_z R is bounded. For the range 1 family, p₃ = (s₁ x y² + s₂ x² y)/2 with x y² = −(z³ − z²z̄ − zz̄² + z̄³)/8 and x² y = (z³ + z²z̄ − zz̄² − z̄³)/(8i). ∎

Numerical check (`kappa_disp_exact.py`, block 5): the second derivative of the grid value of κ_disp with respect to s₁ at (A*, 0, 0) is 12.62, 14.44, 16.26 on grids 192, 384, 768. The increase per doubling is 1.823, against the predicted 4A* ln 2 = 1.815 (from (P/π)·(π/2)(s₁² + s₂²) log(1/ε)).

Consequences. (a) Parity of p is not an extra restriction at range 1: by Lemma 2 with proof.md Theorem 2 (same site) or Proposition L (displaced), every sequence of the class (H) or (H′) whose limit has s ≠ 0 has T/r → ∞. (b) The (s₁, s₂) scans in `kappa_disp_scan.py` and `kappa_scan.py` evaluate a logarithmically divergent integral on a finite grid. Their minimum at s = 0 is right, but the curvature they see there is a grid artifact, and no scan in s is needed.

**Remark [D] (what J − 1 measures).** Let ζ be the Weierstrass zeta function of the lattice 2πZ + 2πiZ. The Legendre relation and ζ(iz) = −iζ(z) give ζ(z + 2π) = ζ(z) + 1/2 and ζ(z + 2πi) = ζ(z) − i/2 (ζ(π) = 1/4 is checked numerically in `kappa_disp_exact.py`). So u_id = 2 conj(ζ(z)) − z/(2π) is periodic, has the pole 2/z̄ and ∂_z u_id = −1/(2π). Hence J − 1 = ∫ |∂_z(q/p − u_id)|²: the displaced constant is P/π times the squared distance from q/p to a fixed real analytic target that is not a ratio of trigonometric polynomials. This is the quantitative form of the statement that an ideal band with displaced orbitals needs infinite range (arXiv 2607.20624, cited in genellemeler.md from its abstract).

## 3. Theorem D (upper bound, explicit family)

**Theorem D [P].** Let (q, p) be an admissible pair, θ in (0, π), and λ, η real. Put

h⁰_ρ = (ρ Re q, ρ Im q, p − ρ²/2), h_ρ = R_y(θ) h⁰_ρ, δ_ρ = (η, λ) · ρ / (π sin θ).

Then for small ρ:

1. |deg| = 1, min|h_ρ| = ρ²/2 exactly, max|h_ρ| = P + O(ρ²), so r(ρ) = (ρ²/2P)(1 + O(ρ²)), continuous in ρ.
2. T(h_ρ, δ_ρ)/ρ² → (1/2π)(J − 1 + (λ − 1)² + η²).
3. T(h_ρ, δ_ρ)/r(ρ) → (P/π)(J − 1 + (λ − 1)² + η²).

The best choice is λ = 1, η = 0, that is δ = (0, ρ/(π sin θ)), and it gives (P/π)(J − 1) for every θ. λ = η = 0 is the same site case and gives (P/π)J, which is Theorem 1 of proof.md for a general admissible pair.

**Corollary [P].** With displaced orbitals, limsup_{r→0} T*(r)/r ≤ (P/π)(J(q, p) − 1) for every admissible pair of range 1.

**General normalisation [P].** If Hess p(0) = a·I and q = ℓ e^{iφ} z + O(|z|³), apply the theorem to p/a, e^{−iφ}q/ℓ and ρℓ/a. The offset is μ = ρ²ℓ²/(2a), the limit is T/r → (aP/(πℓ²))(J − ℓ²/a²), and the optimal displacement is δ_c = i e^{−iφ} ρℓ/(πa sin θ), so |δ| sin θ = ρℓ/(πa) = √(2Pr/a)/π. The phase φ of q turns the optimal δ; its direction is not fixed by the lattice at this order. (The factor a rescales h and changes nothing. The phase replaces w⁰ by e^{iφ}w⁰ and a by e^{iφ}a in the proof below, which is otherwise unchanged; the optimal κ becomes e^{iφ}/(2π).)

Proof. Step 1 (gap and degree). These do not depend on θ or δ. |h⁰|² − μ² = ρ²(|q|² − p) + p² with μ = ρ²/2. Near 0, |q|² − p = |z|²/2 + O(|z|⁴) ≥ 0. Away from 0, p ≥ c > 0. So there is K with |q|² − p ≥ −K p² on the torus, and for ρ² < 1/K, |h⁰| ≥ μ with equality only at k = 0. At a maximum point of p, |h⁰| ≥ P − μ, and everywhere |h⁰|² = ρ²|q|² + (p − μ)² ≤ ρ² max|q|² + P² (for μ ≤ P/2), so max|h⁰| = P + O(ρ²). For the degree: n⁰ = −ẑ needs q = 0 and p < μ. For small μ the set {p < μ} lies in a small disc around 0 where z = 0 is the only zero of q, and there D(ρq) = ρ·I is invertible. So −ẑ is a regular value with one preimage.

Step 2 (core bound for the same site density). Let e⁰ = (ρ²/2π)|N|²/(|h⁰|² D²), N = D ∂_z q − q ∂_z D, D = |h⁰| + p − μ, be the density (Ö2) of proof.md, and H₀ = |z|²/2 + μ. For |z| ≤ δ₀ and small ρ, with O constants independent of ρ:

1. |h⁰|² = 2μ|q|² + (p − μ)² = H₀² + O(μ|z|⁴ + |z|⁶) = H₀² + O(H₀|z|⁴), so |h⁰| = H₀(1 + O(|z|²)).
2. D = H₀(1 + O(|z|²)) + |z|²/2 − μ + O(|z|⁴) = |z|²(1 + O(H₀)).
3. ∂_z|h⁰| = (ρ² ∂_z|q|² + 2(p − μ) ∂_z p)/(2|h⁰|), hence |h⁰| N = D(|h⁰| ∂_z q − q ∂_z p) − μ q ∂_z|q|².
4. ∂_z q = 1 + O(|z|²), ∂_z p = z̄/2 + O(|z|³), ∂_z q̄ = O(|z|²). So |h⁰| ∂_z q − q ∂_z p = μ + O(H₀|z|²) and q ∂_z|q|² = |z|² + O(|z|⁴).
5. The μ|z|² terms cancel: |h⁰| N = O(H₀|z|⁴) + O(μH₀|z|²) + O(H₀²|z|⁴) + O(μ|z|⁴) = O(H₀²|z|²), using |z|² ≤ 2H₀ and μ ≤ H₀.

So e⁰ ≤ C ρ² H₀⁴|z|⁴/(|h⁰|⁴ D²) ≤ C′ρ² on 0 < |z| ≤ δ₀, and at z = 0 by continuity. This is Step 3 of proof.md Theorem 1, redone for a general admissible pair. It uses parity only through the O(|z|³) and O(|z|⁴) remainders.

Step 3 (orientation). ∫ (2/π)|∂_z w⁰|²/(1+|w⁰|²)² = E/4π + I, where E/4π ≥ 1 is the energy and I = ±1 is a Jacobian integral. Step 2 and Step 5 below with δ = 0 show the left side is O(ρ²). So I = −1 for small ρ, which is the orientation needed in (I1).

Step 4 (core bound with displacement). In (I1), |(sin θ/2)(1 − w⁰²) + cos θ·w⁰|/(1+|w⁰|²) = |w|/(1+|w|²) ≤ 1/2 for the tilted coordinate w. With |x + y|² ≤ 2|x|² + 2|y|²,

e ≤ 2e⁰ + |δ|²/(4π) ≤ C″ρ² on |z| ≤ δ₀.

Step 5 (far field). On |z| ≥ δ₀, p ≥ c_δ₀ > 0, so in C¹: |h⁰| = p + O(ρ²), D = 2p + O(ρ²), w⁰ = ρq/(2p) + O(ρ³). Put κ = i δ̄_c sin θ/(2ρ). For δ_ρ as in the theorem, δ̄_c = (η − iλ)ρ/(π sin θ), so κ = (λ + iη)/(2π), and |δ| = O(ρ). The three pieces of the numerator of (I1) are: ∂_z w⁰ = (ρ/2)a + O(ρ³); (iδ̄_c/2)(sin θ/2) = (ρ/2)κ; and (iδ̄_c/2)(cos θ·w⁰ − (sin θ/2)w⁰²) = O(ρ²). So the numerator is (ρ/2)(a + κ) + O(ρ²), and the denominator is 1 + O(ρ²). Since a is bounded, e/ρ² → (1/2π)|a + κ|² uniformly on |z| ≥ δ₀.

Step 6 (limit). By Steps 4 and 5, limsup |T/ρ² − (1/2π)∫|a + κ|²| ≤ C″πδ₀² + (1/2π)∫_{|z|<δ₀}|a + κ|², and δ₀ is arbitrary (a is bounded by Lemma 1). Lemma 1 gives ∫|a + κ|² = J − 1 + (λ − 1)² + η². Item 3 follows from item 1. ∎

## 4. The mechanism, corrected

The conjecture in genellemeler.md said: the far field tilts to the equator, precesses with k·δ, and the constant term this adds cancels the mean of ∂_z(q/p), leaving (P/π)(J − 1) and |δ| = √(2Pr/a)/π. What survives and what changes:

1. **Cancellation of the mean: correct [P].** In the far field e/ρ² → (1/2π)|a + κ|², κ = iδ̄_c sin θ/(2ρ). The mean of a is fixed at −1/(2π) by the residue of q/p at the gap minimum (Lemma 1). A constant κ = 1/(2π) removes exactly the squared mean. The same least squares q minimises J and J − 1.
2. **Tilt to the equator: not forced at this order [P].** The constant is κ ∝ δ sin θ. Any θ in (0, π) with |δ| sin θ = ρℓ/(πa) gives the same limit (Theorem D, checked at 90, 60 and 30 degrees). The corrected law is |δ| sin θ → √(2Pr/a)/π.
3. **Why the optima still sit at 90 degrees [P identity, D asymptotics].** By (I2), in parity symmetric models the tilt costs exactly (|δ|² cos²θ/8π)∫(n⁰₁² + n⁰₂²) at fixed δ sin θ. The integral is 8πρ² log(1/ρ) + O(ρ²) (core 4ρ²|z|²/(|z|²+ρ²)² plus far field ρ²|q/p|²). So T(θ) − T(90°) = (ρ⁴/π²) cot²θ (log(1/ρ) + O(1)) = (2P²/π²) r² cot²θ log(1/r)(1 + o(1)). This is of order r² log(1/r), beyond the order r of the constant, but it is large compared with the leading term at accessible r, because (J − 1)/2π = 1.86e-4 is small: the ratio is about 540 ρ² log(1/ρ) cot²θ. That is why the optimiser lands on 90 degrees.
4. **Direction of δ [P].** In the frame of Theorem D (far field direction in the xz plane, q = z + …) the optimal δ is along y. It turns with the phase of q, so at leading order its direction is a free choice.
5. **Further terms at order r.** None in the class (H′) below **[C]**. The order r constant is (P/π)(J − 1) and nothing else.
6. **Size of the corrections [N].** The explicit family has T/r = κ + 0.42 r. The best C4 symmetric member has κ + 0.32 r. Breaking C4 (the displacement does break it) at relative order r lowers the r² coefficient below zero: the optimum has (T/r − κ)/r = −0.0157, −0.0197, −0.0245 at r = 0.0028, 0.001, 0.0003 (table in section 7). Three points are compatible with T/r = κ − r(0.004 log(1/r) − 0.007); I did not derive this form.

## 5. Conditional lower bound

**Hypothesis (H′).** (h_j, δ_j) with max|h_j| = 1, |deg n_j| = 1, r_j → 0, and:

1. δ_j → 0.
2. There are rotations R_j with R_j⁻¹h_j satisfying hypothesis (H) of proof.md section 3: R_j⁻¹h_j → (0, 0, f), f ≥ 0 with a single zero k₀, Hess f(k₀) positive definite, tangential part ρ_j q_j with q_j → q and Dq(k₀) invertible.

**Proposition L [C].** Under (H′), with Hess f(k₀) = a·I and |∂_z q(k₀)| = ℓ (both forced, as in Theorem 2),

liminf T(h_j, δ_j)/r_j ≥ (a/(πℓ²)) (J(q, f) − ℓ²/a²).

In normalised variables this is (P/π)(J − 1) for the limit pair, which need not be parity symmetric. So the best limit of T/r over (H′) sequences lies between the infimum of (P/π)(J − 1) over all normalised pairs (Proposition L) and the infimum over parity symmetric pairs (Theorem D). At range 1 the two agree **[C]**: by Lemma 2 a limit pair with finite J has p = p_A, and by the minimiser statement of section 6 the minimum over all q is attained at the odd q_b. Hence over (H′) sequences of range 1, inf liminf T/r = inf_A κ_disp(A).

Proof. Assume liminf finite and pass to a subsequence with T_j := T(h_j, δ_j) ≤ C r_j. The reflection ky → −ky, δy → −δy maps the class to itself and preserves T and r; as in proof.md it is used to fix the orientation, so that (I1) applies.

Step A (reduction). Write R_j = R_z(φ_j) R_y(θ_j) R_z(φ′_j). R_z(φ) commutes with R_z(k·δ), so T(R_z(φ)h, δ) = T(h, δ) and the left factor can be dropped. The right factor multiplies the tangential part of R_j⁻¹h_j by a phase, which is absorbed in q_j (hypothesis (H) is invariant under q → e^{iφ}q). Hence R_j = R_y(θ_j) without loss. Write h⁰_j = R_y(θ_j)⁻¹h_j = (ρ_j q_j, f_j).

Step B (core). Steps 1 to 6 of proof.md Theorem 2 use only: the energy bound, excess tending to zero on blown up discs, and C¹ convergence of the blown up maps on compact sets. Here the excess of ñ_j on any disc is at most 4πT_j → 0 and its energy is 4π(1 + T_j). In the blow up variable κ, ñ_j(k_j + λ_jκ) = R_z(k_j·δ_j + λ_j κ·δ_j) n_j(k_j + λ_jκ), and both k_j·δ_j and λ_jδ_j tend to 0. So the blown up ñ_j and n_j have the same C¹ limits on the sets where Theorem 2 uses them, and those limits are R_y(θ) applied to the limits of the untilted maps. Zero excess, values in a great circle, and jumping between antipodal points are rotation invariant notions, so Steps 3, 4, 5 apply verbatim to R_y(θ_j)⁻¹ applied to the limit. Conclusion as in Theorem 2: a·I = Hess f(k₀), Dq(k₀) conformal, and r_j ≤ (ρ_j²ℓ²/2a)(1 + o(1)).

Step C (far field). Fix δ₀ > 0 and Ω = {|k − k₀| ≥ δ₀}. On Ω, as in Step 5 of Theorem D, w⁰_j = ρ_j q_j/(2f_j) + O(ρ_j³) in C¹, and by (I1)

e_j = (2/π)(1 + O(ρ_j²)) |(ρ_j/2)(a_j + κ_j) + ρ_j ε_j|², a_j = ∂_z(q_j/f_j), κ_j = iδ̄_{c,j} sin θ_j/(2ρ_j),

where ε_j collects (iδ̄_{c,j}/2ρ_j)(cos θ_j w⁰_j − (sin θ_j/2) w⁰_j²) and the O(ρ_j²) remainder, so sup_Ω |ε_j| ≤ C(|δ_j| + ρ_j²) → 0. This is where δ_j → 0 is used. κ_j is an arbitrary complex number. Since min over κ of ∫_Ω |a_j + κ|² is V_Ω(a_j) = ∫_Ω|a_j|² − |∫_Ω a_j|²/|Ω|,

T_j/ρ_j² ≥ (1/2π)(1 − o(1)) ( √V_Ω(a_j) − ‖ε_j‖_{L²(Ω)} )₊² → (1/2π) V_Ω(a), a = ∂_z(q/f).

Step D. As δ₀ → 0: ∫_Ω a → principal value of modulus 2πℓ/a (Stokes, as in Theorem 2 Step 8), |Ω| → 4π², ∫_Ω|a|² → J(q, f). If J = ∞ (Lemma 2 says when), ∫_Ω a stays bounded, V_Ω → ∞ and T_j/r_j → ∞. So liminf T_j/ρ_j² ≥ (1/2π)(J − ℓ²/a²), and Step B converts ρ_j² into r_j. ∎

What (H′) leaves out: δ_j not tending to zero (for example a fixed half cell displacement with r → 0), far fields that are not asymptotically constant in direction, and all the degenerate cases already listed in proof.md section 5. For δ_j → 0 a non constant far field direction would need a non constant zero excess limit map of degree 0 on the punctured torus, which I expect to be impossible, but I did not prove it.

## 6. Exact reduced problem at range 1

Range 1, normalised: p = (A+1) − A(cos kx + cos ky) − (1−A) cos kx cos ky + s₁ sin kx (1 − cos ky) + s₂ sin ky (1 − cos kx). This is the general real range 1 polynomial with p(0) = 0, ∇p(0) = 0, Hess p(0) = I. Parity forces s₁ = s₂ = 0 in Theorem D. For s₁ = s₂ = 0 write p_A. Then p_A = 2(t² + u² + 2A t²u²)/((1+t²)(1+u²)) with t = tan(kx/2), u = tan(ky/2), so p_A is admissible for every A > 0, and P = max(2, 4A) (p_A is bilinear in cos kx, cos ky, so its maximum is at a corner: 0, 2 or 4A).

**Proposition 6 [P] (exact integral).** For q_b = (1−b)(sin kx + i sin ky) + b(sin kx cos ky + i sin ky cos kx) and A > 1/2, with h = √(2A−1), L = arctan(h)/h,

J(A, b)/π = j₀ + j₁ b + j₂ b²,

j₀ = [ (20A⁴ − 24A³ + 9A² − 2A + 2)/(12A) − 2A(A−1)² L ] / (2A−1)²,

j₁ = [ 2(4A³ − 7A² + 3A − 1)/(3A) − 4A(A−1) L ] / (2A−1)²,

j₂ = [ 2(3A² − 2A + 1)/(3A) + 4A(A−1) L ] / (2A−1)².

At A → 1/2 these tend to 23/40, −22/15, 32/15 (Proposition 1 of proof.md). For 0 < A < 1/2 the same formulas hold with L = artanh(√(1−2A))/√(1−2A), by analytic continuation in A (both sides are analytic in A > 0; I checked this case only numerically, at A = 0.3 and 0.45). The minimiser lies in A > 1/2, so the bounds below do not use it.

Proof (computer algebra: `exact_J_A.py`, exact symbolic arithmetic in sympy, no numeric identification; the result is cross checked against quadrature to 1e-10). With X = cos kx, Y = cos ky: p = α − βY, α = A+1−AX, β = A+(1−A)X, and |p∂_z q − q∂_z p|² = G(X, Y), a polynomial of degree 4 in Y (Im part: −(sin kx sin ky/2)(Y − X)(1 − A − b)). Expand G = Σ c_j(X)(α − βY)^j. The ky integral uses (1/2π)∫dy (α − β cos y)^(−m) = 1/S, α/S³, (2α²+β²)/(2S⁵), α(2α²+3β²)/(2S⁷) for m = 1..4, S² = α² − β² = (1−X)(2A+1−(2A−1)X). In the kx integral the substitution v² = (2A+1−(2A−1)X)/(1+X) turns the S terms into a rational function of v on (1, ∞) with denominator v⁶(v²+h²)(h²v²+1)⁴; the c₄ term is rational in tan(kx/2). Partial fractions and elementary integrals give the result; the terms in π/h cancel between the two parts. The script asserts the closed form and the A = 1/2 limits. ∎

**Minimiser in q [P].** b*(A) = −j₁/(2j₂), J_min(A)/π = j₀ − j₁²/(4j₂), and this is the minimum of J over all q with nine complex harmonics, q(0) = 0, ∂_z q(0) = 1, ∂_z̄ q(0) = 0 (not only over odd q). Proof. By Lemma 2, J is finite exactly on the affine subspace where the z² and z̄² coefficients of q at 0 vanish. There J is a convex quadratic, bounded below, so its minimisers form a nonempty affine subspace M. Three maps preserve p_A, the constraints and J: q(k) → −q(−k); q(k) → −i q(Rk) with R the rotation by 90 degrees (∂_z(f∘R) = i(∂_z f)∘R); q(k) → conj q(kx, −ky). They generate a finite group acting on M by real affine maps, so the average of an orbit is a fixed minimiser. A fixed point is odd, so q = α sin kx + β sin ky + γ sin kx cos ky + ε cos kx sin ky; the rotation forces β = iα, ε = iγ; the reflection forces α, γ real; the constraint gives α + γ = 1. That is q_b. ∎ Numerical cross check: the closed form and the general least squares of `kappa_disp.py` agree to 1e-10 at seven values of A.

**The constant.** κ_disp(A) = (P/π)(J_min(A) − 1) = 4A(j₀ − j₁²/(4j₂)) − 4A/π for A ≥ 1/2. Stationarity is

Φ(A, L) := d/dA [ A (j₀ − j₁²/(4j₂)) ] = 1/π, using L′ = (1/(2A) − L)/(2A−1),

with Φ = N_Φ/D_Φ rational in (A, L) with integer coefficients, N_Φ of degree 9 in A and 3 in L, and D_Φ = 2(2A−1)²(6A³L − 6A²L + 3A² − 2A + 1)². N_Φ is printed in full in `out_kappa_disp_exact.txt`. Root and values (60 digit arithmetic), with κ_disp″(A*) = 0.8002:

| quantity | value |
|---|---|
| A* | 0.6546932706240640158407168890211141974742 |
| b* | 0.3113120493777526678965839230621195880468 |
| J* − 1 | 0.001166898687160705859071321852486798306945 |
| κ_disp = (4A*/π)(J* − 1) | 0.0009727049967617113696440926214580803188265 |
| √(8A*)/π (= lim of abs(δ)/√r at 90 degrees) | 0.7284740055886882819729930899880222161107 |

**Is A* algebraic, is κ_disp a closed form?** Answer: no closed form found, and none should be expected.

1. A* is defined by one equation that mixes three kinds of numbers: rational functions of A, the arctangent L(A), and 1/π (the "1" of J − 1 carries no factor π while J does).
2. **[N]** `mpmath.findpoly` finds no integer polynomial of degree ≤ 10 and coefficients ≤ 10⁴ for A* or for κ_disp, and PSLQ finds no small integer relation with 1, π, 1/π, π², log 2, √2, √3.
3. **[D]** If A* were algebraic, then h = √(2A*−1) would be algebraic, arctan(h) would be transcendental (Lindemann), and Φ(A*, arctan(h)/h)·π = 1 would be a nontrivial algebraic relation between π and arctan(h), that is between log(−1) and log((1+ih)/(1−ih)). Baker's theorem excludes only linear relations, and this one is not linear in L. Schanuel's conjecture excludes it. So transcendence of A* is expected and unproven.
4. κ_disp is an explicit elementary function of A*. Given item 3 I do not expect a simpler form.

**An explicit certified bound [P].** Take h = 5/9, A = 53/81, b = 5/16. The pair is admissible and Proposition 6 gives J/π in closed form (rational plus rational times arctan(5/9)); J/π = −23418751/515160000 + (323141/450000) arctan(5/9), and

(4A/π)(J − 1) = −212/(81π) − 23418751/196830000 + (17126473/9112500) arctan(5/9) = 0.000978505.

So, with Theorem D, limsup T*(r)/r ≤ 0.000978505 is proven with fully explicit numbers. Using A*, b* (real numbers defined by the equation above) gives limsup T*(r)/r ≤ 0.000972705.

**Global minimality.** By Lemma 2 the reduced functional is +∞ for (s₁, s₂) ≠ 0, so the minimisation over the three parameter family is exactly the minimisation of the one variable function κ_disp(A), A > 0 (equal to (2/π)(J_min(A) − 1) for A ≤ 1/2) **[P]**. That A* is its global minimiser is numerical **[N]**: on a scan of [0.15, 5) with step 0.005 the closed form has one local minimum, κ_disp(0.5) = 0.009214, κ_disp(0.65) = 0.000981, κ_disp(0.7) = 0.001824, and κ_disp″(A*) = 0.8002. On the grid 384 the scan of `kappa_disp_scan.py` shows a curvature of 14.44 in s₁ and s₂ at A*; that number is the grid artifact described after Lemma 2.

**By-product for the same site constant [C, N].** The same reduction applies to proof.md: in the class (H) at range 1, a limit pair with finite J has p = a·p_A, the best q is q_b, and Theorem 2 gives liminf T/r ≥ κ_same(A) := max(2, 4A)·J_min(A)/π, an explicit function of one variable. On [0.15, 5) its minimum is at the kink A = 1/2 with value 31/48, with one sided slopes −0.115 (left, P = 2) and +1.176 (right, P = 4A) (`kappa_disp_exact.py`, block 7). So item 2 of proof.md section 5 (global minimum of the reduced problem equal to 31/48) reduces to the monotonicity of an explicit function on each side of 1/2, checked numerically here and not proven. The three parameter scan of `kappa_scan.py` is not needed for it.

## 7. Numerical checks

All by the new scripts; existing files were not modified. T is computed three ways: finite differences of ñ from the 27 coefficients (`offset_check.fd_T`, imported), analytic derivatives with the positive form of Lemma 0, and identity (I1).

**Identities (`disp_family.py`, block 1 and 4).** Pair (A*, b*).

| ρ, θ, δ | fd | analytic | (I1) |
|---|---|---|---|
| 0.3, 90°, (0, ρ/π) | 1.4677458873e-4 | 1.4677458920e-4 | 1.4677458920e-4 |
| 0.3, 60°, (0, ρ/(π sin θ)) | 5.1775647815e-4 | 5.1775647897e-4 | 5.1775647897e-4 |
| 0.3, 35°, 0.6 of optimum | 3.2449749464e-3 | 3.2449749473e-3 | 3.2449749473e-3 |
| 0.3, 70°, (0.07, −0.04) | 3.3783343897e-2 | 3.3783343898e-2 | 3.3783343898e-2 |

Lemma 0 (quadratic in δ): three displacements at ρ = 0.1 reproduce T(0) + δ·∫j/4π + |δ|²∫(n₁²+n₂²)/8π to 12 digits. Lemma 1: ∫∂_z(q/p) = −6.2831855 on a 1536 grid (−2π = −6.2831853). (I2): T(θ) − T(90°) equals the formula to 7 digits at θ = 60 and 30 degrees for all six ρ.

**Theorem D (block 2).** Pair (A*, b*), (J − 1)/2π = 1.857177e-4, (P/π)(J − 1) = 9.72705e-4. min|h| = ρ²/2 and max|h| = P − ρ²/2 at every ρ.

| ρ | r | T/r, θ = 90° | (T/ρ² − (J−1)/2π)/ρ² | T/r, θ = 60° | T/r, θ = 30° | best δ·π sin θ/ρ at 90° |
|---|---|---|---|---|---|---|
| 0.4 | 3.15e-2 | 1.4123e-2 | 0.01622 | 4.507e-2 | 2.927e-1 | 1.01266 |
| 0.2 | 7.70e-3 | 4.2867e-3 | 0.01598 | 1.626e-2 | 1.121e-1 | 1.00315 |
| 0.1 | 1.91e-3 | 1.8018e-3 | 0.01590 | 5.952e-3 | 3.916e-2 | 1.00078 |
| 0.05 | 4.78e-4 | 1.1785e-3 | 0.01576 | 2.516e-3 | 1.322e-2 | 1.00019 |
| 0.025 | 1.19e-4 | 1.0236e-3 | 0.01558 | 1.434e-3 | 4.719e-3 | 1.00005 |
| 0.0125 | 2.98e-5 | 9.8526e-4 | 0.01538 | 1.107e-3 | 2.081e-3 | 1.00001 |

The fourth column is flat, so T/ρ² − (J−1)/2π = O(ρ²) and the limit is confirmed without eyeballing T/r (the correction is larger than the limit until ρ ≈ 0.1 because J − 1 is small). The 60 and 30 degree columns converge to the same limit, slower, by the r² cot²θ log(1/r) term of (I2). The last column uses Lemma 0 and tends to 1 like ρ².

**Displacement dependence (block 3).** T/r at ρ = 0.2, 0.1, 0.05, 0.025 against the predicted limit (P/π)(J − 1 + (λ−1)² + η²):

| λ, η | T/r | predicted |
|---|---|---|
| 0, 0 (same site) | 0.81863, 0.82886, 0.83268, 0.83397 | 0.83455 |
| −1, 0 | 3.25149, 3.30744, 3.32653, 3.33265 | 3.33530 |
| 0.5, 0 | 0.20915, 0.20889, 0.20913, 0.20928 | 0.20937 |
| 1, 1 | 0.81354, 0.82757, 0.83236, 0.83389 | 0.83455 |

**Other pairs (block 5).** (A, b) = (1/2, 11/32): T/r = 0.011303, 0.009656, 0.009302, 0.009230, predicted 31/48 − 2/π = 0.009214. (53/81, 5/16): 0.004292, 0.001808, 0.001185, 0.001030, predicted 0.000979. (0.8, 0.2): 0.048676, 0.045941, 0.045329, 0.045196, predicted 0.045162.

**Saved optima (`disp_optima.py`, reads out_offset_r*.npy).** Quantities extracted from the 27 coefficients without using the theory: tilt of the far field, Hessian scale a and A_eff of the far field component, ρℓ = |∂_z m|, b_eff.

| r | T/r | tilt (deg) | abs(δ) sin θ · πa/(ρℓ) | min abs(h) · 2a/(ρℓ)² | A_eff | b_eff | Hessian anisotropy | abs(δ)/√r | √(2P/a)/π |
|---|---|---|---|---|---|---|---|---|---|
| 0.1261 | 5.36e-4 | 90.00 | 1.1591 | 1.1585 | 0.6159 | 0.3115 | 0.092 | 0.7170 | 0.6658 |
| 0.0494 | 6.73e-4 | 90.00 | 1.0623 | 1.0623 | 0.6364 | 0.3109 | 0.039 | 0.7226 | 0.7011 |
| 0.0161 | 8.19e-4 | 89.82 | 1.0203 | 1.0204 | 0.6474 | 0.3110 | 0.013 | 0.7258 | 0.7186 |
| 0.00676 | 8.88e-4 | 89.82 | 1.0085 | 1.0086 | 0.6512 | 0.3111 | 0.0056 | 0.7271 | 0.7241 |
| 0.00282 | 9.28e-4 | 89.82 | 1.0035 | 1.0036 | 0.6530 | 0.3112 | 0.0023 | 0.7278 | 0.7265 |
| predicted limit | 9.727e-4 | 90 (subleading) | 1 | 1 | 0.654693 | 0.311312 | 0 | 0.728474 | 0.728474 |

Also: δ equals −∫j/∫(n₁²+n₂²) to 1e-8 relative in every file (Lemma 0), the non conformal part of Dm is 0.0012 at the smallest r, and the parity odd part of the far field component is below 1e-5 relative. The tilt 89.82 on the continuation branch is within what (I2) allows for an optimiser tolerance: cos² = 1e-5.

**Approach to the limit (`disp_subfamily.py`, `disp_subfamily2.py`).** All values are upper bounds on T*(r).

| r | C4 symmetric family, T/r | (T/r − κ)/r | parity symmetric family, T/r | (T/r − κ)/r | 27 parameters (offset_cont) |
|---|---|---|---|---|---|
| 0.0161465 | 5.7390e-3 | +0.295 | not run | | 8.18655e-4 |
| 0.0028178 | 1.8767e-3 | +0.321 | 9.28391e-4 | −0.0157 | 9.28369e-4 |
| 0.001 | 1.2958e-3 | +0.323 | 9.52980e-4 | −0.0197 | |
| 0.0003 | 1.0691e-3 | +0.321 | 9.65346e-4 | −0.0245 | |
| 0.0001 | 1.0045e-3 | +0.318 | not run | | |

The C4 symmetric optimum has A − A* = −2.2 r, b − b* = +0.2 r, μ/(ρ²/2) − 1 = 1.27 r, |δ|π/ρ − 1 = 0.83 r. In the parity symmetric family the Hessian anisotropy p_yy/p_xx − 1 is 1.66 r, the effective A is A* − 0.6 r to A* − 0.8 r, and |δ|/√r = 0.727756, 0.728158, 0.728357 at the three r values (limit 0.728474). The 11 parameters are the even harmonics of the far field component and the odd harmonics of the tangential part, tilt fixed at 90 degrees, δ from Lemma 0.

## 8. Not done, failed, or weaker than asked

1. No unconditional lower bound. Proposition L needs (H′), in particular δ_j → 0 and a constant far field direction, and it inherits the unreviewed status of proof.md Theorem 2. "T*/r → κ_disp" therefore stays: upper bound proven, lower bound conditional, global minimality of the reduced problem numerical.
2. The law |δ|/√r → √(8A*)/π for the true optimum is not proven. Theorem D fixes only |δ| sin θ. The selection of 90 degrees is an exact identity only for parity symmetric models; for general models I gave no argument beyond the size of the r² log(1/r) penalty.
3. No closed form for A* or κ_disp, and no proof of transcendence.
4. The second order term of T*(r) (negative, of size about 0.02 r², growing slowly) is measured, not derived.
5. In `disp_subfamily2.py` plain BFGS stalled twice along a soft direction (A is coupled to the core matching, and the landscape has condition number of order 1/r). The first two versions gave T/r too high by 1e-7 to 4e-7 at r ≤ 0.001 and a wrong trend for the effective A. The final version uses core matched variables and a finite difference Hessian as preconditioner. The rows are upper bounds in any case. r = 1e-4 and below were not run in this family (one call would exceed the ten minute limit).
6. The remark on u_id (Weierstrass zeta) is hand derived; only ζ(π) = 1/4 is checked numerically.
7. The existing three parameter scans (`kappa_disp_scan.py`, `kappa_scan.py`) integrate a logarithmically divergent quantity for s ≠ 0 (Lemma 2). Their reported minima at s = 0 are correct, their curvature in s is not meaningful. I did not edit those files or the notes that cite them.
8. Range dependence of κ_disp, more orbitals and other lattices were not touched.

## 9. Files

| file | content |
|---|---|
| `disp_theory.md` | this note |
| `exact_J_A.py`, `out_exact_J_A.txt` | exact J(A, b), symbolic (about 1 minute) |
| `kappa_disp_exact.py`, `out_kappa_disp_exact.txt` | A*, b*, κ_disp, stationarity equation, closed form search, explicit instance, grid dependence in (s₁, s₂), same site by-product (10 seconds) |
| `disp_family.py`, `out_disp_family.txt` | identities (I1), (I2), Lemma 0, Lemma 1, Theorem D (about 1 minute) |
| `disp_optima.py`, `out_disp_optima.txt` | saved optima against the theory (10 seconds) |
| `disp_subfamily.py`, `out_disp_subfamily.txt` | C4 symmetric optimum down to r = 1e-4 (2 minutes) |
| `disp_subfamily2.py`, `out_disp_subfamily2.txt`, `out_disp_subfamily2_r*.npy` | parity symmetric optimum, one r per call (1 to 6 minutes each) |
