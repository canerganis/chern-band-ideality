I found **no error in the statements or proofs of Theorem (b), (c), or (d)**. All eleven neck constants, \(C_0\), and \(\varepsilon_0\) match the source and suffice for the inequalities where they are used. I found one overbroad domain statement, one incorrect explanation of the core contribution, and one sign error in the prose describing the rescaled matrix. None enters the proof of a theorem.

Line references below use **App** for `paper/app_three_band.tex`, **Source** for `proof_three_band.md`, and **Main** for `paper/main.tex`.

## A. Errors that change or break the proved mathematics

None found. The three steps I trust least, in descending order, are:

1. **The cancellation in \(\partial_{\bar z}U_3\)** — App 158–164, Source 267–273. Losing a conjugation here would alter the core profile. I checked it independently. Set \(A=1-\cos k_x\), \(B=1-\cos k_y\). Then
   \[
   \mu|q|^2-2m\gamma=2\mu AB.
   \]
   In particular its modulus is at most \(\mu |k|^4/8\), stronger than the \(\mu |k|^4/3\) used in both files. The other leading term has the phase \(q/\bar q\) printed in both versions.

2. **The third squared minor and the denominator error** — App 184–208, Source 287–307. This is where a lost factor of \(X\) could destroy uniformity in \(\rho\). The mixed-minor error is bounded by \(c_{10}X\lambda^2=c_{10}\rho^2X^2\). The denominator contributes at most \(10c_7\rho^2[X/(1+X)]\mu^2/16\). These give the printed \(4c_{11}+(5/8)c_7\mu^2\).

3. **Removing the puncture after taking the far-field limit** — App 222–238, Source 313–327. Uniform convergence on each \(K_\varepsilon\) alone would leave open the possibility of divergent mass near zero. The proof first uses \(\varepsilon=\varepsilon_0\) to bound \(\limsup J/\rho^2\), then uses the same estimate to bound every \(I(\varepsilon)\) uniformly. This justifies monotone convergence before the final \(\varepsilon\downarrow0\) limit. At the other three zeros of \(q\), the far chart divides by \(N\to D_0=2(\kappa-1)m^2>0\).

## B. Discrepancies and incorrect statements outside the theorem proofs

4. **The core-domain gloss can be read as a false extension of Lemma 8.** Source 221–225 states the bound on “\(0<|k|\le\varepsilon_0\)” and then says it holds “in the core (\(\lambda\le R\rho\)).” App 114–120 retains the lemma’s domain but adds “**For any \(R>0\)** and \(\delta\le\varepsilon_0\).” With that quantifier, the entire core need not lie in the disc. This matters: at \(k=(\pi,\pi)\) the far-density coefficient is \(1/[32(\kappa-1)\mu^2]^2\), which diverges as \(\kappa\downarrow1\) at fixed \(\mu\), whereas the displayed \(C_0\) stays bounded. **Fix:** write “On \(0<\lambda\le\varepsilon_0\), the same estimate applies both for \(\lambda\le R\rho\) and for \(R\rho\le\lambda\le\delta\le\varepsilon_0\).” The formal lemma already has the correct domain.

5. **The explanation of the \(\mu^2/6\) term is wrong in both files.** App 220 and Source 309 both say “the only term of the numerator that is not \(O(\rho^2(1+X)^2)\) is \(M\), the derivative of the factor \(1-t\).” The numerator in App 146 / Source 257 contains squared minors. At \(X=1\), both \(|\partial_{\bar z}U_3|^2\) and \(|U_2\partial_{\bar z}U_3-U_3\partial_{\bar z}U_2|^2\) tend to \(\mu^2/16\). Also, \(M\) is only the leading part of \((2m/\bar q)\partial_{\bar z}(1-t)\). **Fix:** say “The leading part \(M\) contributes to two squared minors. Their combined model numerator is \(M_0^2(1+X)\).” That is the expression actually integrated in App 189–205 / Source 291–305.

6. **The rescaled matrix is described with the wrong off-diagonal signs.** Source 342 abbreviates its entries as “\(m(\rho x)/\rho,\ q(\rho x)/\rho\) and \(1\).” App 271 expands this to “\(q(\rho x)/\rho\), its conjugate, and \(1\),” while correctly specifying the diagonal signs. The actual entries are \(H_{31}/\rho=-q(\rho x)/\rho\) and \(H_{13}/\rho=-\bar q(\rho x)/\rho\), by Source 9 / Main 317–320. App 273 and Source 342 both display the **correct** limiting matrix, and \((1,\xi,0)\) is its zero eigenvector. **Fix:** put both minus signs in App 271.

7. **The citation for the spectrum of \(L\) needs an algebraic qualification.** App 275 says “Lemma `lem:3char` with \(m=0,\rho=1\).” Source 342 says “Lemma 2 with \(m=0,\rho=1\).” In the lattice family of Main 317, \(m(k)=0\) forces \(q(k)=0\), whereas \(L(x)\) has \(q=\xi\) for arbitrary \(x\). The determinant **identity** in Main 689–698 applies algebraically to independent matrix entries, so the spectrum is correct. **Fix:** write \(\det(E-L)=E(E^2-1-|\xi|^2)\) directly, or say explicitly to substitute \(m=0,\ q=\xi,\ \rho=1\) into the polynomial identity.

8. **The numerical remark after Proposition 2 was omitted.** Source 181 gives \(2m/D_0=1/[2(\kappa-1)\mu]=5/9\) at \((\pi,0)\) and \((0,\pi)\) for \((\mu,\kappa)=(0.3,4)\), and labels the location of the supremum numerical. App 80–85 goes directly from the proof to part (b). The omission removes an exact example as well as its numerical interpretation. **Fix:** restore the remark if “exactly the mathematics of the source” includes examples, retaining the qualification on the maximizing location.

## C. Minor points, patches, and verification

9. **The signed Chern number comes from the proof of (a).** Source 13 states \(C=-1\). Main 329 states only \(|C|=1\), and Main 754 proves \(C=-1\). App 9 correctly cites the *proof* of (a), but App 91 and 284 shorten the attribution to “Theorem … (a)” when using \(T=(2/\pi)\int e_{\bar z}\). **Fix:** use “the sign computation in the proof of (a)” consistently. The sign of the excess density itself is correct. The omitted comparison with the opposite sign printed by `three_band.py` in Source 31–35 has no role in the paper proof.

10. **Both applicable review patches are merged.** Source 165 specifies “\(2m/0=+\infty\),” reproduced at App 61–63. App 64 also uses \(\sup_{k\ne0}\), correcting the undefined quotient in the source summary at line 15 and agreeing with its formal statement at line 166. Source 340 specifies \(\rho_3\in(0,\min(\rho_1,\pi/2)]\), reproduced at App 264 and used at 275–279. The further restriction to \([0,\min(\rho_2,\rho_3)]\) in Source 350 belongs to **Corollary 5**, where the same member must realize both the gap ratio and the concentration bound. App 246 claims only Corollary 4 there. No patch or IVT step is missing from that argument.

11. **The added projector calculation and concentration-radius conclusion are valid.** Source 342–346 invokes scaling invariance and concludes \(Q(Kr)\ge\pi\). App 22 supplies the projector identity proving scaling invariance, and App 282 adds \(\lambda_\pi\le Kr\). Main 665–669 defines the same concentration function and proves the continuity needed for that implication. In fact the centered disc in App 266 already gives \(\lambda_\pi\le2\rho\le Kr\). The limit of its energy is \(4\pi\int_0^2 s(1+s^2)^{-2}\,ds=8\pi/5\). No correction needed.

12. **“Measured supremum” should be “largest sampled value.”** App 220 repeats Source 309’s “measured supremum … \(0.018\).” Source 384–392 describes a finite polar grid and reports \(0.0182\) in the final columns. Its table labels the sampling radius \(\varepsilon_0=1.0\); the *proved* \(\varepsilon_0\) for this parameter pair is \(0.604489900\). **Fix:** say “the largest sampled value was about \(0.0182\)” and distinguish the grid radius from the analytic cutoff. The numerical observation is unused.

13. **Constant audit.** I compared App 114–117, 123–208 and the duplicate list at 212–217 with Source 219–307. All definitions agree. The following independent evaluation at \((\mu,\kappa)=(0.3,4)\) also checks the duplicate list against the running proof.

   | Constants | Recomputed values, in order |
   |---|---|
   | \(c_1,c_2,c_3,c_4,c_5\) | \(0.45,\ 2.95,\ 1.275,\ 2.45,\ 0.25875\) |
   | \(c_6,c_7,c_8,c_9\) | \(1.233333333\ldots,\ 1.368333333\ldots,\ 2.3467640625,\ 2.7\) |
   | \(c_{10},c_{11}\) | \(9.18046265625,\ 20.22972671875\) |
   | \(C_0,\varepsilon_0\) | \(80.995875625,\ 0.6044898998\ldots\) |

   The potentially tight roundings are in the safe direction: \(2(1+15/16)=31/8<4\) in (B6), \(4\sqrt{3/2}+3/4<6\) in (B7), and \(4\sqrt{3/2}<5\) in (B8). The denominator factor in (B11) is \(4(5/2)=10\). In Proposition 2, \(1-\cos(1/\sqrt2)>0.239\) and \(1/0.239<4.2\). The core integral gives \(B(3,2)=1/12\), hence \((2/\pi)(\pi\mu^2/12)=\mu^2/6\). The cutoffs \(c_\kappa,\rho_1\), the choice \(C_1=2c(W_0+2\rho_1)^2\), and \(K=\max(1,2(W_0+2\rho_1))\) agree with Source 11, 336 and 340 and satisfy the inequalities for which they are used.

14. **The printed numerical examples reproduce.** App 257, Source 338 and Main 342 give the same values. Independent midpoint quadrature with grid refinement and extrapolation gave \(c(0.3,4)\approx0.4511652660\) and \(c(1,2)\approx0.7267255906\). For an independent width check, at fixed \(m\) the largest \(|q|^2\) occurs when \(\cos k_x=\cos k_y\); this simultaneously maximizes the upper block eigenvalue and minimizes the lower one at that \(m\). A one-dimensional scan gave \(W_0\approx6.01334818\) and \(12\), respectively. The products round to \(16.314\) and \(104.65\). These checks are numerical. No file was modified.


hook: Stop
hook: Stop Completed