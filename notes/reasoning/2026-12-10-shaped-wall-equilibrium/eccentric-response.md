# A pressure-bearing equilibrium with cancelling sheet currents on the eccentric branch

On the prescribed N-220 outer wall, the eccentricity can balance the transverse bending force in the two-interface model. One sufficient parameter order is to fix the outer vacuum gap at \(R-b=10^{-3}\) in units \(R=1\), choose a sufficiently thin intervening plasma layer \(b-a>0\), then choose a sufficiently small nonzero poloidal period \(2\pi K\). Both interfaces have positive-pressure plasma on their inner side, the outermost region is vacuum, and the outer meridional circulation is exactly zero. The resulting core pressure can be arbitrarily small. The construction below is an analytic perturbation argument, with the fixed-domain shape regularity of the companion free-boundary proof as a hypothesis. It gives neither a nominal operating pressure nor the original core winding targets. [Straight equilibria, shape linearization and centered obstruction](neutralized-sheets.md) · [Free-boundary shape map](ift-check.md)

## The reduced force

Use \(A_c=A_o=A>0,\ A_s=0\) and middle one-form \(K\,d\theta_d\), where \(\theta_d\) is polar angle around their common center \(d\). In the unbent reference, the radii \(a,b\) about \(d\) enclose the two moving interfaces, inside the circle of fixed radius \(R\) about zero. All \(|d|<R-b\) are exact straight equilibria. For \(p_o=0\), the selected constants are
\[
 2\mu_0p_s=A^2-K^2/b^2,\qquad 2\mu_0p_c=K^2(a^{-2}-b^{-2}).
\]
Write the residual on each moving interface as the outer minus the inner total pressure in magnetic units. Pair it with a unit physical translation, with true interface area. For scalar functional and vector force alike, use longitudinal average and divide the cross-sectional integral by \(\pi\). Then \(\int\cos^2\theta\,d\theta/\pi=1\). A primitive for the **negative** residual is the shape functional
\[
 J=\frac{1}{2\pi^2}\sum_i\int_{\Omega_i}
       \left(\mu_0p_i+\tfrac12|B_i|^2\right)\,dV
\]
over one cell, with the harmonic one-form periods fixed. Indeed the first variation of the exact potential contributes zero by harmonicity and tangency, and the moving boundary contributes its local energy density. One can extend a closed representative of each cohomology class into a moving collar to carry out this calculation. Stationarity against the complementary graph displacements makes the derivative of the reduced \(J\) equal the remaining center force with the same minus sign. The exterior wall is kept fixed when differentiating in \(d\).

Let \(U_K(d)\) denote the second-order-in-wall-amplitude reduced residual at zero bend, and \(V_K(d)\) its first bend derivative without wall shaping. All first-order N-220 wall modes have longitudinal index \(n\ne0\), hence their first-order translation projection is zero at **every** center. For \(g_\kappa=dx^2+dy^2+(1+\kappa x)^2dz^2\), the companion bend calculation gives, in these physical translation coordinates,
\[
 V_K(d)=-\left[A^2(b^2-a^2)+K^2\log(b/a)\right]e_x .
 \tag{1}
\]
To check independence of \(d\), write \(x=d_x+r\cos\theta_d\). The axial-field strength derivative proportional to \(d_x\) is constant on each interface, so its pairing with either translation is zero. The correction to the middle poloidal form uses the derivative of \(x\) along the circular field, which is unaffected by \(d\). Both its radial ODE and its two Neumann conditions are the concentric ones in translated coordinates. The exterior axial form stays harmonic on its eccentric, longitudinally invariant annulus. The variation of the translation weight multiplies zero base stress residual. Formula (1) thus uses the same force normalization at every center.

## A mixed scalar problem determines the pinning sign

First set \(K=0\) for the **forced nonzero longitudinal modes**. In the core the free stress law gives zero first-order potential on its boundary and hence throughout the core. In the exterior the free stress law gives zero Dirichlet trace on the displaced circle of reference radius \(b\). For a wall mode \(h\), the exterior first-order potential \(\phi\) has outer Neumann value \(g=A\partial_z h\), with no change in the wall recipe. Its longitudinal-\(n\) cross-sectional equation on the eccentric annulus is \((-\Delta_\perp+n^2)\phi=0\). Its inner normal derivative determines the first-order displacement of that free interface. The middle field is zero in this limiting auxiliary problem.

Let \(E(d)\) be the normalized Dirichlet energy of this exterior first-order solution, including its longitudinal derivative. Then
\[
 U_0(d)=\tfrac12\nabla_d E(d).
 \tag{2}
\]
For a direct check, in each axial-field region of the actual flat periodic geometry write \(B^\flat=A\,dz+d\chi\). Harmonicity gives \(\int(A\,dz+d\chi)\cdot d\chi=0\), so the magnetic energy is \(A^2\operatorname{Vol}/2-\int|d\chi|^2/2\). At \(K=0\) the pressure term makes the volume coefficient identical in all three regions, and the full wall volume is independent of the center. The core's \(\chi\) has zero first-order coefficient. The center-dependent second-order value of \(J\) is precisely \(-E/2\). This also removes possible direct contributions of the second-order wall graph or the unknown second-order free graphs to (2).

Different longitudinal frequencies are orthogonal in \(E\). N-220 has one signed angular harmonic \(j\) per positive longitudinal frequency \(n\). Rotating \(d\) rotates one such wall harmonic by a unit complex phase, which preserves its quadratic energy. Thus \(E(d)\) is an even radial function for this finite packet, regardless of its individual phases.

For one real travelling harmonic, write its outer derivative as \(\operatorname{Re}(g e^{i(j\theta-nz)})\). Let \(w\) be its concentric radial solution with \(w(b)=0,\ w'(R)=g\), and let \(W_k\) solve the same radial equation of angular order \(|k|\) and longitudinal frequency \(n\) with \(W_k(b)=1,\ W'_k(R)=0\). Set \(L_k=-W'_k(b)\). With complex amplitudes in the normalization above, the contribution of this mode to the linearization \(DU_0(0)\) is \(H_{jn}\operatorname{Id}\), where
\[
 H_{jn}=b|w'(b)|^2
 \left[\frac1{2b}-\frac{L_{j-1}+L_{j+1}}4\right].
 \tag{3}
\]
To derive (3), displace the reference circle a distance \(t\) along \(x\). Its polar equation about zero is \(r=b+t\cos\theta-t^2\sin^2\theta/(2b)+O(t^3)\). In \(\phi=\phi_0+t\phi_1+t^2\phi_2+\cdots\) the first Dirichlet trace at \(b\) is \(-w'(b)e^{ij\theta}\cos\theta\). The outer derivative is zero for the correction terms. Thus \(\phi_1\) is the sum of \(-w'(b)W_{j\pm1}/2\) on the two shifted orders. At second order the trace is
\[
 -\cos\theta\,\partial_r\phi_1+
 \big[\sin^2\theta\,w'(b)/(2b)-\cos^2\theta\,w''(b)/2\big]e^{ij\theta}.
\]
Since \(w''(b)=-w'(b)/b\), its order-\(j\) coefficient is \(w'(b)[1/(2b)-(L_{j-1}+L_{j+1})/4]\). Only that order contributes to the outer work \(E\). The radial Wronskian gives \(R g\,W_j(R)=b w'(b)\). Substitution gives \(E(t)=E(0)+H_{jn}t^2+O(t^4)\) per mode, as claimed. The fixed-domain derivation explicitly handles the translated boundary's second normal variation. A general reference develops the related Hadamard calculus for Neumann boundary problems. [Suzuki and Tsuchiya](https://arxiv.org/abs/2210.00693)

There is a simple strict certificate for all 26 original modes. The maximum principle gives \(0<W_k\le1\). Integration of its ODE yields
\[
 0\le b L_k=\int_b^R(n^2r+k^2/r)W_k(r)\,dr
       \le(R-b)(n^2 R+k^2/b).
\]
With \(R=1,\ b=999/1000,\ n\le26,\ |j\pm1|\le3\), one has \(b(L_{j-1}+L_{j+1})\le 2(676+9/b)/1000<1.371\). Equation (3) thus gives \(H_{jn}>0.157\,|w'(b)|^2\) whenever the mode is forced. The identity for the Wronskian shows that \(g\ne0\) implies \(w'(b)\ne0\). Consequently \(H=\sum H_{jn}>0\), directly for the prescribed N-220 packet. This certificate uses the thin *outer vacuum gap*. The freely chosen *middle plasma thickness* \(b-a\) enters a different step.

## Passage to nonzero current without an inverse at the zero-field shell

Fix \(b,R\) as above. At \(K=0\), (2) is independent of \(a\) and \(U_0(d)=H d+O(|d|^3)\). For any fixed bend factor \(\lambda>0\), including \(2^{37}\), the reduced equation
\[
 U_0(d)=\lambda A^2(b^2-a^2)e_x
 \tag{4}
\]
has a small simple nonzero root \(d_0=(\lambda A^2(b^2-a^2)/H)e_x+O((\lambda A^2(b^2-a^2))^3)\) whenever \(b-a>0\) is chosen sufficiently small. Choose it once so that \(|d_0|<(R-b)/4\) and \(DU_0\) is positive definite on a closed neighborhood of \(d_0\). The implicit function theorem in (4) uses only the mixed scalar exterior problem and its positive \(H\).

Keeping this \(a<b\) fixed, one has \(U_K\to U_0\) in \(C^1\) on the closed neighborhood as \(K\to0\). Here the singular zero-frequency graph inverse at \(K=0\) can be avoided. To see this, fix any of the finitely many forced \(n\ne0\). In circle coordinates centered at \(d\), write the linear forced interface system for the pair of displacements \(v\) as
\[
 [T_0(d)+K^2 M]v_K=f(d).
 \tag{5}
\]
The two axial-guide Neumann energies on the core and exterior form \(T_0\), acting on displacements through \(inA\). The middle annular Neumann energy and two radial-strength derivatives form \(K^2M\), independent of \(d\) for these jointly translated circles. The exterior wall forcing \(f\) is independent of \(K\). For fixed \(n\ne0\), \(T_0\) is uniformly coercive in the pair \(H^{-1/2}(S^1)\) norm on this compact center set. The screened Dirichlet energy is equivalent to the \(H^1\) norm. A bounded right inverse of the trace on each interface proves the corresponding Neumann lower bound, uniformly below the chosen wall clearance.

The full left side in (5) retains, for all sufficiently small \(K\), this weaker \(H^{-1/2}\) coercivity. For \(|m|\ge1\), the annulus-plus-surface quadratic form is bounded below by
\[
 -\frac{K^2}{a^2}\,\frac{n^2b^2}{m^2+n^2b^2}\,|v_{a,m}|^2
\]
by the one-dimensional comparison with zero longitudinal frequency. The \(m=0\) negative local term is bounded by \(K^2|v_{a,0}|^2/a^2\). Thus a fixed fraction of the core axial lower bound absorbs all negative terms for small \(K\). This estimate uses the annular Fourier expansion about \(d\), where both annular faces are still concentric. The exterior quadratic form may mix the angular indices, and its uniform positive lower bound remains available independently. [Annular quadratic form and comparison estimate](neutralized-sheets.md)

The auxiliary solution \(v_0(d)\) is smooth, with all its fixed-order spatial and center derivatives bounded on that compact set. The equation for \(v_K-v_0\) has right side \(-K^2 Mv_0\), uniformly \(O(K^2)\) in \(H^{1/2}\). Hence the difference is \(O(K^2)\) in \(H^{-1/2}\). Translating the inner collars with their circles gives a fixed-domain outer Neumann form \(T_0(d)\) smooth with all needed center derivatives as operators \(H^{-1/2}\to H^{1/2}\). This also follows from the \(H^1\) variational problem for \(-\Delta+n^2\), the smooth coefficient pullback and the trace theorem. Differentiate the difference equation once and twice. The term \(M\) has zero center derivative, and terms containing a derivative of \(T_0\) are bounded by the preceding estimate. This proves the same \(O(K^2)\) bound through two center derivatives. These constants can depend on \(b-a,R-b,n\). In particular, no estimate uniform in the middle thickness is being used.

Only first-order forced sectors enter the second-order stationary value of \(J\), because the base residual vanishes. A quadratic stationary value equals its displacement-independent term plus one half of the linear load paired with its stationary displacement. The displacement-independent term has no \(K\)-dependent center contribution here, since the prescribed wall touches only the exterior axial region. The preceding bounds and smoothness of the load give \(C^2\) convergence of this scalar value and \(C^1\) convergence of \(U_K\). For each nonzero small \(K\), ordinary ellipticity of (5) at high angular orders supplies the smooth solution used in the estimates.

It follows that \(U_K(d)+\lambda V_K(d)=0\) has a simple root \(d_K\) close to \(d_0\). Its center derivative is symmetric positive definite in translation coordinates. Reduce \(K\) further so that \(p_c,p_s>0\) and \(A^2>K^2b^2/a^4\). The choices are sequential: fix \(R-b\), then fix \(b-a>0\), then take \(0<|K|\) sufficiently small. All three are fixed before sending the wall amplitude \(\epsilon\) to zero.

## Exact one-cell continuation and its limits

At the chosen positive \(K\), the full static derivative is first-order elliptic at both interfaces, because their two nonzero field directions are transverse. At zero longitudinal frequency only the middle circular annulus and the local radial-strength terms act. The constant radial block is invertible, and the only nonconstant kernel is the pair of common translations. At nonzero integer longitudinal frequency the straight positivity argument using the core and the middle annulus still excludes kernel at this eccentric center. The exterior axial energy is nonnegative. Thus the complementary derivative has an inverse at fixed \(a,b,K\). With normal graph coordinates and the fixed-domain differentiability stated in the companion calculations, solve the complementary equations and use the derivative of the reduced scalar \(J\) for its two remaining equations. [Static kernel and ellipticity](neutralized-sheets.md) · [Fixed-domain hypotheses](ift-check.md)

Write \(\kappa=\epsilon^2\gamma\). The translation residual divided by \(\epsilon^2\) extends at \(\epsilon=0\) to \(U_K(d)+\gamma V_K(d)\), with continuous first center derivative. Taylor's integral formula in the smooth real parameters justifies division, since the order-zero and order-one residuals vanish for all nearby \(d\). Its derivative in \(d\) at \((d_K,0,\lambda)\) is invertible. Applying the center implicit function theorem and then specializing to the integers \(N=\lceil 2^{-37}\epsilon^{-2}\rceil\), \(\gamma=1/(N\epsilon^2)\to2^{37}\), gives equilibria on the unchanged bent N-220 outer wall. The core and exterior meridional periods vanish and the middle period is \(2\pi K\). Ampère's law therefore gives opposite integrated toroidal sheet currents and exactly zero total enclosed toroidal current. In straight coordinates the signed uniform-translation coefficient of the static residual is \(\epsilon^2 D U_K(d_K)+o(\epsilon^2)\), positive in both directions. This is the projected periodic translation stiffness. The full Bloch problem also contains small nonzero longitudinal wave numbers and frozen-flux and adiabatic constraints at the mean. A uniform lower bound for that physical quadratic form on the bent family has yet to be derived.

The construction's auxiliary limit screens the original packet out of the core: its first-order potential vanishes at \(K=0\). At fixed thickness the smooth response in the interior tends to zero with \(K\). Eccentricity also mixes angular orders at fixed \(n\), so the simple N-220 diagonal winding sum does not apply directly. A distinct limit \(b-a\ll K^2\) penalizes relative displacements for forced nonzero angular modes, but an eccentric incident mode can contain angular order zero, whose middle poloidal normal data vanish. Establishing transmission in that limit requires treating this unscreened angular component, recalculating the two-dimensional averaged return map and verifying its two KAM collars together with a simple center root. The present result establishes a zero-net-current positive-pressure equilibrium branch on the wall, leaving its core transform, full-device stability and useful operating pressure open.
