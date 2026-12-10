# A smooth pressure collar through one marked magnetic torus

## Statement and data

Choose either marked N-220 torus in a fixed sufficiently small shaped device. There is a smooth embedded annulus of tori through that surface carrying a smooth nonvanishing field with exactly the original trace on the mark. Throughout the annulus the field is divergence-free, both the field and its curl are tangent to the leaves, and every poloidal Ampère circulation is zero. Prescribe a smooth pressure profile in a transverse coordinate, including any first derivative at the mark. The normal scalar-MHD force error and all its derivatives vanish on the mark. The remaining tangential force error is identically zero. A separate choice of the pressure preserves its complete Taylor series and sets the mean normal equation to zero on every leaf. The construction supplies no estimate at a prescribed positive collar width.

Write \(X_0(q)\) for the embedding in physical magnetic-flow angles \(q=(q^1,q^2)\in(\mathbb R/2\pi\mathbb Z)^2\), in the candidate's meridional and longitudinal homology frame. Its filled vacuum field satisfies \(H(X_0)=dX_0\omega\), \(\omega^2>0\), and \(|k\cdot\omega|\ge\gamma(1+|k|)^{-\tau}\) for \(k\in\mathbb Z^2\setminus\{0\}\). The mark's transform \(\omega^1/\omega^2\) is \(\sqrt2/8\) or \(\sqrt2/2\). These coordinates use the actual return time: the analytic section conjugacy and the scalar cohomological equation for the flight time straighten the physical magnetic flow. The uniform fixed-cell surface estimates used in earlier quantitative work concern finite norms. Here the fixed-device analytic bootstrap, followed by the roof correction, gives arbitrarily smooth input without a common analytic strip or uniform differentiability estimates as the shaping tends to zero. If the input is only proved in a fixed finite norm, the conclusion is restricted to the orders its angular derivative budget supports. [N-220 embedded device](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Fixed-device regularity and physical-time angles](moving-sheet-extension.md) · [González-Enríquez and de la Llave, Theorem 7](https://www.maia.ub.es/dsg/2007/0704gonzalez.pdf#page=29)

## Three equations in normal coordinates

Seek \(X(q,t)\) with \(X_t=u n\), where \(n\) is the consistently chosen unit normal and \(u>0\). The label \(t\) measures displacement between leaves. Put \(g_{ij}=X_i\cdot X_j\), \(A=\sqrt{\det g}\), \(\nu=uA\), \(b=g^{-1}\alpha\), \(B(X)=X_i b^i\), and \(p(X)=P(t)\). Repeated tangent indices are summed. The full magnetic one-form pulls back to \(\alpha_i dq^i\) and the Euclidean volume density is \(\nu\). Thus the structural equations are
\[
d_q\alpha=0,\qquad \partial_i(\nu b^i)=0. \tag{1}
\]
The first gives zero normal curl and the second gives exact ambient solenoidality. With (1), contraction of \(d B^\flat=dt\wedge\partial_t\alpha\) with \(B\) gives \((\operatorname{curl} B\times B)^\flat=-\partial_t\alpha(b)dt\). The only remaining force equation is
\[
r:=\partial_t\alpha(b)+\mu_0P'=0 . \tag{2}
\]
In physical orthonormal components \(J\times B-\nabla p=-r n/(\mu_0u)\). The reference trace is \(\alpha_0=X_0^*H^\flat\), closed with zero meridional period because the meridian bounds in the vacuum solid torus. Denote divided-by-\(2\pi\) longitudinal circulation by \(C_\ell\). Any continuation with these meridional periods has \(\alpha=C_\ell(t)dq^2+d_q\Phi(t,q)\). At the mark equation (1) says \(D_\omega(u_0 A_0)=0\); density of the orbits makes \(u_0=C/A_0\), where \(C>0\) chooses the transverse scale. This is the variable normal spacing required by N-250. [Signed-distance obstruction](../../theory/shaped-wall-pressure-leaf-hodge.md)

## Triangular recursion on the one Diophantine surface

Use raw derivatives \(F_j=\partial_t^j F|_{t=0}\) and uniform angular average \(\langle\cdot\rangle\) on the reference torus. Assume \(\alpha,u\) are given through order \(k-1\), \(k\ge1\). The normal law sets \(X_k=\partial_t^{k-1}(u n)|_0\) with the normal computed from the preceding embedding jets. It determines \(g_k,A_k\) before \(u_k\) is needed. Differentiate (2) \(k-1\) times and write
\[
S_k=-\mu_0 P_k-\sum_{j=1}^{k-1}{k-1\choose j-1}\alpha_j(b_{k-j}),\qquad
c_k=\langle S_k\rangle/\omega^2,\qquad
\alpha_k=c_kdq^2+d_q\psi_k. \tag{3}
\]
Now solve \(D_\omega\psi_k=S_k-c_k\omega^2\) with zero mean. This is possible by Fourier division on the reference torus. The Diophantine lower bound gives polynomial loss of angular derivatives. Smooth data absorb that loss at any finite step. In particular \(\alpha_1=-(\mu_0P'_0/\omega^2)dq^2\). Fixing both period derivatives would force \(P'_0=0\).

Differentiate the divergence equation in (1) \(k\) times. In \((\nu b)_k=A_0u_k\omega+V_k\), all terms of \(V_k\) are now known, including \(\alpha_k\) and \(g_k\). Solve
\[
D_\omega(u_k/u_0)=-C^{-1}\partial_i V_k^i. \tag{4}
\]
The right side has zero integral by periodicity. Choose zero mean for \(u_k/u_0\). Equations (3) and (4) construct every jet; both inversions divide only by the frequencies of the seed. No rotational-transform shear, nonresonance on the neighboring surfaces, or preassigned neighboring transform profile enters this induction. It also gives finite-order constructions by stopping with enough extra jets for the single transverse derivative in (2).

## From formal jets to exact structure in an actual Euclidean annulus

Apply smooth Borel extension in the single transverse variable to the periodic vector-valued jets of \(X\). For example, multiply the \(k\)-th Taylor monomial for \(k\ge1\) by a cutoff equal to one at small \(|t|\), choosing its support so its joint \(C^j\) norm is at most \(2^{-k}\) for all \(j<k\) after excluding finitely many terms. Smoothness of each angular coefficient on the compact torus permits this choice. The sum has exactly the prescribed jets. At \(t=0\) the two surface derivatives and \(u_0 n\) are independent. Compactness and embeddedness of \(X_0\) give a tubular embedding for sufficiently small \(|t|\): a putative sequence of double points approaching the central torus would converge to the same base point, contradicting local invertibility there.

The Borel embedding \(Y\) may have tangential coordinate velocity. Write \(Y_t=d_qY\,w+v n\). All transverse jets of \(w\) vanish and \(v>0\) near zero. Solve the smooth ordinary differential equation \(Q_t=-w(Q,t)\), \(Q(0,q)=q\), on the compact torus. Then \(X(q,t)=Y(Q(q,t),t)\) moves purely normally, and \(Q-\mathrm{id}\) is flat in \(t\) in a periodic lift. The resulting lapse and induced metrics have exactly the formal jets. This uses the Euclidean metric of actual embedded leaves at every step.

Borel-extend the scalar sequence of circulation coefficients and the periodic primitive jets to produce \(\alpha^*=C_\ell(t)dq^2+d_q\Phi^*\) with the required formal expansion. Its divergence numerator \(h=\partial_i(\nu g^{ij}\alpha^*_j)\) has zero spatial mean and is flat in \(t\) in every angular norm. On each compact leaf solve the mean-zero elliptic equation
\[
L_t w= -h,\qquad L_t=\partial_i(\nu g^{ij}\partial_j). \tag{5}
\]
Uniform ellipticity on a closed subcollar, the Poincaré inequality and elliptic regularity give a unique smooth mean-zero solution. Smooth parameter dependence follows by applying the bounded inverse to the differentiated equation on the fixed torus (equivalently by smooth local inversion on mean-zero Sobolev spaces). Inductively, differentiating (5) at zero gives \(L_0 w_j=0\) and zero mean for every \(w_j\), so the correction is flat. The form \(\alpha=\alpha^*+d_qw\) solves (1) exactly and preserves both periods and every formal coefficient. The physical field is nonvanishing after shrinking, since it equals \(H\) at the center.

For every \(N\) and every finite number of angular or transverse derivatives of \(r\), Taylor's theorem now gives an \(O(|t|^N)\) bound at this fixed device. The same holds for the physical force error because \(u\) is bounded below. For \(P'_0\ne0\) its ratio to \(|\nabla p|\) also decays faster than every power. The constants depend on the seed, label normalization, derivatives, order and choices of extension. Positive pressure on a two-sided collar follows from \(P(0)>0\) and shrinking. No convergent analytic series follows from a smooth Borel extension.

## Pressure, circulation and a test on closed magnetic lines

Write \(\langle f\rangle_\nu=(\int f\nu\,dq)/(\int\nu\,dq)\). By integration by parts using (1), \(\langle b\cdot d_q\dot\Phi\rangle_\nu=0\). Hence the completed field satisfies exactly
\[
\langle r\rangle_\nu=C_\ell'(t)\langle b^2\rangle_\nu+\mu_0P'(t),\qquad b^2=dq^2(b). \tag{6}
\]
Here \(b^2\) is the contravariant longitudinal component. In particular \(\langle b^2\rangle_\nu>0\) on a sufficiently small collar. If only the pressure Taylor series is prescribed, replace \(P'\) by \(-C_\ell'\langle b^2\rangle_\nu/\mu_0\) and retain \(P(0)\). The change is smooth and flat. On every resulting leaf the mean scalar residual vanishes exactly. With an independently prescribed entire profile, equation (6) instead quantifies its mean error. Stokes' theorem on a ribbon of longitudinal loops between \(t_1,t_2\) gives total transverse current \(2\pi[C_\ell(t_2)-C_\ell(t_1)]/\mu_0\) with orientation \(dt\wedge dq^2\). A pressure drop can thus require current across that ribbon while the poloidal Ampère measurement stays identically zero.

On a rational leaf take two oriented closed \(B\)-lines representing the same homology class. Their magnetic-flow periods are \(T_i=\oint d\ell/|B|>0\). The line integrals of the closed form \(\dot\alpha\) agree. Integrating (2) along each orbit and subtracting gives
\[
\|r\|_\infty\ge \mu_0|P'|\frac{|T_1-T_2|}{T_1+T_2}. \tag{7}
\]
A periodic exact differential caused by a tangential coordinate shift has zero line integral and leaves this test unchanged. A nonzero pressure slope in exact equilibrium requires equal periods for every such pair. Reparametrizing a line to have constant angular speed changes the measure in this test. The recursion assumes neither the occurrence of rational leaves arbitrarily close to the mark nor a measured positive period difference on one.

## A continuum of exact current-free transforms

The flux one-form on each leaf is \(\lambda=\iota_b(\nu dq^1\wedge dq^2)=-\nu b^2dq^1+\nu b^1dq^2\). It is closed by (1). Decompose it as \(\lambda=-a(t)dq^1+d(t)dq^2+d_qh\). At the mark \(a(0)=C\omega^2>0\), \(d(0)=C\omega^1\). Use physical cylindrical longitude \(\varphi=q^2+e(t,q)\) with periodic \(e\), in the inherited frame. Its rate \(d\varphi(b)>0\) persists by compactness and continuity from the original toroidal guide. Define
\[
\theta=q^1+(d(t)e-h)/a(t),\qquad \lambda=-a(t)d\theta+d(t)d\varphi.
\]
The Jacobian of \((\theta,\varphi)\) in \(q\) is \(\nu d\varphi(b)/a>0\). This degree-one map of the two-torus is a diffeomorphism. The magnetic lines therefore have \(d\theta/d\varphi=d(t)/a(t)\). This is exact also for rational transform. The smooth ratio stays bounded away from zero on a smaller annulus. The original marked cross-sections surround the N-220 reference circle. A sufficiently small perturbation keeps the sections away from that circle, and the lifted geometric polar angle retains its meridional winding one and longitudinal winding zero by homotopy. This supplies the poloidal-angle witness in the physical longitude frame. The poloidal loop lies in the meridional class, so its magnetic circulation vanishes by construction. These give the geometrical and current content of `EmbeddedCurrentFreeTransform` on this collar. Every smaller closed collar has positive physical volume \(\int\nu\,dq\,dt\). Its attainable width and volume have no certified lower bound at an operating point. [Embedded surface contract](../../../PlasmaLean/Theory/Contract/EmbeddedSurfaces.lean)

## Matching and comparisons

The chosen torus and vector trace agree exactly with N-220. When \(P'_0\ne0\) and an entire closed inner side is required to remain the vacuum guide with constant pressure, smooth gluing there is impossible: the vacuum-side current vanishes at the mark, while (2) demands a nonzero force there. If \(P_k=0\) for every \(k\ge1\), (3) gives \(\alpha_k=0\) for all \(k\ge1\). The constructed field then has curl flat at the mark. It also has the full vacuum jet there. In signed normal coordinates for the difference from \(H\), zero trace gives zero tangential derivatives. The mixed components of curl determine the normal derivatives of the two tangential components, and divergence determines the normal derivative of the normal component. Iteration gives vanishing of every normal derivative because the curl is flat and both divergences vanish. Hence one may glue this one-sided collar to the unchanged inner vacuum guide smoothly when pressure is flat at the lip. A nonconstant flat pressure onset can be comparable to its force error there. This gluing supplies no relative force estimate for such an onset.

One can perform the construction independently at the two N-220 marks. An independently valid local collar at each does not connect their fields or pressure profiles through the intervening volume. Nor does this method supply boundary data at the original material wall, the exterior coil currents, an exact scalar-pressure C4 equilibrium on a positive-width region, or a C3 energy principle for that state. For dimensionless angles, \(\alpha_i\) has units T m and \(b^i\) has units T/m. Thus \(\dot\alpha(b)\) and \(\mu_0P'\) have units T² per transverse-label unit, and division by \(\mu_0u\) yields N/m³. Magnetic travel time is the parameter for \(dX/ds=B\).

Hamada already developed a formal expansion around a prescribed toroidal surface, with pressure and transform profiles subject to solvability conditions. The present construction fixes the actual physical-time seed trace and meridional period and leaves the neighboring transform free. Sato and Yamada construct fields and curls tangent to an imposed foliation using a two-dimensional elliptic problem. Sato and Abe’s Theorems 1.7–1.9 identify the weighted harmonic decomposition and remaining normal flux equation in their Euler/Bernoulli convention. Here (2) is derived directly in SI static-MHD signs. The Euclidean all-order construction leaves an unresolved scalar equation beyond the Taylor jet. A recent preprint of Enciso, Peñafiel-Tomás and Peralta-Salas constructs exact smooth equilibria of arbitrary knot type with prescribed constant slope, and finite-regularity examples with twist, by choosing and deforming the surfaces. Its theorem does not prescribe this particular embedded torus, vacuum vector trace and enclosing wall. [Hamada, *Nuclear Fusion* 12, 523 (1972)](https://doi.org/10.1088/0029-5515/12/5/002) · [Sato and Yamada, *J. Math. Phys.* 64, 081505 (2023)](https://doi.org/10.1063/5.0151955) · [Sato and Abe, preprint, §1.3](https://arxiv.org/html/2608.11547v1#S1.SS3) · [Enciso, Peñafiel-Tomás and Peralta-Salas, preprint](https://arxiv.org/abs/2611.21574)
