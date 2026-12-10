# A grazing population that cancels the first wall force

| Field | Value |
| --- | --- |
| ID | N-363 |
| Kind | Nonlinear stationary kinetic collar; first-derivative repair and higher-order pressure test |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220 original material and guide, N-350 cold momentum ball, N-357 wall-current derivative, N-360 nonlinear magnetic continuation |
| Requires | The actual analytic material, nonzero tangent wall guide, specular collisionless stationary VM, the stated factorized angular spectrum, and trace-based scalar pressure |
| Produces | A positive, neutral collar obeying the material limits, with zero scalar force and zero current gradient at the material. Its first explicit angular choice fails C4 at the next derivative on the actual vessel at every size. Both derivatives can be tuned; only isotropy cancels every planar order in this family. |
| Status | Manuscript nonlinear continuation, Euclidean normal differentiation and analytic planar rigidity. Lean checks the angular weights, cancellations, curvature coefficient, quantitative lower bound and the radial moment recurrence. |
| Last updated | 11 December 2026 |

Particles at exactly grazing momentum can repair the wall discrepancy of N-360. The resulting smooth positive stationary Vlasov–Maxwell collar has the original guide at the shaped material, exact charge neutrality, \(480652.9902\) Pa of material pressure, all three D/T/e pressure temperatures below \(0.1\) keV, and gross incident charged power below \(597\ {\rm W/m^2}\). The entire scalar force and the entire spatial current gradient vanish at the wall. Nevertheless an explicit population realizing those conditions fails scalar force balance immediately inside **every** wall point: its measured pressure has strictly positive second normal derivative and its magnetic balancing force has zero first normal derivative. This conclusion uses the actual wall geometry at its given scale. [Earlier self-consistent collar](shaped-wall-ampere-collar-continuation.md) · [Actual curved material](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## Choose a nonnegative angular law

Let \(r=|p|\), \(\omega=p/r\), \(n\) be the outward material normal, and \(t=\omega\cdot n\). Use an even smooth angular multiplier \(A(t)\) about the *material normal*. In the formulas below \(0\le t\le1\) suffices. Choose \(0<\delta<1/2\), \(A(0)=1\), and set \(D(t)=A(t)-1\). For
\[
 W_1(t)=\frac{1+t^2}{t^2},\qquad W_2(t)=\frac{3-t^2}{t^4},
 \qquad I_j=\int_0^1 D(t)W_j(t)\,dt ,
\]
the singular-looking integrals are ordinary because \(A=1\) near zero. Integration by parts gives
\[
 I_1=\int_0^1 (1-t^2)\frac{A'(t)}t\,dt,\qquad
 I_2=\int_0^1 (t^{-2}-1)\frac{A'(t)}t\,dt .                    \tag{1}
\]
Both boundary terms vanish, including at \(t=1\).

Take a smooth taper \(\alpha(t/\delta)\) equal to one through \(3\delta/4\), decreasing to zero by \(\delta\). Add \(c_\delta\beta(t/\delta)\), where \(\beta\) is a nonnegative nonzero smooth bump supported in \((1/3,1/2)\). The taper alone gives \(I_1<0\); the bump has positive first weighted integral. Their ratio gives a unique positive \(c_\delta\) with \(I_1=0\), bounded uniformly as \(\delta\downarrow0\) by scaling. The resulting angular law is nonnegative and supported in \(|t|<\delta\) up to its zero endpoints. Relative to its grazing value its positive variation lies below \(\delta/2\), and its negative variation above \(3\delta/4\).

The ratio \(W_2/W_1=(3-t^2)/(t^2(1+t^2))\) decreases strictly. Thus equal positive and negative first-weight integrals imply \(I_2>0\). More quantitatively the common weighted mass is at least \(\int_\delta^1W_1=1/\delta-\delta\ge3/(4\delta)\). At \(\delta/2\) the ratio is greater than \(11/\delta^2\), and at \(3\delta/4\) it is at most \(16/(3\delta^2)\). The common mass is at most \(\int_{3\delta/4}^1 W_1<4/(3\delta)\); the unweighted positive excess is at most \((\delta^2/4)\) times that mass. Consequently
\[
   \int_0^1 A(t)\,dt\le4\delta/3,\qquad
   I_2\bigg/\int_0^1 A(t)\,dt>3/\delta^4 .                     \tag{2}
\]

## Material pressure, occupation and an exact magnetic collar

Use the common full-number reference \(n_*=1.505\times10^{22}\ {\rm m^{-3}}\), with D and T each taking half the electron number. Mix the smooth radial cold ball of N-350 with a full-number energetic shell of law \(h_M(r)A(t)\), supported on \(M<r<2M\). To realize both large momentum volume and low incidence choose \(M=M_0m,\ \delta=m^{-2}\) for fixed positive momentum \(M_0\) and large dimensionless \(m\). Normalize a fixed smooth radial bump of \(r/M\). Its available momentum volume is of order \(M^3\delta\to\infty\), whereas \(|p_n|\le2M\delta\to0\). The angular law has bounded height and mass comparable to \(\delta\), so its normalized occupation can be kept strictly below \(2/h_{\rm P}^3\), with \(h_{\rm P}\) Planck's constant. Its one-sided wall incidence tends to zero by \(K_s|v_{s,n}|\le c^2|p_n|\). This shell carries an actual, positive population at grazing.

The full-number shell trace for each species grows proportionally to \(cM\); their ratios tend to one as \(M/(m_Tc)\to\infty\). Retune the single fraction \(\lambda=(p_0-P_{\rm ball})/(P_{\rm shell}-P_{\rm ball})\), where \(p_0=480652.9902\) Pa and the two total pressures include both half-weight fuel species. For sufficiently large finite \(m\) the cold-ball fraction exceeds \(0.999\), and every full-number species pressure is within 1 Pa of \(p_0/2\). The measured temperatures therefore lie between \(0.0996673\) and \(0.0996682\) keV. The radial electron ball costs less than \(593\ {\rm W/m^2}\) before smoothing, both ion balls cost below \(0.001\ {\rm W/m^2}\), and the total smoothing allowance is \(2\ {\rm W/m^2}\). Choosing the shell contribution below \(1\ {\rm W/m^2}\) gives the stated gross cap. The ball's combined pressure is below \(0.46\) Pa, so the fast shell supplies more than \(480652\) Pa. These statements concern material-frame trace thermometry with a sparse, non-Maxwellian energetic component. [Cold ball and SI estimates](shaped-wall-gyrotropic-isobaric-slab.md) · [Common momentum-law retuning](shaped-wall-transverse-wall-population.md)

To continue the trace with its own magnetic field, split \(h_M A=h_M+h_M D\). The full radial ball and radial shell background are stationary under every magnetic field with \(E=0\), and they contribute zero charge and current with the prescribed species weights. Only the **signed correction** \(h_MD\) is evolved by the transverse stream construction of N-360. Its support has \(r\ge M\) and a positive gap about \(u=p\cdot n=0\). A finite signed measure is a bounded integration functional of its total variation; the same analytic Cauchy estimates for the stream graphs, current and field apply. Its normal Ampère constraint has zero initial residual and propagates by current continuity.

The resulting physical distributions are nonnegative. Along every populated correction characteristic, \(r\) stays constant and the total value equals its nonnegative, sub-cap wall value. Elsewhere only the invariant radial background occurs, whose occupation is also below the ceiling (choose \(m\) large as above). The signed correction is smooth where it extends by zero. Positive and negative charges are paired by total momentum reversal, so charge vanishes throughout, with \(E=0\). This gives one ordinary, smooth stationary Vlasov–Maxwell solution on a positive-width gas-side collar of the original wall. The analytic argument yields no engineering lower width. [Analytic continuation of the actual stream graphs and field](shaped-wall-ampere-collar-continuation.md)

## What cancels at the material

At the wall \(j=0\) by full reversal; all its tangential derivatives vanish. The scalar trace is constant on the wall. In each normal–tangent momentum plane the generator \(w\partial_u-u\partial_w\) acts on \(A(u/r)\) as \((w/r)A'(t)\). Pairing with \(w/u\) and averaging in tangential azimuth gives \((1-t^2)A'(t)/(2t)\). Consequently every principal-curvature contribution to the scalar normal derivative is proportional to \(I_1=0\). The normal derivative of the tangential current in direction \(B\times n\) has the same angular factor. Its component along \(B\) has zero mixed tangential average, and its component along \(n\) is odd in the azimuth. The spatial part of the current derivative cancels by full reversal anywhere on the wall, including the change of the wall frame. Hence
\[
                \nabla p_{\rm sc}=0,\qquad j=0,\qquad \nabla j=0
                      \quad\hbox{on the entire material}.
\]
Static Ampère and \(B|_W=H|_W\) imply that \(B-H\) and its first and second spatial derivatives vanish at the material, by differentiating the curl and divergence equations in normal coordinates. This is a genuine repair of the wall current derivative of N-357. [Material current equation](shaped-wall-transverse-wall-population.md)

## The next derivative on the actual curved wall

Let \(d\) be signed outward distance, \(n=\nabla d,\ S=\nabla^2d\). The tangent restriction of \(S\) has principal curvatures \(k_1,k_2\). Fix \(r\) and divide magnetic transport by the particle speed, giving
\[
 V=\omega\cdot\nabla_x+(q/r)(\omega\times B)\cdot\nabla_\omega,\qquad
 a=Vt=\omega\cdot S\omega+l\cdot\omega,\quad
 l=(q/r)B\times n .
\]
The radial factor is fixed along the flow. Set \(g(t)=A'(t)/t\), a smooth even function zero near grazing, and extend the boundary trial expression \(A(\omega\cdot n(x))\) throughout the distance collar. The correction \(d f_1\), \(f_1=-g a\), cancels its transport at order zero, since \(Vd=t\). The coefficient of \(d\) is removed by \(d^2 f_2/2\) with \(f_2=-Vf_1/t\) at the wall. These expansions give the actual jets on the nongrazing support; the angular law is constant near grazing and its transported signed correction is zero there. Along a Euclidean normal ray \(t\) stays fixed, so
\[
       \partial_n^2 f=(g'/t)a^2+(g/t)Va-2g\,\partial_n a          \tag{3}
\]
for the angular factor.

To evaluate (3), take the normalized azimuthal average at each \(t\), followed by the even-pitch average. In \(a^2\) the mixed magnetic–curvature term vanishes by full reversal. The squared curvature part averages to \((1-t^2)^2 C_S\), where \(C_S=((\operatorname{tr}S)^2+2\operatorname{tr}(S^2))/8\); the magnetic part averages to \((1-t^2)|l|^2/2\). The terms in \(Va\) quadratic in \(\omega\), including the spatial derivative of \(l\), vanish when multiplied by the odd \(g/t\). The pure magnetic term is \(-|l|^2t\) since \(B\) is tangent at the wall. For the remaining spatial derivative \(\nabla^3d(\omega,\omega,\omega)\), the triple tangent contribution vanishes by tangential reversal. The term with exactly one normal direction is \(-3t\,\omega_T\cdot S^2\omega_T\); terms with two normal directions vanish. This follows from symmetry of \(\nabla^3d\) and the exact parallel-surface identity \(\partial_n S=-S^2\). Combining with \(-2g\partial_n a\) leaves the curvature term \(-g\,\omega_T\cdot S^2\omega_T\). The resulting normalized spherical mean is
\[
 C_S\int_0^1 \frac{(1-t^2)^2}{t}g'\,dt
 -\frac{\operatorname{tr}(S^2)}2\int_0^1 (1-t^2)g\,dt
 +|l|^2\int_0^1\left(\frac{1-t^2}{2t}g'-g\right)dt .
\]
The middle integral is \(I_1=0\). In the first integral, integration by parts gives \(\int(t^{-2}+2-3t^2)g=I_2+3I_1\). The last integral equals \(I_2/2\). Thus at every wall point and shell radius
\[
     \left\langle\partial_n^2 f\right\rangle_{\omega}
       =\left[C_S+\frac12(q|B|/r)^2\right] I_2 .                 \tag{4}
\]
No spatial field derivative, dilation, or straight-wall approximation remains in (4). In the zero-field sphere check the exact wall pitch obeys \(t_{\rm wall}^2=1-(1+kd)^2(1-t^2)\) for sphere curvature \(k\). Twice differentiating that formula reproduces the curvature contribution in (3). In the flat tangent-field check the tangential momenta at the wall are a translated disk, as used below.

Multiplying (4) by the positive radial trace measure of each species, and using (2) and \(M<r<2M\), gives the explicit pressure-Hessian floor
\[
       \partial_n^2 p_{\rm sc}>
       \frac{3P_{\rm fast}}{\delta^4}
       \left[C_S+\frac12\left(\frac{e|B|}{2M}\right)^2\right]
       \quad {\rm Pa/m^2}.
\]
Here \(P_{\rm fast}>480652\) Pa is the actual scalar pressure of the shell at the material. Even a saddle point has \(C_S\ge0\). Since \(j=\nabla j=0\) there, the normal derivative of \(j\times B\) is zero. The strictly positive pressure Hessian therefore excludes scalar C4 on any open gas collar for this choice of \(A\). The estimate is local in distance; obtaining a force amplitude at a specified interior cut requires a bound on the remainder.

## Two wall derivatives can be tuned

The second derivative measures the shape of the aperture, in addition to its width. Begin with the preceding \(A\) and its \(I_2=S_0>0\). Place a nonnegative smooth bump \(\eta_h(t)=\eta(t/h)\) inside \(h<t<2h\), much nearer grazing than the original positive bump and where \(A=1\). Subtract \(a\eta_h\) and add \(b\beta(t/\delta)\). Write \(P,Q\) for the first-weight integrals of \(\beta,\eta_h\), and \(R,T\) for their second-weight integrals. Then
\[
         a=\frac{S_0}{T-QR/P},\qquad b=\frac{aQ}{P}
\]
cancels both \(I_1\) and \(I_2\). For fixed \(\delta\), \(Q\) grows as \(h^{-1}\) and \(T\) as \(h^{-3}\), with positive leading constants. Thus \(a=O(h^3)\), \(b=O(h^2)\); nonnegativity and a constant neighborhood of grazing persist. The same number and pressure retuning restores the strict N-357 readouts. This variant has both \(\partial_n p_{\rm sc}=0\) and \(\partial_n^2p_{\rm sc}=0\) on the **curved** wall. Since the entire gradient vanishes along the wall, its tangential and mixed spatial Hessians there also vanish.

## Why no fixed nonconstant angular law of this form cancels all planar orders

In the translation-invariant plane comparison the self-consistent tangential field admits tangential canonical momenta. If \(s\) denotes normal distance, put \(a(0)=0\) with \(a'(s)\) the quarter-turn of the tangent \(B(s)\); the initial speed of this vector potential is \(|B(0)|>0\). At each fixed \(r\) project the momentum sphere to the tangential unit disk \(y=p_T/r\). Its two sheets have surface Jacobian proportional to \((1-|y|^2)^{-1/2}\). The signed correction at the wall,
\[
           D_{\rm disk}(y)=A(\sqrt{1-|y|^2})-A(0),
\]
is radial and compactly supported strictly inside the disk. Its argument translates by \(q a(s)/r\); the radial background is invariant. These assertions also follow directly by dividing the tangential momentum law by the transverse streaming velocity on each of the two occupied correction branches.

Tensor momentum balance gives \(\partial_sP_{nn}=(j\times B)_n\), and scalar C4 would give \(\partial_s p_{\rm sc}=(j\times B)_n\). Hence \(p_{\rm sc}-P_{nn}\) must be constant. After changing variables in the disk, its signed part is a positive radial mixture of the even scalar kernel
\[
 K(k)=\int D_{\rm disk}(y)
     \left[\frac1{\sqrt{1-|y-ke_1|^2}}-3\sqrt{1-|y-ke_1|^2}\right]d^2y,
 \qquad k=q|a(s)|/r .
\]
It is analytic for small real \(k\) by the support buffer. Angular rotation removes the direction of \(a\). Each coefficient of order \(2m\) in \(|a|\) is the corresponding coefficient of \(K\) times a strictly positive radial integral involving \(\sum_s n_s |q_s|^{2m}\chi_s(r)h_M(r)r^{2-2m}\) with the respective positive species weights and \(\chi_s=p\cdot v_s/3\). Thus constancy of \(p_{\rm sc}-P_{nn}\) forces \(K\) constant as a germ. The statement holds already if all its normal Taylor coefficients of positive order vanish, since \(|a(s)|^2=|B(0)|^2s^2+O(s^3)\).

Continue \(k\) to \(i\xi\). The complexified radicand \(1-|y|^2+2i\xi y_1+\xi^2\) has strictly positive real part for all real \(\xi\) on the support. Successive overlapping complex neighborhoods give the same square-root branch on the whole imaginary axis. For large positive \(\xi\), expand in \(1/\xi\) uniformly on the support. Radial symmetry eliminates the odd angular powers. The coefficient of \(\xi^{1-2m}\) is a linear combination of the disk moments \(\int |y|^{2j}D_{\rm disk}\,d^2y\) with \(j\le m\). Its coefficient at \(j=m\) is \(-3(-1)^m\binom{1/2}{m}^2\ne0\). To check this, the reciprocal-root term starts at \(\xi^{-1}\) and only reaches \(j\le m-1\). In the square root, the top homogeneous term comes from the angular constant coefficient of
\((1+i|y|e^{i\phi}/\xi)^{1/2}(1+i|y|e^{-i\phi}/\xi)^{1/2}\).
The extra \(+1/\xi^2\) in the radicand contributes only lower powers of \(|y|\). A constant \(K\) forces the leading \(\xi\) coefficient to vanish and hence tends to zero at infinity. All remaining coefficients then vanish. Triangular induction annihilates every radial moment. Polynomials in \(|y|^2\) are dense among continuous radial functions on the closed disk, so the compact smooth radial density \(D_{\rm disk}\) vanishes identically. This forces \(A\) to be constant.

Consequently the twice-tuned angular law still fails some finite-order planar C4 test. For any *fixed* such nonconstant law, fixed momentum support, and fixed nonzero wall field, the corresponding failure persists at a wall point of every sufficiently dilated copy of the curved continuation. Indeed the computed planar Taylor coefficient is nonzero at some finite order. The normal recursion of N-360 expresses that order through a finite number of material derivatives, field and momentum integrals, and division by transverse momenta bounded away from zero on the signed support. Under homothety all tangential geometric derivatives and derivatives of the initial guide approach their constant-frame planar values, while the surface field value and momentum law are fixed. The coefficient of the scalar force residual therefore converges to its nonzero planar value. The required dilation can depend on the chosen law and the jet order. For the explicit first-derivative repair, (4) gives failure directly at every scale. Nonfactorized energy-dependent angular laws, distinct cancelling angular profiles for different species, static electric fields and tangent drift require their own tests. [Lean angular moment and curvature estimates](../../PlasmaLean/Design/GrazingPressureCollar.lean)
