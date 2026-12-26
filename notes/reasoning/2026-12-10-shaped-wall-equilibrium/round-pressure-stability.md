# A finite magnetic-energy cap excludes a \(C^1\) neighborhood of the decreasing round profile

Fix one finite Euclidean ring, one strictly decreasing regular subband of the dilute launch, and one finite upper bound \(K\) on the **actual** squared-field integral. There is a positive \(C^1\) pressure tolerance for which no static scalar-pressure equilibrium with that energy can fit the measured profile. The fields may be fully three-dimensional, have arbitrarily large currents, and have rapidly varying magnetic periods across leaves. A short positive interval of the actual smooth N-275 history therefore has the same exclusion for that fixed energy cap. The size of the interval and tolerance depend on the chosen device and comparison norm. [Initial data](../../theory/shaped-wall-causal-burn.md) · [Finite-pulse readout](../../theory/shaped-wall-protected-pulse-performance.md) · [Lean companion](../../../PlasmaLean/Design/WarpedPressureStability.lean)

## One weak test with opposite signs

Use laboratory cylindrical coordinates \((R,\phi,Z)\) with \(R=R_0+r\cos\theta\), \(Z=r\sin\theta\), where \(R_0\) is the major radius. Take a compact reference band \(I=[a,b]\), \(0<a<b<R_0\), inside a slightly larger regular band on which the reference pressure \(P(r)\) satisfies \(-P'\ge m_1>0\). Such a band exists in the smooth dilute N-275 launch between the two plateaus. Choose a nonnegative smooth \(\chi\), not identically zero, supported compactly in \((a,b)\). Extend
\[
             X=\chi(r)\frac{R\cos\theta}{r}\,e_r
\]
smoothly by zero. No wall traction enters. The pressure work has the strictly negative sign
\[
    \mu_0\int X\cdot\nabla P\,dV=-m,\qquad
    m=-4\pi^2\mu_0R_0\int_a^b\chi(r)rP'(r)\,dr>0 .
\]
Indeed \(dV=rR\,dr\,d\theta\,d\phi\), and the angular mean of \(\cos\theta\,R^2\) is \(R_0r\).

For an equilibrium, \(\mu_0\nabla p=(\nabla\times B)\times B\), \(\mathrm{div}\,B=0\), the corresponding magnetic work is
\[
 \mathcal M(B)=\int B\cdot T_X B\,dV,\qquad
 T_X=\tfrac12(\mathrm{div}X)I-\operatorname{sym}\nabla X .
\]
Integration by parts gives \(\mathcal M(B)=\mu_0\int X\cdot\nabla p\). Set \(M=\sup\|T_X\|_{\rm op}\) and \(L=\operatorname{Lip}T_X\) in physical Cartesian coordinates. Both are finite for this fixed test.

In the round band, the same-period harmonic reference forms have physical vector representatives
\[
             V(r,\theta,\phi)=(c(r)e_\theta+b_1(r)e_\phi)/R.
\]
This follows from closedness and co-closedness on each regular torus, rotation invariance by uniqueness in each cohomology class, and the surface equations. For smooth \(c,b_1\) the radial component of \((\nabla\times V)\times V\) equals
\[
 -\frac{c c'+b_1b_1'}{R^2}-\frac{c^2R_0}{rR^3}.
\]
The first term integrates to zero against \(X\), because the angular integral of \(\cos\theta\) vanishes. The second gives
\[
 \mathcal M(V)=-2\pi R_0\int_I\frac{\chi(r)c(r)^2}{r}
       \int_0^{2\pi}\frac{\cos\theta}{R_0+r\cos\theta}\,d\theta\,dr\ \ge0.
\]
For the angular sign, pair cosine values \(t,-t\). Their sum in the integral is \(-2rt^2/(R_0^2-r^2t^2)\). Approximate any square-integrable radial coefficients by smooth ones. The compact quadratic test is continuous in \(L^2\), so the sign holds without a derivative of either coefficient. This weak sign is stronger for the decreasing profile than a curvature estimate that treats the sign of \(c^2\) as free.

## Pulling back the actual pressure surfaces

Let the candidate pressure \(p\) be sufficiently regular for its individual equilibrium and its level-set equations. Only the **size of its error** uses \(C^1\). On the enlarged band measure
\[
       \epsilon_0=\sup|p-P|,\qquad
       \epsilon_1=\sup|\nabla p-\nabla P|,\qquad \epsilon_1\le m_1/2 .
\]
Choose \(\epsilon_0\) so that the pressure values at the outer endpoints of the enlarged band enclose \(P(I)\) on every ray. The map \(F\) follows the radial rays: \(p(F(r,\theta,\phi))=P(r)\), with actual radius \(t(r,\theta,\phi)\). Existence and uniqueness on each ray follow from \(\partial_r p\le-m_1/2\); \(F\) is a diffeomorphism onto its image for smooth individual data. Put \(d=\sup|t-r|\) and \(e=\sup\|DF-I\|_{\rm op}\). Impose also \(d<\operatorname{dist}(\mathrm{supp}\,\chi,\partial I)\). Then the support of the test lies in both the reference band and its image. There is no imposed boundary condition or cutoff on the trial field at either endpoint of \(I\).

For explicit error bounds write \([a_*,b_*]\) for the enlarged band,
\[
 C_T=\max\{b_*/a_*,(R_0+b_*)/(R_0-b_*)\},\quad
 L_r=\max\{1/a_*,1/(R_0-b_*)\},\quad H_P=\|P''\|_\infty .
\]
Then
\[
 d\le\epsilon_0/m_1,\qquad
 e\le \frac{2}{m_1}\big[H_Pd+(1+C_T)\epsilon_1\big]+L_r d .        \tag{1}
\]
The first estimate uses \(|P(t)-P(r)|=|P(t)-p(t,\theta,\phi)|\). Differentiating the defining equation in \(r\) controls \(|\partial_r(t-r)|\) by \(2(H_Pd+\epsilon_1)/m_1\). In the two unit tangential directions, the reference and physical length factors differ by \(t/r\) and \(R(t)/R(r)\). These yield the term \(2C_T\epsilon_1/m_1\). Finally \(F-\mathrm{Id}=(t-r)e_r\) with \(\|\nabla e_r\|\le L_r\). None of these bounds uses a derivative of the measured pressure error of order two.

## Weak Hodge estimate with arbitrarily varying periods

On each actual leaf, \(B\) and \(\nabla\times B\) are tangent since the pressure is regular and static. The intrinsic covector induced by \(B\) is closed. Divergence freedom gives the weak weighted co-closed equation with weight \(1/|\nabla p|\). In our \(r\) label the transverse density is \(|P'(r)|/|\nabla p|\); the extra scalar is constant on each leaf. This description works even though the radial-ray graph map itself need not be normal to the perturbed leaf. [Cardona, Duignan and Perrella, Lemma 3.6 and Proposition 3.3](https://arxiv.org/pdf/2312.14368#page=9) · [Local weighted Hodge reduction](../../theory/shaped-wall-pressure-leaf-hodge.md)

Use the real Hilbert space of tangential one-forms on the reference shell, with the Euclidean leaf metric and full reference physical volume. Identify covectors with reference tangent vectors for the norm. Let \(u\) be the pullback of the physical tangential form, and let \(v\) be the **round harmonic representative on each leaf having exactly the periods of \(u\) on that leaf**. Equality of periods makes \(D=u-v\) an exact form leaf by leaf. The coefficients of \(v\) can vary arbitrarily with \(r\). The weighted variational equations on each leaf can be tested against \(D\), and then integrated over \(r\). For smooth individual equilibria the representatives vary measurably; the same argument on the completed exact-form subspace works with finite energy.

Write \(E_t=DF|_{T\Sigma}\), \(i:T\Sigma\hookrightarrow\mathbb R^3\) for reference isometric inclusion, \(J=\det DF>0\), and \(S_t=E_t(E_t^*E_t)^{-1}\). The actual physical field pulled back in Cartesian components is \(S_tu\). Define the self-adjoint multiplication operator \(A=J S_t^*S_t\). The co-closedness equation and the physical energy involve exactly the same \(J\); in local surface coordinates this is the volume density times the inverse leaf metric. Consequently
\[
       \langle D,v\rangle=0,\qquad \langle D,Au\rangle=0,\qquad
       \langle u,Au\rangle=\int_{F(I)} |B|^2\,dV\le K .
\]
Put \(\eta=\|I-A\|\). Subtraction proves \(\|D\|^2=\langle D,(I-A)u\rangle\), whence
\[
       \|u-v\|\le\eta\|u\|,\quad \|v\|\le\|u\|,\quad
       (1-\eta)\|u\|^2\le K .                                      \tag{2}
\]
All operator norms here are reference Hilbert-space norms. The proof has no Poincaré constant, radial field derivative estimate or assumed strong convergence of a sequence of magnetic fields.

## Pullback of the stress and a sufficient explicit tolerance

The physical and round magnetic works are represented on that same reference space by
\[
       S=J S_t^* T_X(F) S_t,\qquad Q=i^*T_X i .
\]
Thus \(\langle v,Qv\rangle\ge0\), whereas \(\langle u,Su\rangle=\mu_0\int X\cdot\nabla p\le-m+\mu_0\|X\|_{L^1}\epsilon_1\). These expressions include the moving Jacobian, the raised field index and the test at the moved physical point. Set \(\gamma=\|S-Q\|\). By subtracting quadratic forms and using (2),
\[
 m\le\mu_0\|X\|_{L^1}\epsilon_1+(\gamma+2M\eta)\|u\|^2 .
\]

If \(e\le1/24\), the singular values of \(DF\) and \(E_t\) are in \([1-e,1+e]\). Already for \(e\le1/4\) one has \(|J-1|\le4e\), \(\|S_t\|\le4/3\), \(\|(E_t^*E_t)^{-1}-I\|\le4e\) and \(\|S_t-i\|\le6e\). For the inverse-metric bound use \((2e+e^2)/(1-e)^2\); for the last bound expand \(S_t-i=(E_t-i)(E_t^*E_t)^{-1}+i[(E_t^*E_t)^{-1}-I]\). It follows that \(\eta\le (4e)(16/9)+4e<12e\). For the stress, first subtract the Jacobian factor, then move the evaluation point, then replace \(S_t\) on both sides of \(T_X\). These three terms are bounded by \(4e(16/9)M\), \((16/9)Ld\) and \(6e(1+4/3)M\), respectively. Hence \(\gamma\le22Me+2Ld\). Applying (2) with \(12e\le1/2\) gives the necessary physical budget
\[
 \boxed{\displaystyle
       m\ \le\ \mu_0\|X\|_{L^1}\epsilon_1+(92Me+4Ld)K .}           \tag{3}
\]
Here \(K\) is the integral of squared teslas against actual physical volume. A magnetic-energy cap in joules must be multiplied by \(2\mu_0\) for use in (3). One can use any larger cap, including the whole-vessel squared-field integral. An RMS measurement requires the matching volume.

Equations (1) and (3) give a directly testable sufficient exclusion. For example write \(\epsilon_0\le D_0\tau\), \(\epsilon_1\le D_1\tau\) with stated dimensional comparison scales. Put \(d_* =D_0/m_1\) and \(e_* =2[H_Pd_*+(1+C_T)D_1]/m_1+L_r d_*\). Choose \(\tau\) satisfying the guard-band conditions above, \(D_1\tau\le m_1/2\), \(e_*\tau\le1/24\), and
\[
    \tau\{\mu_0\|X\|_1D_1+(92Me_*+4Ld_*)K\}<m .
\]
No equilibrium under the cap can then fit \(p\). Conversely, if \(\epsilon_0,\epsilon_1\to0\) at fixed geometry while a sequence of exact equilibria exists, the necessary physical squared energy diverges at least as \((m-\mu_0\|X\|_1\epsilon_1)/(92Me+4Ld)\). The conclusion also excludes a putative sequence with rapid changes in its flux or current periods.

At the N-275/N-285 dilute launch the actual scalar pressure is a radial function of \(r\) on the transition. A regular scalar moment of the N-275 evolution converging back in physical \(C^1\) on the chosen compact band therefore stays inside the excluded neighborhood for some positive initial time. This applies to an equilibrium required to reproduce the **full local pressure profile** of that history with one preassigned energy cap. Keeping a few core pressure floors or transport readouts permits different profiles. The estimated early interval has no universal gate-length lower bound. The dense pressure-matched launch has constant pressure at time zero and lacks the negative-work band used here.

The threshold is also specific to finite aspect ratio. For instance, \(G=[((R^2-R_0^2)/(2R_0))^2+Z^2]/2\), \(\psi=\lambda G\), \(I(\psi)^2=I_0^2-2\lambda\psi\), \(p(\psi)=p_0-\lambda\psi/(\mu_0 R_0^2)\) solve the Grad–Shafranov equation wherever \(I^2>0\). In fact \(\Delta^*\psi=\lambda(R^2/R_0^2+1)\). The surfaces are circles in the \(((R^2-R_0^2)/(2R_0),Z)\) plane and deviate from the unshifted Euclidean tori by \(O(r^2/R_0)\) locally. This supplies an explicit distortion scale for nearby shapes across *different* major radii. Extending this solution to the prescribed outer wall and recovering the original current-free transforms would require additional conditions.

The Lean companion proves the variational identities and norm estimates in (2), the two-operator magnetic-stress comparison, the numerical-constant implication (3), the opposite-angle sign, the energy floor and the early-time exclusion from convergence of the measured errors. The identification of geometric multipliers and their stated distortion bounds, the cohomology-to-exactness reduction, and the pressure regularity of a chosen physical history are the geometric or analytic inputs. [Formal declarations](../../../PlasmaLean/Design/WarpedPressureStability.lean)
