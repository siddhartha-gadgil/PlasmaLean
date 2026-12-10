# Stability of a rigid-wall fluid along the homogeneous radiating burn

| Field | Value |
| --- | --- |
| ID | N-269 |
| Kind | Frozen ideal energy principle, finite-pulse fluid estimates and a kinetic pressure comparison |
| Addresses | G-1, G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-220 for the vessel and harmonic field, N-258 and N-261 for the specular homogeneous burn, binary energy bounds and pressure history |
| Dependency requirement | Rigid perfectly conducting fixed wall, full-volume spatially uniform plasma, original time-independent harmonic guide, comoving ideal-fluid mass loss. Each pulse estimate specifies its perturbation source law. |
| Status | Spatial energy identities and kinetic moment comparisons derived below. Lean checks nonnegativity of the reduced Hessian, the programmed pressure coefficient, differential comparison, source matrix estimate and numerical energy factors. |
| Last updated | 10 December 2026 |

The N-261 specular comparator supports a **nonnegative frozen ideal-MHD Hessian for every admissible displacement** on the original shaped domain at every time. There is also a time-dependent result. A fluid closure with density-squared reactions and square-root-temperature radiation, calibrated to the actual homogeneous pressure and charged rest mass, has perturbation-energy amplification **below 11 at nominal cooling and below 17 through double cooling** throughout the first 4% burn. These dimensionless factors bound energy and correspond to norm factors \(\sqrt{11}\) and \(\sqrt{17}\). They cover the full device and any nonnegative, locally integrable common BGK frequency, including sudden changes. Perturbation temperature and composition affect the assumed source law, so the conclusion for this fluid has a different scope from stability of the four kinetic distributions. [Homogeneous burn](shaped-wall-coupled-collisional-burn.md) · [Radiating branch](shaped-wall-radiative-pulse.md) · [Lean energy checks](../../PlasmaLean/Theory/Stability/ReactingWallEnergy.lean)

## The rigid-wall Hessian on the actual field

Let \(\Omega\) be the original vessel and \(H\) its harmonic Neumann guide, with \(\nabla\cdot H=\nabla\times H=0,\ H\cdot n=0\). The rigid wall directly supports the uniform pressure \(p(t)>0\). For ideal displacements \(\xi\cdot n=0\) at a frozen time, the quadratic potential-energy Hessian is

\[
2\delta W_t[\xi]=\int_\Omega
 \left(\mu_0^{-1}|\nabla\times(\xi\times H)|^2
             +\gamma p(t)|\nabla\cdot\xi|^2\right)\,dx,\qquad \gamma>1.
\]

One derivation also handles the boundary curvature and the longitudinal flux. Along a smooth, boundary-preserving ideal deformation \(F\) connected to the identity, the transported field \(B_F\) satisfies \(\int_\Omega H\cdot(B_F-H)=0\). Indeed the derivative is \(\int H\cdot\mathrm{curl}(u\times B_F)=0\) because \(H\) is curl free and \(u\times B_F\) is normal at the wall. The change in magnetic energy is exactly \(\|B_F-H\|_2^2/(2\mu_0)\). For Jacobian \(J\), the adiabatic internal energy is \(p(t)\int J^{1-\gamma}/(\gamma-1)\). The vessel volume \(\int J\) is fixed. Differentiating twice gives the pressure term above. The inequality extends by continuity to the ideal electric and compression energy domain. In particular it includes every repeat sector and all axial wavelengths. Taking \(\xi=H\) gives a nonzero null displacement. The named frozen C3 result is nonnegative ideal energy with a fixed wall and conserved ideal flux; displacement coercivity and stability of a free or resistive boundary require different data. [Bernstein, Frieman, Kruskal and Kulsrud, §3](https://doi.org/10.1098/rspa.1958.0023) · [Project stability conventions](../formalization/00-model-contracts.md)

A positive bulk modulus can also be read from the instantaneous spectra under reversible isotropic momentum compression \(p_{\rm mom}\mapsto J^{-1/3}p_{\rm mom}\), with densities scaled by \(J^{-1}\). For \(q=p_{\rm mom}\cdot v/2\), \(p_{\rm mom}\cdot\nabla q=q(1+\gamma_{\rm rel}^{-2})\). Differentiation puts the resulting bulk modulus between \(4p(t)/3\) and \(5p(t)/3\), including nonthermal isotropic ash. The pulse model below chooses the standard single-fluid \(\gamma=5/3\); the instantaneous isotropic-compression calculation does not close a dynamical anisotropic stress.

## Time-dependent source and perturbation equations

For the isotropic-CM N-261 branch let \(b\) be reactions per initial D–T pair, and let \(\rho=n_0[(1-b)(m_D+m_T)+2m_e+bm_\alpha]\) be classical charged rest-mass density. Write \(p_M(t)\) for the pressure at the common energy-matched Jüttner target, \(A(t)\) for the reaction increase of the actual pressure per unit time, and \(C(t)\) for the actual electron radiation pressure loss per unit time, both in Pa/s. These use the moment \(q\); generally \(C\) is smaller than \(2/3\) times the radiative energy loss. The kinetic moment equation is exactly

\[
p'=\nu(p_M-p)+A-C,\qquad d=-\rho'/\rho\ge0.
\]

Consider a single-fluid state \((\varrho,u,B,P)\) on the same vessel and put \(X=\varrho/\rho(t)\). Use ideal induction, \(\nabla\cdot B=0\), \(u\cdot n=B\cdot n=0\), and

\[
\begin{split}
D_t\varrho+\varrho\,\nabla\cdot u&=\rho'(t)X^2,\\
\varrho D_tu&=-\nabla P+\mu_0^{-1}(\nabla\times B)\times B,\\
D_tP+\gamma P\nabla\cdot u
 &=\nu(t)(p_M(t)X-P)+A(t)X^2-C(t)X^{3/2}\sqrt{P/p(t)} .
\end{split}
\]

In conservative momentum balance the lost mass takes local bulk velocity \(u\) with it. This specifies the momentum source. Neutrons and photons leave the charged-fluid energy ledger. The homogeneous state \((\rho,0,H,p)\) solves these equations exactly. At fixed normalized spectra a density change multiplies the binary reaction and free–free moments by \(X^2\); the local BGK target pressure scales by \(X\). The stated continuation to independent pressure changes freezes the fusion moment per pair and the target temperature and gives the radiative loss a \(\sqrt{P/(pX)}\) temperature factor. The latter is the thermal nonrelativistic free–free scaling. Its use at perturbed nonthermal spectra is a constitutive choice. This single-fluid perturbation space has shared composition coefficients; it has no independent electron-temperature or ash fraction variable.

Write \(v=\delta u,\ h=\delta B,\ x=\delta\varrho/\rho,\ y=\delta P/p-x\). Then \(y\) is the relative effective temperature perturbation in this closure. Set \(M=p_M/p,\ H_1=A/p,\ C_1=C/p,\ l=p'/p\). Direct linearization gives

\[
\begin{split}
\rho\,\dot v&=-p\nabla(x+y)+\mu_0^{-1}(\nabla\times h)\times H,
&\dot h&=\nabla\times(v\times H),\\
\dot x&=-\nabla\cdot v-dx,
&\dot y&=-(\gamma-1)\nabla\cdot v+(H_1-C_1+d)x+
              (-\nu M-H_1+C_1/2)y .
\end{split}
\]

The pressure work and ideal induction cancel in the derivative of

\[
\mathcal E=\tfrac12\int_\Omega
 \left(\rho|v|^2+\mu_0^{-1}|h|^2+p x^2+\frac{p}{\gamma-1}y^2\right)dx .
\]

There is no surface power because \(v\cdot n=0\) and \(v\times H\) is normal. For the two thermal coordinates \(x,\ z=y/\sqrt{\gamma-1}\), the remaining integrand of \(2\mathcal E'\) is \(-d\rho|v|^2\) plus \(p\) times

\[
[\nu(M-1)+H_1-C_1-2d]x^2
  +[-\nu(M+1)-H_1]z^2
  +2k(H_1-C_1+d)xz,\qquad k=(\gamma-1)^{-1/2}.
\]

## A sign from the actual kinetic evolution

In keV per initially loaded pair put \(Q=3p/(2n_0 j_{\rm keV})\), \(D=U-Q\), and \(D_M=\sum_s N_s d_s(\theta)\), with \(d_s(\theta)=u_s(\theta)-3\theta/2\). Equal total energies give \(p_M\le p\) exactly when \(D\le D_M\). At launch there is equality. Every reaction adds at most 6.1 keV to \(D\), the maximum for a newborn alpha; subtracting fuel deficits only reduces the gain. Radiation lowers the electron deficit. Thus \(D'\le\nu(D_M-D)+6.1b'\).

The common target satisfies \(D_M'\ge6.1b'\) throughout the burn. Here are the estimates underlying this sign.

1. For the thermal kinetic energy \(K\), integration by parts gives \(3\theta=\mathbb E[K+mK/(m+K)]\). Differentiating the second expectation yields \(\mathrm{Cov}(mK/(m+K),K)/\theta^2\ge0\), because both functions increase. Hence \(0<u_s'\le3\). The thermal stoichiometric contribution to \(U'\) is \((u_\alpha-u_D-u_T)b'\le0\) since \(u_\alpha\le3\theta\) and \(u_D,u_T\ge1.5\theta\). N-261 gives \(U'\ge3020b'-9.4\ge1030b'\), using \(b'\ge0.005(1.749-20b)\ge0.004745\) while \(b\le0.04\). Consequently \(\theta'\ge(1030/12)b'\). At nominal cooling \(U'\ge2020b'\).
2. Each electron satisfies \(d_e'(\theta)>0.08\) for \(15\le\theta\le44\) keV. For \(D_e(K)=K^2/[2(m+K)]\), \(D_e'=(1-(1+K/m)^{-2})/2\). In \(s=K/\theta\) the thermal density is gamma with shape \(3/2\) tilted by \(w=(1+as)\sqrt{1+as/2},\ a=\theta/m\). Differentiating \(\mathbb E[D_e(\theta s)]\) gives a term \(\mathbb E[sD_e'(\theta s)]\) and a nonnegative covariance, since \(\partial_\theta\log w\) increases with \(s\). The first term is bounded below by its expectation under the untilted gamma law since \(w\) and its integrand increase with \(s\). At \(a_0=15/512\le a\), that integrand is at least \(a_0s^2/(1+a_0s)^2\ge a_0s^2(1-2a_0s)\). The gamma second and third moments are \(15/4,105/8\), yielding \(a_0(15/4-2a_0\,105/8)>0.08\). Every thermal ion defect also increases with temperature by monotone covariance.
3. The explicit change in species counts costs at most \((d_D+d_T)b'<0.01b'\), by the N-258 single-ion defect bounds. The two electrons therefore give \(D_M'\ge2(0.08)\theta'-0.01b'>6.1b'\) wherever \(b'>0\). Integrating \((D-D_M)'\le-\nu(D-D_M)\) now proves \(0<M\le1\) for every locally integrable common relaxation rate. This conclusion concerns the actual scalar moments. It does not impose monotonicity on \(p(t)\).

The positive pressure input also exceeds radiative pressure loss: in half-trace units the reaction adds at least \((3020-6.1)b'>14.3\) keV/s and radiation removes at most 9.4. Thus \(H_1\ge C_1\ge0\).

## A bound on every prefix of the burn

In the source quadratic form the collision terms are nonpositive because \(M\le1\). The mixed term is at most \(2k(H_1+d)|xz|\). The matrices for heating and mass loss, after bounding the mixed sign and dropping the negative radiation diagonal, are

\[
\begin{pmatrix}1&k\\k&-1\end{pmatrix},\qquad
\begin{pmatrix}-2&k\\k&0\end{pmatrix}.
\]

Their largest eigenvalues for \(\gamma=5/3\) are \(\sqrt{5/2}<1.582\) and \(\sqrt{5/2}-1<0.582\). Consequently

\[
\mathcal E(t)\le\mathcal E(0)
  \exp\!\left(1.582\int_0^t A/p\,ds+0.582\int_0^t d\,ds\right).
\]

The actual pressure supplies the denominator. From \(U_0\ge90,\ D<16\) and \(U'\ge g b'\) we get \(Q\ge74+g b\), with \(g=1030\) at double cooling and \(g=2020\) at nominal cooling (also at any smaller multiplier). The accepted mean alpha addition gives \(A/(2n_0j_{\rm keV}/3)\le4110 b'\). Thus \(\int A/p\le(4110/g)\log(1+0.04g/74)\). At four-percent burn the charged rest mass has fallen by less than 0.84%, because \((m_D+m_T-m_\alpha)/(m_D+m_T+2m_e)<0.21\). Hence \(\int d=\log(\rho(0)/\rho(t))<0.009\). The stated factors 11 and 17 follow on every prefix through the gate, which occurs before 6.2 s. This is an a priori estimate for solutions of the linear initial-boundary problem, independent of the number of toroidal repeats. For measurable coefficients the integrating-factor argument uses absolutely continuous energies. Smooth data give the differential identity directly; compatible Galerkin projections preserve the pressure and induction pairings and the same bound. [Thermal and radiative coefficients](shaped-wall-radiative-pulse.md) · [Physical nuclear masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48) · [Exact factor checks](../../PlasmaLean/Theory/Stability/ReactingWallEnergy.lean)

As a comparison, a fluid with **programmed volumetric fusion and BGK target** has a contractive mechanical energy. Use a comoving fractional mass source \((\rho'/\rho)\varrho\) and pressure source \(\nu(p_M-P)+A-C\sqrt{P/p}\). With \(\pi=\delta P\), the quadratic energy is \(\mathcal E_0=\int [\rho|v|^2+|h|^2/\mu_0+\pi^2/(\gamma p)]/2\). Its kinetic contribution changes at fractional rate \(\rho'/\rho\le0\); the remaining pressure contribution changes at rate \(2(-\nu-C/(2p))-p'/p=-[\nu(p_M+p)+A]/p\le0\). This estimate does not control an independent entropy or density perturbation. Both sourced PDEs reproduce the same spatially homogeneous burn, and the density-responsive estimate above controls that extra coordinate.

A measured temperature sensitivity can be inserted without repeating the spatial estimate. Replace fusion and radiation by \(AX^2 F(t,Y)\) and \(CX^2 G(t,Y)\), where \(Y=P/(pX)\) and \(F(t,1)=G(t,1)=1\). Write \(\eta=\partial_Y F(t,1)\) and \(\beta=\partial_Y G(t,1)\). The linear thermal equation gains \([\eta H_1-(\beta-\tfrac12)C_1]y\), so the energy exponent increases by at most \(2\int_0^t[\eta H_1-(\beta-\tfrac12)C_1]_+\,ds\), where the positive part is evaluated at time \(s\). This bound accepts independently validated microscopic response derivatives. The homogeneous radiation moments alone do not supply them.

The kinetic equations supply \(p,\rho,\nu,p_M,A,C\) on the orbit. They do not fix the pressure derivative of a one-fluid nuclear heat source, comoving momentum transfer under neutron emission, perturbations to the BGK temperature matcher, anisotropic stress, or a microscopic wall reflection law for non-isotropic perturbations. This distinction can be tested exactly: add \(\kappa(t)(P-p(t))\) to either pressure source. The homogeneous history and every frozen ideal Hessian are unchanged. The spatially uniform isochoric perturbation with \(v=h=x=0\) acquires the multiplicative factor \(\exp(\int\kappa)\) in its pressure variation. Thus no general pulse amplification bound can follow from the base rates and frozen Hessians alone. Temperature feedback, kinetic microinstabilities, a movable plasma–vacuum interface, material heat and traction, and nonlinear stability of the radiating kinetic burn remain independent requirements. [Field on derivatives of the thermal source, §II](https://doi.org/10.1086/148317) · [Shaped-wall material traction](shaped-wall-sheath-traction.md)
