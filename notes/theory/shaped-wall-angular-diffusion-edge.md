# What angular diffusion forces at a specular material

| Field | Value |
| --- | --- |
| ID | N-444 |
| Kind | Differential collision law, counterexample and finite-gate boundary moment test |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-275 kinetics, N-285 heat readout, N-392 pressure curve, N-404 core tracking, N-416 inferred common target, N-442 cold-edge BGK clock |
| Requires | For the transport test, a stationary specular wall, \(E=0\), neutral D/e pressure accounting, a semiclassical electron spin cap, the stated raw thermometry, and a regular gas-side electron moment balance. |
| Produces | An exact differential-law gas tracking the nominal pressure with electron heat below 300 W/m². Two measurements of the spatial transport needed for a Lorentz-scattered edge to meet thermometry and the 600 W/m² peak. |
| Status | Lean verifies the normal-square angular generator, the incidence comparison, the filled-ball numbers, retained counts, integrated transport test, finite-pulse rejection for insufficient export and energy headroom. The boundary PDE identification, radial preparation and first-order ion transport are manuscript arguments. |
| Last updated | 11 December 2026 |

The thermal amount inferred at the wall from charge counts, zero mean momentum and charged kinetic energy does not by itself force an angular-scattering electron operator to supply any particles in the 80–160 eV detection shell. There is an explicit shaped-vessel gas with electron heat below **300 W/m²** through the entire nominal pressure ramp. Its deuterons fail the material thermometer. Enforcing that thermometer instead gives a quantitative alternative. A speed-independent Lorentz clock of at least \(19700\ {\rm s^{-1}}\) requires the gas to export a normal angular moment at the wall whose time-integrated divergence is at least **168,433,800 W/m²**. A speed-dependent Lorentz test needs only a **100/s** clock on electrons below 10 keV over the final 0.1 s, together with both thermometers. [Finite-pulse heat observable](shaped-wall-protected-pulse-performance.md) · [Earlier positive-source comparison](shaped-wall-cold-edge-collision-clock.md) · [Lean inequalities](../../PlasmaLean/Design/AngularDiffusionEdge.lean)

## Which part of the collision operator can populate a speed interval?

Write \(r=|\boldsymbol p|\), \(\omega=\boldsymbol p/r\), and use the unaveraged electron equation with collision term
\[
 C_e f=\tfrac12\nu(t,x,r)\Delta_{S^2} f .
\]
This Lorentz test-particle operator changes direction at fixed speed. Full angular diffusion includes the angular derivative in the azimuth as well as pitch. At \(E=0\), the magnetic dynamics and specular reflection at a stationary wall also preserve \(r\). Thus every spatially homogeneous radial electron distribution gives an exact stationary solution at every angular scattering rate, and any initially empty speed interval stays empty absent supply through an inlet or another collision term. In a closed vessel the number in each speed interval is conserved. Abel et al. treat pitch-angle scattering and energy diffusion as distinct pieces in a like-particle model and give the mass-ratio electron–ion expansion. Fu, Zhang and Qin analyze the energy-preserving pitch-angle process in a magnetized plasma. The numerical comparisons here specify a rate for the written operator. A thermal benchmark for another collision law does not set the energy-resolved \(\nu\). [Abel et al., *Linearized model Fokker–Planck collision operators*](https://arxiv.org/abs/0808.1300) · [*An explicitly solvable energy-conserving algorithm for pitch-angle scattering*](https://www.sciencedirect.com/science/article/abs/pii/S0021999121006628)

Consider the whole shaped specular vessel with its fixed harmonic magnetic field, \(E=0\), and a fuel-free homogeneous D/e gas of count \(n=10^{22}\ {\rm m^{-3}}\) per species. Use the spin cap \(g=2/h_{\rm P}^3\), \(h_{\rm P}=6.62607015\times10^{-34}\ {\rm J\,s}\). Occupy a ball of radius \(p_b\) at \(0.9g\), with \(4\pi (0.9g)p_b^3/3=n\). The electron velocity is \(\boldsymbol v=\boldsymbol p/(\gamma m_e)\) and \(K=r^2/[m_e(\gamma+1)]\) is its kinetic energy. The normalized one-way cosine on a sphere is \(1/4\). Direct radial integration gives
\[
 Q_e=\tfrac14\int K|v| f_e\,d^3p
 \le \frac{n p_b^3}{16m_e^2}
 =\frac{3n^2}{64\pi(0.9g)m_e^2}<291\ {\rm W/m^2},\qquad
 p_e\le\frac{np_b^2}{5m_e}<0.12\ {\rm Pa}.
\]
Convolve with a sufficiently small smooth compact radial probability kernel in momentum. This preserves the count and occupancy ceiling and gives \(p_e<1\) Pa, \(Q_e<300\ {\rm W/m^2}\) and support below \(10^{-3}\) eV. These statements hold at every material point and time. The incident electron fluence is less than \(450\ {\rm J/m^2}\).

The deuterons can supply the rest of the **actual** strictly increasing N-404 \(h(t)\) on \(0\le t\le1.5\) s with a count- and energy-conserving differential equation. Let \(m=m_Dc^2\) be in energy units and let their one-particle pressure weight at kinetic energy \(K\) be
\[
 w(K)=\frac{K(K+2m)}{3(K+m)}
     =\tfrac13(K+m-m^2/(K+m)).
\]
Use two smooth compact radial distributions, each at full count \(n\). One is on a positive low-energy annulus of full-count pressure less than 1 Pa, and the other at \(\gamma\ge1000\). A unique convex mixing weight gives initial pressure \(p_{D,0}=h(0)-p_e\). Then
\(3(1000/1001)(p_{D,0}-1)<U_D\le3p_{D,0}\), since \(K/w=3\gamma/(\gamma+1)\). The mean kinetic energy \(\bar K=U_D/n<901\) eV obeys \(\bar K<10^{-6}m\), and \(n w(\bar K)>959000\) Pa. The nominal pressure stays below 955137 Pa. [Initial pressure preparation](shaped-wall-synchronized-buffer.md) · [Full nominal pressure bounds](shaped-wall-full-buffer-tracking.md)

On the initial probability law of \(K_0\), set \(K_a=\bar K+a(K_0-\bar K)\), \(0\le a\le1\), and \(P(a)=n\mathbb E w(K_a)\). This preserves the mean energy. For \(a>0\), \(P'(a)=n\,\mathrm{Cov}(w'(K_a),K_0)<0\). Indeed \(w''=-2m^2/[3(K+m)^3]<0\), and the covariance is half the expectation of \(\big(w'(K_a)-w'(K'_a)\big)(K_0-K_0')\) for independent copies. It is negative on a positive-measure set. The two endpoint pressures and strict monotonicity give a unique continuously differentiable \(a(t)>0\) throughout the gate with \(P(a(t))=h(t)-p_e\), \(a(0)=1\). The nonnegative rate \(k=-a'/a\) is finite on the closed gate. The time-dependent pushforward energy density \(N_D(K,t)\) solves
\[
 \partial_t N_D+\partial_K[k(t)(\bar K-K)N_D]=0.
\]
The support remains a compact subset of \(K>0\), giving a smooth radial momentum density on its support. The homogeneous kinetic law adds the corresponding radial momentum divergence, obtained using \(\dot r=k(\bar K-K)/|v|\); a smooth extension outside the attained support is harmless. A Lorentz angular term for D also vanishes on this state. Both species remain spatially uniform and radial, the specular boundary condition holds, their currents vanish, and the stationary harmonic Maxwell field and the spatially constant scalar pressure solve force balance. This engineered ion equation conserves number, energy and, for this radial solution, the zero vector momentum. Its purpose is to match a prescribed finite pressure history with a differential model; it is not a derivation of deuteron Coulomb kinetics.

All local N-416 count, zero-tilt and raw-pressure conditions hold in this gas. The common Jüttner distribution *inferred* by matching the charged energy has the N-416 temperature and the N-442 positive shell bound. Its electron component never appears as an additive gain in the differential equation above. The D pressure temperature \(p_D/(n e_0)\) already exceeds 299 eV at launch, where \(e_0=1.602176634\times10^{-19}\) J/eV. This isolates the electron-source inference without claiming the charged gross readout or the protected burning core for this fuel-free example. [Matched energy and shell](shaped-wall-variable-target-refill.md)

## What a differential angular clock requires at the actual wall

Fix a regular stationary material point \(y\) and freeze its Euclidean unit normal \(\boldsymbol n_y\) while taking gas-side spatial derivatives. Write \(u=\omega\cdot\boldsymbol n_y\), \(W=K|v|\). At time \(t\) at this point measure
\[
 M=\int W f_e\,d^3p,\quad \Psi=\int W u^2 f_e\,d^3p,\quad
 Q=\int W u_+ f_e\,d^3p .
\]
Specularity gives \(0\le\Psi\le\int W|u|f_e=2Q\). Let \(F_n(x)=\int W u^2\boldsymbol v f_e(t,x,p)\,d^3p\) with the same frozen normal. If \(\nu(t,y,r)=b(t,y)\), the gas-side kinetic equation gives
\[
 \partial_t\Psi+\operatorname{div}_x F_n\big|_{x=y}=b(M-3\Psi). \tag{1}
\]
The angular identity \(\Delta_{S^2}u^2=2-6u^2\) gives the right side. In the magnetic term the factor \(u(\omega\times B)\cdot\boldsymbol n_y\) is odd under normal reflection. Its other factors are radial, so its integral in the specular trace is zero. The conclusion allows arbitrary smooth magnetic curvature and wall shape. For a weak solution use (1) integrated in time with absolutely continuous \(\Psi\) or separately measured endpoints and integrable gas-side divergence. A boundary value of \(f_e\) alone need not supply this derivative. The sign of this divergence is measurable from the spatial dependence of \(F_n\); although \(F_n\cdot\boldsymbol n_y=0\) at the wall, its derivative can have either sign.

To bound \(M\), impose the electron spin ceiling, neutral D/e counts and the actual raw D pressure temperature at most 100 eV. On the fixed harmonic guide the total scalar pressure at the wall is \(h(t)\ge480652\) Pa. When \(n\ge2.99\times10^{22}\ {\rm m^{-3}}\), compare with the filled electron ball \(|p|/m_e\le11110\ {\rm m/s}\). Its count is less than this threshold and its radial \(W\) moment exceeds **9300 W/m²**. In detail \(W=r^3/[m_e^2\gamma(\gamma+1)]\) is increasing, and at ball radius \(R=m_e v_0\)
\[
 n_B=(4\pi/3)gR^3,\qquad
 M_B\ \ge\frac{4\pi g m_e^4 v_0^6}{6(1.000001)(2.000001)} .
\]
The bound uses \(\gamma\le1.000001\) on the two trial balls. For any occupied \(f\) of at least this count, \((W-W(R))(f-g\mathbf1_{r\le R})\ge0\) pointwise, giving \(M\ge M_B\). At lower \(n\), \(p_e\ge480652-ne_0(100)>1500\) Pa. Electrons with speed below 20000 m/s carry less than 4 Pa, by \(p_{\rm slow}\le n m_e(1.000001)(20000)^2/3\). The faster electrons obey \(W/w\ge1.5|v|\), so \(M\ge30000(p_e-4)>9300\ {\rm W/m^2}\) there as well. This bound allows all electron angular distributions and has no electron thermometer premise. [Momentum ball comparison](../../PlasmaLean/Design/DriftingThermalWall.lean) · [Semiclassical material occupation](shaped-wall-gyrophase-density.md)

The heat peak \(Q\le600\ {\rm W/m^2}\) now gives \(M-3\Psi\ge5700\ {\rm W/m^2}\). Integrating (1) from launch to 1.5 s with \(b\ge19700\ {\rm s^{-1}}\) yields
\[
 \int_0^{1.5}\operatorname{div}F_n(t,y)\,dt
 \ \ge\ 1.5(19700)(5700)-1200
 =168433800\ {\rm W/m^2}. \tag{2}
\]
These units describe the time integral of the divergence of an energy-speed moment, not deposited fluence. A regular solution with zero or insufficient integrated export fails the finite peak test. For example, if the divergence is nonpositive throughout, integrating on only 11 µs already rules out a sustained 600 W/m² bound, since \(19700(5700)(11\times10^{-6})>1200\). A pointwise bound applies on the same measured patch; comparison with a whole-material **mean** needs either pointwise measurements as above everywhere or the material-average version below.

For normalized area averages take the radial cost of the averaged momentum distribution. It still obeys the Pauli cap; neutrality, averaged scalar pressures and the density-weighted D thermometer give exactly the same two count cases. The averaged \(\Psi\) uses each local normal and still obeys \(\overline{\Psi}\le2\overline Q\). Equation (2) follows for the mean when \(b=b(t)\) is common across the material. If \(b\) varies in space, use pointwise premises, or measure the actual weighted source \(\overline{b(M-3\Psi)}\). The product of independent averages cannot substitute for it.

## A frequency varying with the momentum magnitude

In the final interval \(1.4\le t\le1.5\) impose both raw thermometers and keep only the speed band \(K\le10\) keV. The nominal pressure bounds \(h\ge(2/3)n_0e_{\rm keV}(90+19.35t+0.4t^2)>629000\) Pa, \(n_0=5\times10^{19}\ {\rm m^{-3}}\), imply \(n>1.95\times10^{22}\) by \(h\le200e_0n\). On the omitted band \(r|v|=K(1+1/\gamma)>19800\) eV, using monotonicity and its value at 10 keV. The 100 eV electron thermometer therefore bounds its number by \(300n/19800<0.0152n\). The remaining electron count exceeds \(1.92\times10^{22}\ {\rm m^{-3}}\). The occupied-ball estimate at \(v_0=9585\ {\rm m/s}\) gives \(M_{\rm low}>3830\ {\rm W/m^2}\). [Hot pressure and retained electron fraction](../../PlasmaLean/Design/GyrophaseDensity.lean)

Assume \(\nu(t,y,r)=b(t,y)\eta_y(r)\) on the retained band with \(\eta_y(r)\ge1\). Use \(W u^2/\eta_y(r)\) on that band as the angular test, freezing \(\eta_y\) together with \(\boldsymbol n_y\) when differentiating in \(x\). It is time independent at a given \(y\). Angular and magnetic motions preserve the band. The angular production becomes \(b(M_{\rm low}-3\Psi_{\rm low})\), while the stored weighted moment \(\Psi_\eta\) is at most \(2Q\). A solution with \(Q\le600\) and \(b\ge100\ {\rm s^{-1}}\) consequently obeys
\[
 \int_{1.4}^{1.5}\operatorname{div}F_{n,\eta}(t,y)\,dt
 \ \ge\ (0.1)(100)(3830-3600)-1200
 =1100\ {\rm W/m^2}.
\]
This allows the deflection frequency to tend to zero at high energy. It covers an inverse-cube speed profile on the retained band, normalized by its value at 10 keV, even if the profile is singular at zero; use a radial cutoff and dominated convergence for the weighted transport and collision pairings. The normalization \(100\ {\rm s^{-1}}\) is a measured or specified differential rate. An arbitrary time-varying spectral *shape* adds a time derivative of the inverse profile in the test. A speed-dependent clock cannot in general be pulled out of (1). The same area-measure provisions apply. Both bounds use the regular specular **incoming and reflected** trace to price transport at a finite-size real material. Additional collisional energy diffusion, an electric field, or a material emission law contribute terms of their own to the moment equation.

If *both* species obey pure angular scattering, the radial scalar-pressure weight also lies in the null space. In a source-free D/e subvolume of volume V whose outer wall is specular, pressure tracking requires net inward pressure-weighted particle transport of exactly V[h(b)−h(a)] over any interval [a,b]. This follows by multiplying both kinetic equations by their respective radial w and integrating. The N-392 nominal first-second pressure rise exceeds 105470 Pa. A closed gas with no inner pressure supply then fails pressure tracking even at arbitrarily large angular rates. The constructed ion radial drift above supplies pressure locally at fixed energy. [Exterior pressure-production identity](shaped-wall-exterior-pressure-production.md)
