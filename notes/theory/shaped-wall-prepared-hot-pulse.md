# Prepared hot fuel and exact angular transport on a straight guide

| Field | Value |
| --- | --- |
| ID | N-436 |
| Kind | Positive reacting preparation, full-gate graded pressure control, and an exact nonuniform kinetic–Maxwell solution |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-256 for the accepted channel, N-275 for the kinetic and Maxwell model, N-404 for the nominal hot pressure history, N-432 for spatial feedback in an analytic Fourier norm, N-435 for the singular hot control and its full-gate negative pressure response |
| Requires | A small positive preparation time and freely prescribed positive local common BGK rates for the graded construction. Both spatial examples use a straight uniform magnetic field and periodic spatial coordinate parallel to it. The angular example also satisfies Maxwell using the actual current. |
| Produces | Real forward preparation from zero ash followed by 1.5 s of exact nominal pressure tracking with graded active fuel on a prescribed guide. Separately, a self-consistent spatially nonuniform angular distribution gives the exact nominal reaction and field histories with a terminal one-way tritium flux change above \(1.5\times10^{17}\) m⁻²s⁻¹ on a local interior detector. |
| Status | Kinetic preparation, continuation and reaction/Maxwell identification are manuscript proofs. Lean verifies initial reaction-slope matching, the operational margin, grading retention, characteristic phases, the angular moment integrals and cumulative transfer bound, positivity comparison and the one-way flux arithmetic. |
| Last updated | 11 December 2026 |

An initially burning, spatially graded gas can follow the **original 1.5 s hot pressure curve** after a short physical preparation. The spatially varying rate and kinetic pressure close on a prescribed straight guide. A second construction gives an **exact self-consistent reacting Maxwell solution** on a straight periodic guide throughout that same gate. Its distribution varies with position and its one-way tritium transport changes, even though the fuel number density, collision target, electric current, reaction output and pressure are exactly the nominal ones. The two constructions address different measurements. [Lean results](../../PlasmaLean/Design/PreparedHotPulse.lean)

## Prepare a hot reference with a uniformly regular operating control

Use seconds. Normalize densities by the original \(n_0\), energy and pressure by \(n_0\) times one keV, and let \(h(t)\) be the nominal unit-rate reacting core pressure. The homogeneous nominal ODE gives a real analytic extension of this *scalar function* to negative times near ignition. Fix a sufficiently small \(\tau>0\) and start the new physical gas at \(t=-\tau\) with zero ash. Set
\[
 r=\frac{h'(-\tau)}{h'(0)}>0,\qquad
 f_D=\sqrt r\,M_{D,15},\qquad f_T=\sqrt r\,M_{T,15},\qquad N_e=2\sqrt r .
\]
Both thermal parents have unit-count prototypes. The accepted incident product is multiplied by \(r\), hence the true initial raw reaction-pressure source is \(h'(-\tau)\). The common zero-tilt target must have \(\theta_*=h(-\tau)/(4\sqrt r)\). Prescribe total charged kinetic energy \(\sum_i N_i u_i(\theta_*)\) and raw pressure \(h(-\tau)\) by adjusting the electron law. Three signed compact radial packets tune electron number, kinetic energy and raw pressure. Their fixed moment matrix is invertible as in N-435. All corrections tend to zero at \(\tau=0\), preserving positivity and the electron spin bound on the packet supports. Both the actual pressure and the matched pressure equal \(h(-\tau)\). All particles in this preparation are nonnegative. Only \(h,h',h''\) in the controller are evaluated from the analytic extension. [Singular hot control](shaped-wall-hot-pressure-control.md)

For clarity, let \(Q\) be the true reaction, \(G=M-f\), \(R=p(Q)\), \(P_M=p(M)\), and \(z=P_M-h(t)\). N-435's singular equations use
\[
 C=dP_M[Q]-h',\quad H=(h''-dR[Q])/C,\quad \beta=1+dR[G]/C .
\]
At \((\tau,z)=(0,0)\) one has \(C=D'_h(0)<0,\ G=0,\ \beta=1,\ H=1\). In elapsed time \(u=t+\tau\) the coefficients use \(h(u-\tau)\); the initial packet coefficients, the shifted scalar data and all state maps are analytic in \(\tau\) near zero. The integral inverse of \(z\partial_z+\beta_0\) in N-435 has norm at most two for \(\Re\beta_0>1/2\). Its contraction disk and regular coefficient neighborhoods can therefore be taken common for small \(\tau\). With \(z'=C\), some \(u_0,c_0>0\) give \(z\le-c_0u\), with \(1/2<\bar\nu<3/2\), for \(0\le u\le u_0\) after shrinking that neighborhood. The two exact source and pressure identities at \(u=0\) give \(\bar p=h(t)\). Gain/loss positivity then holds on every forward physical step.

Take a fixed \(0<\delta<u_0/2\) in the operating time coordinate and \(\tau<u_0/2\). At \(t=\delta\) the resulting state converges to the nominal state there as \(\tau\downarrow0\). On \([\delta,1.5]\) the nominal denominator \(P_M-h<-740(1-e^{-t})\) Pa is bounded away from zero. Ordinary continuous dependence for \(\bar\nu=(h'-R)/(P_M-p)\) extends the physical solution through the original final time with positive bounded rate. Thus for each fixed sufficiently small \(\tau>0\), both \(\bar D=P_M-\bar p\) and \(h'-R=\bar\nu\bar D\) have a **strict uniform negative margin** on \([-\tau/2,1.5]\). This margin can shrink as \(\tau\downarrow0\). Cutting off the nominal solution at a positive age \(\xi\) would instead give an initial measured pressure \(h(\xi)>h(0)\); resetting its clock alone fails the requested starting value. The prepared reference remains homogeneous and radial, hence neutral with zero current in the original harmonic guide as well. [Hot pressure sign on the full gate](shaped-wall-hot-pressure-control.md) · [Strict increase of the original pressure](shaped-wall-full-buffer-tracking.md)

## Fuel density grading with no extra loading during the burn

Take a flat periodic gas with coordinate \(Z\) parallel to a constant guide and write \(\zeta=Z/L\) of period \(2\pi\). At the very first physical time \(-\tau\), alter the preceding parent counts by \(+\eta\cos\zeta\) for D and \(-\eta\cos\zeta\) for T, retaining the same two 15 keV prototypes. The total initial ion charge and raw pressure are unchanged. For \(0<\eta<\sqrt r\) both parents remain positive. Their actual initial reaction product has also changed and is used throughout. Keep all the original electron data and zero ash. There is no subsequent particle addition or instantaneous replacement of the prepared distribution.

Run the fixed homogeneous reference rate \(\bar\nu(t)\) until \(u=-\tau/2\), with \(E=0\). Small-data continuous dependence about the reference on this finite interval gives an \(O_\tau(\eta)\) error in the spatial analytic Fourier norm of N-432. For this first step the reaction and target give bounded analytic source operators; the linear streaming acts by Fourier multipliers of modulus one in coordinates rotating with the free magnetic motion. At \(u\), on a narrower strip both \(p_f(u,\zeta)-h(u)\) and its actual left time derivative \(p'_f(u-,\zeta)-h'(u)\) are \(O_\tau(\eta)\), by the kinetic moment equation. These are measured initial data for the next interval. Pressure need not track during this first preparatory segment.

Choose a smooth \(\chi(t)\) equal to one near \(u\), and zero from some time strictly before the operating clock starts. Prescribe the auxiliary spatial target on \([u,1.5]\)
\[
 H(t,\zeta)=h(t)+\chi(t)\big\{p_f(u,\zeta)-h(u)
 +(t-u)[p'_f(u-,\zeta)-h'(u)]\big\}.
\]
For the subsequent actual kinetic solution use
\[
 \nu(t,\zeta)=\frac{\partial_t H(t,\zeta)+L^{-1}\partial_\zeta J_w(f)-R(f)}
                         {P_M(f)-p(f)},\qquad
 J_w(f)=\sum_i\int w_i v_{i,\parallel} f_i\,d^3p .
\]
The matched target uses the actual particle counts, charged energy and total momentum vector. The numerator and denominator are strictly negative in a small common neighborhood of the prepared trajectory. This uses their margins beginning at \(u\), plus a bound on the spatial derivative on a narrower strip. At the switch the two first pressure data defining \(H\) make the computed rate equal the actual preceding rate. The moment equation gives \(\partial_t(p_f-H)=0\) and the difference vanishes at \(u\).

For the existence estimate write \(g=f-\bar f\) in free-rotation coordinates, with species momentum weight \(1+|\boldsymbol p|\) and Fourier norm \(N_\sigma=\sum_k e^{\sigma|k|}\|g_k\|\). The new inhomogeneous forcing compared with N-432 is \((\partial_t H-h')G(f)/(P_M(f)-p(f))\). It is analytic in \(\zeta\) and \(O_\tau(\eta)\) on a fixed strip. With \(D_\sigma=\sum|k|e^{\sigma|k|}\|g_k\|\), the shrinking-radius estimate is
\[
 D_t^+N_{\sigma(t)}\le C_\tau(N_{\sigma(t)}+\eta)
            +(\sigma'(t)+C_\tau/L)D_{\sigma(t)} .
\]
Fix \(\tau\), take finite \(L\) large enough to retain spare spatial radius over the full interval, then take sufficiently small positive \(\eta\). Initial finite Fourier data permit a fixed initial strip with room for the derivative estimate at \(u\) and the later Galerkin convergence strips. Gronwall and the smaller-strip difference argument of N-432 give an actual solution with \(N_\sigma\le C'_\tau\eta\). Constants may be chosen uniformly in all sufficiently large \(L\). The actual rate remains bounded and positive. Positive gain/loss iteration with that rate fixed preserves positivity, and the common hot thermal margin preserves the electron occupation ceiling. Uniqueness can be taken in \(L^1_p((1+|\boldsymbol p|)\,d^3p;C_\zeta)\), in which streaming and magnetic rotation act isometrically and the analytic solution lies. The chosen target equals \(h(t)\) on the whole operating gate. [Spatial analytic feedback and positivity](shaped-wall-controlled-pressure-transition.md)

The density grading survives. Every local reaction removes one D and one T, and each BGK source conserves its species count. Thus \(\partial_t(n_D-n_T)=-L^{-1}\partial_\zeta(F_D-F_T)\), where \(F_i\) is the actual number flux parallel to the guide. Its spatial derivative has magnitude at most \(C_\tau n_0\eta\) on a spare strip of the full solution. Enlarging \(L\) so that \((1.5+\tau)C_\tau/L\le1\) leaves \(n_D-n_T\ge n_0\eta\) at \(\zeta=0\) and \(n_D-n_T\le-n_0\eta\) at \(\zeta=\pi\) throughout. The initial accepted parent populations genuinely vary in space. The persistent quantitative bound measures the total D and T inventories over all momenta; a lower bound on the later spatial contrast of the accepted reaction rate would require a separate test.

The imposed electromagnetic field in this density-graded experiment requires an independent current source. At the initial time, radial collision and nuclear sources give no current derivative. Streaming gives
\[
 \partial_t j_\parallel=-e n_0\eta\,(\cos\zeta)'(b_D-b_T)/L,\qquad
 b_i=\mathbb E_{i,15}|\boldsymbol v|^2/3 .
\]
Here \(b_D>b_T\). Indeed \(b_i=(\theta/3m_i)\mathbb E(2/\gamma+\gamma^{-3})\) in ordinary mass units, by integration by parts. Jensen and \(\mathbb E K\le3\theta\) give \(b_D>0.99\theta/m_D\) at 15 keV, whereas \(b_T\le\theta/m_T\). Hence \(E=0\) with constant \(B\) cannot be a Maxwell solution for the whole graded preparation. At operating time zero the prepared gas already contains ash and has incurred the physical inputs of the preceding interval. Restarting a pressure measurement at zero does not remove those inputs from a whole-device energy or original-fuel account. [Current derivative of a graded gas](shaped-wall-controlled-pressure-transition.md) · [Startup accounting](shaped-wall-exterior-burn-budget.md)

## An exact spatially nonuniform Maxwell solution

Independently take the **original** radial, homogeneous nominal burn from \(t=0\) on a flat three-dimensional periodic gas, with unit rate, \(E=0\) and constant \(B=B_0e_z\). Work at nonzero perpendicular momentum, writing gyrophase \(\varphi\), pitch cosine \(\lambda=p_z/|\boldsymbol p|\), parallel speed \(v_z\), and signed \(\Omega=d\varphi/dt\), with \(|\Omega|=|qB_0|/(\gamma m)\). The free orbit preserves \(|\boldsymbol p|,\lambda\), translates \(Z\) by \(v_zt\), and rotates \(\varphi\) by \(\Omega t\). Use \(k\ne0\) from the spatial Fourier lattice, \(m\ge2\) integral, and a real, compact smooth envelope \(A(|\boldsymbol p|,\lambda)\) supported away from the axis. Given a fixed observation time \(t_*\), put
\[
 \delta f(t,Z,\boldsymbol p)=e^{-\Lambda(t)}A(|\boldsymbol p|,\lambda)
    \cos\big(k[Z+v_z(t_*-t)]\big)
    \cos\big(m[\varphi+\Omega(t_*-t)]\big),\qquad
 \Lambda(t)=\int_0^t\nu(a)\,da.
\]
The two phases are constant on free characteristics. For the nominal example \(\Lambda=t\) in seconds. [Relativistic helical characteristics](https://pages.astro.umd.edu/~mcmiller/teaching/astr601/lecture16.pdf)

At fixed \(Z,t,|\boldsymbol p|,\lambda\) the perturbation integrates to zero over gyrophase, also after multiplication by \(\cos\varphi\) or \(\sin\varphi\). Each species count, the kinetic energy, the scalar pressure, laboratory momentum and electric current therefore have their exact unperturbed values. Both the charge and the Maxwell sources are unchanged. The common matched BGK target and its physical rate are unchanged, and the entire collision correction to this perturbation is \(-\nu\delta f\). For electrons no D–T reaction operator involves the changed species. For tritons or deuterons require the support strictly above the **individual** 200 keV incident momentum-energy cutoff, which the free guide preserves. Then no accepted parent, daughter source, neutron output or nuclear loss is affected. This verifies the actual kinetic equations, including on the perturbed momentum support. Starting with a small compact electron perturbation inside its positive and spin-slack region preserves both inequalities by the unchanged thermal gains and scalar attenuation. For high-energy tritons the full distribution dominates its freely surviving initial thermal stock before the signed perturbation is added. In either case the unchanged radial distributions in the other species still solve their actual equations.

For \(m=2\), the transverse diagonal pressure difference and transverse shear may vary with \(Z,t\), but all components \(\delta\Pi_{iz}\) vanish by the same angular integrals. Hence the full change of pressure tensor has zero divergence. Scalar equilibrium on this straight guide holds throughout the actual gate. The perturbation works as well for a homogeneous radial N-435 or prepared branch with time-dependent rate and suitable positive stock on its chosen compact support. It changes the angular velocity distribution while preserving every local species density. [Full-gate homogeneous kinetic baseline](shaped-wall-hot-pressure-control.md)

## A terminal one-way triton signal

Take \(m=2,\ t_*=1.5\) s on the nominal burn and \(A=\tfrac12 n_0 M_{T,15}\psi\) with \(0\le\psi\le1\). Choose smooth support in \(210<K<250\) keV and \(|\lambda|<1/2\), equal to one for \(225\le K\le240\) keV and \(|\lambda|\le1/4\). The incident momentum energy is \(K+K^2/(2m_Tc^2)>200\) keV everywhere on this support. The actual thermal triton law there has a surviving freely transported fraction \(e^{-t}\), since nuclear losses vanish. The signed perturbation is at most half of that stock. It gives an explicitly positive solution.

At \(Z=0,t=t_*\), an interior test plane with normal \(e_x\) sees a one-way triton number-flux increment
\[
 \delta I_+=\frac{e^{-1.5}}{2}\frac{n_0}{3\pi}\mathbb E_{M_{T,15}}[\psi v_\perp].
\]
Indeed the normalized azimuthal integral is \((2\pi)^{-1}\int_{-\pi/2}^{\pi/2}\cos\varphi\cos(2\varphi)d\varphi=1/(3\pi)\). The thermal energy variable \(x=K/15\) has unnormalized density \(x^{1/2}e^{-x}(1+yx)\sqrt{1+yx/2}\), \(y=15/(m_Tc^2)<10^{-5}\). Its integral is less than one by the gamma-moment bound in N-434. The interval \(15\le x\le16\) has probability \(>\sqrt{15}e^{-16}>3.8\times10^{-7}\). The independent isotropic pitch interval has probability \(1/4\). With \(m_Tc^2<3.0\times10^6\) keV, \(v/c=\sqrt{1-(1+K/(m_Tc^2))^{-2}}\) and \(|\lambda|\le1/4\) give \(v_\perp>3.2\times10^6\) m/s there. Now \(e^{-1.5}>0.22\), \(1/(3\pi)>1/10\) and \(n_0=5\times10^{19}\ {\rm m^{-3}}\) give **\(\delta I_+>1.5\times10^{17}\ {\rm m^{-2}s^{-1}}\)**. At \(kZ=\pi\) its sign reverses. Continuity also gives a nonzero local spacetime neighborhood of the terminal reading. The signed net flux and the spatial average of this modulation over a period vanish. [Thermal moment bounds](shaped-wall-graded-current-response.md) · [Angular integral and flux certificate](../../PlasmaLean/Design/PreparedHotPulse.lean)

## A full-gate detector count and an unchanged stress tensor

A different choice of initial angular phase gives a cumulative local signal with the same compact packet. Measure time in seconds, take a uniform guide of at most 5.2 T and a nonzero spatial wavenumber with \(|k|c\le0.1\,{\rm s^{-1}}\). In the preceding construction start with spatial dependence \(\cos(kZ)\) and angular factor \(\operatorname{Re}(a e^{2i\varphi})\), where the unit complex \(a\) may depend smoothly on momentum magnitude and pitch. At the point \(Z=0\) on the detector with normal \(e_x\), the time-integrated angular factor multiplies
\[
 H=\int_0^T e^{-zt}\cos(bt)\,dt
 =\frac{z+e^{-zT}[b\sin(bT)-z\cos(bT)]}{z^2+b^2},
 \quad z=1+2i\Omega,\quad b=kv_z,\quad T=1.5 .
\]
For the stated masses and field \(|z|\le4.1\times10^8\,{\rm s^{-1}}\). In the stated numerical units \(|z|\ge1,\ |b|\le0.1,\ e^{-T}<1/4\). The numerator modulus is at least \(0.75|z|-0.025\ge0.725|z|\); the denominator is nonzero and has modulus at most \(1.01|z|^2\). Hence \(|H|>0.7/|z|\) everywhere on the entire packet. Choose \(a=\overline H/|H|\). Then the actual cumulative increment at this detector is \(\tfrac12 n_0(3\pi)^{-1}\mathbb E[\psi v_\perp|H|]\), which exceeds **\(1.2\times10^9\) tritons/m² over the full 1.5 s**. The phase is a smooth function wherever the packet is supported, introduces no new angular order, and leaves positivity and all kinetic and Maxwell identities intact. This example and the larger instantaneous bound use different physical initial phases. Both local signals change sign half a spatial period away.

Alternatively, take \(m=4\) in the terminal construction. Every velocity quadratic has angular order at most two, so now the **entire local stress tensor** remains the nominal isotropic tensor pointwise. The normalized angular factor in the one-way count is \(-1/(15\pi)\), from \(\cos\varphi\cos(4\varphi)=[\cos(3\varphi)+\cos(5\varphi)]/2\) on the incident half-circle. Reversing the perturbation sign gives a terminal increment above **\(3\times10^{16}\) tritons/m²/s** on the same packet. Higher moment transport is visible even with every component of the mechanical pressure tensor fixed. [Checked angular integrals and time-transfer estimate](../../PlasmaLean/Design/PreparedHotPulse.lean)


The angular constructions use an interior virtual detector with no scattering or removal. A reflecting wall normal to the detector would impose its own kinetic trace, and a shaped guide changes the orbit invariants and generally mixes gyrophase harmonics. The instantaneous and cumulative local counts use the straight periodic gas; evaluating heat or fuel transport at the shaped material requires its actual characteristics and boundary trace. The spatially graded density result and the self-consistent angular solution therefore leave a common shaped-wall operating trajectory open.
