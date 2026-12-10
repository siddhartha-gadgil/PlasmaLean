# Finite-pulse hot-core losses with elastic pitch scattering at 15 keV

| Field | Value |
|---|---|
| ID | N-321 |
| Kind | Whole-population full-particle retention estimate in a prescribed nonaxisymmetric magnetic core |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 core geometry, N-238 finite-time kinetic barriers, N-318 fixed-guide equilibrium, N-320 whole-core Jüttner launch and moments |
| Status | Manuscript stochastic dynamics, stopping and averaging proof. Lean checks corrector cancellation, curvature and bracket estimates, stopped-event inequality, radial integral, mean chord, volume normalization and numerical thresholds. |
| Last updated | 11 December 2026 |

In the wider N-318 core, a 15 keV triton population loses **less than 1.97% by number and 2.61% by initial kinetic energy** through the true plasma interface by 1.5 seconds under rate-one isotropic direction resets. Continuous spherical pitch diffusion at the same first-angular-moment relaxation rate gives **2.72% and 3.61%**, respectively. Each statement covers uniform births throughout the actual core, the full relativistic momentum distribution and every prefix of the pulse. The event is first contact, so tangencies count. Both models prescribe the original plasma-side harmonic magnetic field and \(E=0\) until first contact. [N-318 geometry and ideal equilibrium](shaped-wall-fixed-guide-tilted-sheet.md) · [Lean estimates](../../PlasmaLean/Design/HotCoreScattering.lean)

## A stopped coordinate in a curved guide

It suffices to use field bounds on the **enclosed round comparison tube** of N-320. For births in that tube, stop at its first contact time \(\tau\). Every first hit of the actual plasma interface by such a particle has already reached the comparison boundary. All births outside the comparison tube are charged as potential losses. Thus the subscript \(\tau\) below always refers to the comparison tube, and the resulting loss bound covers the actual shaped interface. [N-320 geometry, moment integrals and physical normalization](shaped-wall-hot-core-thermal-retention.md)

In physical cylindrical coordinates let \(B=B_g e_\phi+b\), \(B_g=C/R>0\), \(|b|\le\eta B_g\) on the comparison tube. Fix kinetic energy \(K>0\), momentum magnitude \(p\), speed \(v=p/(\gamma m)\), and signed charge \(q\ne0\). Scattering preserves \(K\). In the jump model, at exponential waiting times of constant rate \(\nu=\nu(K)>0\) the new direction is independently uniform on the unit sphere; at zero rate there are no resets. In the diffusion model the angular generator at fixed \(K\) is \((\nu/2)\Delta_{S^2}\). Its drift on the momentum vector is \(-\nu\mathbf p\); in a Cartesian frame its noise is \(\sqrt{\nu}\,p(I-\hat p\hat p^\top)dW_3\). Both define paths up to \(\tau\) by interleaving smooth Lorentz motion with jumps, or solving the smooth sphere diffusion. The position stays continuous. At \(p=0\) the particle stays still. The models are classical random dynamics with relativistic kinematics. The prescribed frequency need not equal any particular multispecies collision rate. [Hillen and Othmer, velocity-jump equation](https://doi.org/10.1137/S0036139999358167) · [Fu, Zhang and Qin, Lorentz angular operator, Eq. 4](https://arxiv.org/pdf/2010.12920)

Set \(X=(R,Z)\), \(P=(p_R,p_Z)\), \(J(x,y)=(-y,x)\), \(\omega=qB_g/(\gamma m)\). The meridional momentum drift, including the compensator for jumps, is
\[
 (\omega J-\nu I)P +(p_\phi v_\phi/R,0)
                   +q\,\Pi(\mathbf v\times b).
\]
Here \(\Pi\) takes the two physical meridional components. In a moving cylindrical basis, the centrifugal term comes from differentiating \(e_R\); the basis has finite variation even in the diffusion model. Use
\[
 Y=X+D(R)P,\qquad
 D=(\nu I+\omega J)/[\gamma m(\nu^2+\omega^2)],\quad
 W=p/(|q|B_{g,\min}).
\]
Since \(J^2=-I\), \(D(\omega J-\nu I)=-I/(\gamma m)\), cancelling \(\dot X\). In the complex-plane identification \(D=1/[\gamma m(\nu-i\omega)]\). Using \(|\omega'|=|\omega|/R\) gives \(\|D\|\le1/(|q|B_g)\) and \(\|D'\|\le1/(|q|B_g R)\). There is no quadratic-variation term involving \(R\). The remaining finite-variation drift has norm at most
\[
 V_d=\frac{pv}{|q|C}+v\eta .
\]
Indeed the two geometric terms have combined size at most \((p_\phi^2+|p_R||P|)/(\gamma m |q|C)\le pv/(|q|C)\). The field-error term is bounded by \(v\eta\).

Conditional on starting energy, position and local direction, the stopped martingale \(M\) in \(Y\) has second moment at time \(T\) bounded by
\[
 \mathbb E |M_{T\wedge\tau}|^2\le A,\qquad
 A=\kappa\nu T W^2,\qquad
 \kappa_{\rm reset}=5/3,\quad\kappa_{\rm diffusion}=2 .
\]
For a reset, \(P'\) has mean zero and \(\mathbb E|P'|^2=2p^2/3\); hence \(\mathbb E|P'-P|^2\le5p^2/3\) at every incoming direction. Apply the compensated Poisson integral isometry to \(D(P'-P)\). For diffusion the projected two-coordinate noise has squared Hilbert–Schmidt norm at most \(2\nu p^2\) before multiplying by \(D\). The estimate uses a stopped predictable integrand. [Last and Penrose, square-integrable Poisson stochastic integrals, §3](https://arxiv.org/pdf/1001.3972)

## Condition on the launch point before averaging losses

The actual core lies between round toroidal tubes of radii \(a_-=(1-10^{-4})a\) and \(a_+=(1+10^{-4})a\), with common major radius \(R_0\). Such a choice is available for sufficiently weak shapes and their selected fixed limiting \(a\). Write \(r=|(R-R_0,Z)|\). A particle born at \(r<a_-\) has to displace \(X\) by at least \(g=a_--r\) before contact. Let \(u=|\Pi\hat p_0|\) and \(L=(1+u)W+TV_d\). The endpoint corrections have total norm at most \((1+u)W\). On a hit by \(T\) with \(g>L\), the *stopped endpoint* satisfies \(|M_{T\wedge\tau}|\ge g-L\). Markov's inequality gives conditional hit probability at most \(\min(1,A/(g-L)^2)\). For \(g\le L\) use one. This argument needs neither a maximal-inequality constant nor independence between the displacement and the birth radius.

Average first over birth points holding \(K\) and the local direction fixed. A radial shell of a round torus has volume \(4\pi^2R_0r\,dr\), since the angular cosine in its Jacobian integrates out. If the actual volume is \(V\) and the inner round tube retains expected volume \(S\ge0\), its survival fraction is at least \(S/V_+\), where \(V_+=2\pi^2R_0a_+^2\ge V\). The shape allowance is \(1-a_-^2/a_+^2<0.0004\); the coefficient on an unsafe radial thickness is bounded by \(2a_-/a_+^2\le2/a\). Thus conditional loss is at most \(0.0004+(2/a)(L+2\sqrt A)\): the tail integrated over positive clearance costs \(\int_0^\infty\min(1,A/s^2)\,ds=2\sqrt A\), also valid with zero cost for \(A=0\). Isotropic birth direction in the local cylindrical frame is independent of position and satisfies \(\mathbb E u=\pi/4\).

For **Poisson resets** there is a sharper short-pulse estimate. Use the same corrector with \(\nu=0\) on each uninterrupted flight and charge the uncompensated jumps by total variation. At each reset the jump norm is at most \(W l\), where \(l=|\hat p'-\hat p^-|\) is the full three-dimensional chord. Conditional on any pre-direction the projected cosine \(\hat p'\cdot\hat p^-\) is uniform on \([-1,1]\), so \(l\) has density \(l/2\) on \([0,2]\), with mean \(4/3\). Conditional on all arrival times, each chord has this same law given the preceding directions, the original local direction and the birth position. Their joint law is therefore independent of the starting position. After killing, arbitrary predictable dummy pre-directions extend the list through \(T\) so the Poisson count remains exogenous. For each realized list a hit requires \(g\le L+W\sum l_i\). The independence just proved permits averaging the geometric thickness using \(\mathbb E\sum l_i=4\nu T/3\). The actual stopped martingale has no analogous independence. This pathwise argument recovers the collisionless endpoint estimate as \(\nu\to0\).

Combining the alternatives at fixed \(K\), for either number weighting or initial kinetic-energy weighting,
\[
 {\cal L}\le 0.0004+\frac2a\,\mathbb E\!\left[
 \Big(1+\frac{\pi}{4}+F(\nu(K)T)\Big)W+TV_d\right],
\qquad
 F_{\rm reset}(z)=\min\{4z/3,\,2\sqrt{5z/3}\},\quad
 F_{\rm diffusion}(z)=2\sqrt{2z}.
\]
Take the expectation under the Jüttner law, or under the same law reweighted by \(K/\mathbb E K\). Energy is conserved up to a hit under both collision rules. The short-count estimate is strongest for \(z\le15/4\). The square-root forms handle speed-dependent rates whenever the ordinary thermal moments and \(\mathbb E[p\sqrt{\nu(K)}]\) are finite. This includes a \(v^{-3}\) singularity near zero with regular thermal measure \(O(p^2\,dp)\), provided the high-energy tail is also integrable. This observation gives no numerical bound for a collision frequency lacking a specified amplitude.

## A common 1.5-second benchmark

Use the wider N-318 core at \(\ell=4\) m, \(a\ge2.72\) m, \(R_0\ge4\times10^9\) m, \(C=5R_0\ {\rm T\,m}\) with \(R_0\) in metres, \(B_{g,\min}\ge4.999\) T and \(\eta\le10^{-13}\). Select sufficiently weak shaping to meet the defect and graph envelopes; there is no certified finite threshold on its amplitude. Uniform isotropic, untruncated 15 keV D/T/e Jüttner launches have number densities \(5\times10^{19},5\times10^{19},10^{20}\ {\rm m}^{-3}\). The N-320 moment upper bounds for number/energy weighting are \( \mathbb E[pc]\) in keV of \(8473/11294,\ 10367/13820,\ 146.29/197.81\) and \(\mathbb E K\) in keV of \(22.51/37.51,\ 22.51/37.51,\ 23.6/39.6\), respectively. In converting to SI, \(|q|=e\), \(pv\le 2K\), \(v/c\le pc/(mc^2)\), and conservative lower rest energies are \(1875000,2808000,510\) keV. At \(\nu=1\ {\rm s}^{-1}\) for each species and \(T=1.5\ {\rm s}\) these give the following strict upper bounds on lost fractions.

| Species | Reset, number | Reset, energy | Angular diffusion, number | Angular diffusion, energy |
|---|---:|---:|---:|---:|
| Deuterons | 1.62% | 2.14% | 2.23% | 2.96% |
| Tritons | 1.97% | 2.61% | 2.72% | 3.61% |
| Electrons | 0.069% | 0.079% | 0.079% | 0.093% |

The same field and pulse tolerate higher imposed rates if the target is 90% retention. With \(\nu_D,\nu_T\le12\ {\rm s}^{-1}\) and \(\nu_e\le10^4\ {\rm s}^{-1}\) at every energy, either model gives number/energy losses below **5.8%/7.7%** for D, **7.1%/9.4%** for T, and **2.6%/3.5%** for electrons. This uses the larger diffusion factor \(2\sqrt{2\nu T}\) for both laws. These are sufficient rate ceilings for these models. A singular Coulomb rate instead requires the energy-weighted evaluation above.

The earlier N-238 analysis used a scalar normal coordinate with geometry-dependent derivatives and a collar discard or final-excursion bound. Here the two physical meridional coordinates control first contacts directly at the original N-318 guide strength and stated SI duration. The shaped true-volume comparison integrates all birth radii. The table bounds cumulative test-particle losses, without assuming reflection or extrapolating past the interface. It gives expected fractions under an imposed elastic model. A self-consistent electric field from differential species losses, a rate derived from the dense multispecies bath, maintained pressure and fusion sources, time-resolved material power density and the kinetic carrier of the ideal sheet require separate checks. [Earlier collisional barriers](../reasoning/2026-12-10-shaped-wall-equilibrium/collisional-barriers.md) · [N-318 interface assumptions](shaped-wall-fixed-guide-tilted-sheet.md)
