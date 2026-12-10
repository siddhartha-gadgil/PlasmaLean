# All-energy thermal particle retention through 16 seconds in the fixed-guide pressure core

| Field | Value |
| --- | --- |
| ID | N-320 |
| Kind | Finite-time collisionless full-orbit estimates for three thermal species |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220, N-238, N-285, N-314, N-318 |
| Dependency requirement | The wider N-318 hot core, its 5 T guide normalization and 480652.9902 Pa equilibrium, its sufficiently weak nonzero shaping, zero electric field, and a uniform-in-volume, 15 keV rest-frame Maxwell–Jüttner launch |
| Produces | Separate number and initial-energy first-hit bounds for D, T and electrons on the entire initial hot core at all times through 16 s, including unbounded momentum tails |
| Status | Lean checks the aperture, gamma power integrals, thermal moment integrands, isotropic pitch average, full probability integration and SI bounds. The N-318 equilibrium and physical reductions below are manuscript results. |
| Last updated | 11 December 2026 |

On the same static 5 T equilibrium that carries the nominal **480652.9902 Pa** core pressure, more than **99.04% of initial tritons and 98.74% of their initial kinetic energy** stay inside the hot core for an entire 16 s experiment. The fractions below count a particle once, at its first contact with the core boundary, even if it subsequently returns. They apply to launches anywhere in the core, over every direction and momentum. Earlier 10 keV estimates restricted energy and position separately. Here the usable launch volume depends continuously on the actual orbit's excursion. [N-318 fixed-guide equilibrium](shaped-wall-fixed-guide-tilted-sheet.md) · [Full-orbit identities](../../PlasmaLean/Theory/Kinetic/FullOrbitPulse.lean)

| Species | Number experiencing a first hit | Initial kinetic energy carried by first-hitting particles |
| --- | ---: | ---: |
| Deuterons | <0.79% | <1.04% |
| Tritons | <0.96% | <1.26% |
| Electrons | <0.066% | <0.076% |

### The ensemble and comparison field

Select the wider N-318 equilibrium with sheet radius \(A\ell\), \(0.68<A<0.70\), and \(\ell=4\) m. Write \(a=A\ell\ge2.72\) m. Independently of the orbit outcomes choose shapes so small that the hot core contains the round tube of radius \(a_-=0.9999a\) and is contained in the concentric round tube of radius \(a_+=1.0001a\) at every toroidal angle. Require the major radius \(R_0\ge4\times10^9\) m, as is possible on the same sufficiently weak family. The guide for the estimate is \(B_g e_\phi=(5R_0/R)e_\phi\), with actual relative discrepancy bounded by \(\eta=10^{-13}\) on the closed \(a_-\) tube. There \(B_g\ge4.999\) T. The full-field perturbation tends to zero on this fixed minor-radius annulus and disk by the original interior estimate. No numerical shaping amplitude or conducting-liner clearance is asserted. [Guide estimates and same-field launches](../reasoning/2026-12-10-shaped-wall-equilibrium/full-orbit-pulse.md)

For each species choose uniform positions in the actual three-dimensional hot-core volume. Independently in its local orthonormal frame choose isotropic momenta with density proportional to \(\exp(-K/\Theta)\,d^3p\), \(\Theta=15\) keV, \(K=\sqrt{m^2c^4+c^2|p|^2}-mc^2\). Initially \(n_D=n_T=5\times10^{19}\,{\rm m^{-3}}\) and \(n_e=10^{20}\,{\rm m^{-3}}\). The kinetic pressure is exactly \(\sum_s n_s\Theta=480652.9902\) Pa. Indeed, integration by parts in each \(p_i\) gives \(\langle p_i\partial_{p_i}K\rangle=\Theta\), including the relativistic correction, and \(\partial_p K=v\). Thus the entire test population realizes the ideal core's nominal bulk pressure at launch. [Jüttner distribution and thermometry](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.99.170601) · [CODATA rest energies and SI conversions](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

### From a full Lorentz orbit to a first-hit volume

Use \(X=(R,Z)\) and \(G=(R-Rp_Z/(q5R_0), Z+Rp_R/(q5R_0))\) in physical SI units. For a charged relativistic orbit the exact cylindrical Lorentz equations cancel its large toroidal-guide Lorentz force in \(\dot G\). Up to first exit from the tested tube, \(|\dot G|\le |p||v|/(e5R_0)+|v|\eta\). Here \(|q|=e\), \(E=0\), \(K\) and \(|p|\) are constant, and \(|p||v|=K(K+2mc^2)/(K+mc^2)\le2K\). The endpoint displacement of \(X\) from \(G\) is bounded by the meridional momentum divided by \(e B_g\). At launch the ratio of meridional to total momentum is \(\sqrt{1-u^2}\), where \(u\) is the toroidal direction cosine. At the putative exit use the full momentum. Hence, for \(T=16\) s,

\[
 d(K,u)=\frac{|p|}{4.999 e}\big(1+\sqrt{1-u^2}\big)
       +T\left(\frac{2K}{5eR_0}+|v|\eta\right)
\]

bounds \(|X(t)-X(0)|\) until first contact. All radii obey \(R>0\) on the tested tube and the fixed finite energy gives continuation on every compact subset through the prescribed horizon. No gyrophase averaging along trajectories, guiding-centre approximation, or comparison between species' pitch evolutions is required. The initial factor is the only place isotropy improves the individual orbit estimate. [Full Lorentz cancellation and endpoint bounds](../reasoning/2026-12-10-shaped-wall-equilibrium/full-orbit-pulse.md)

At fixed \(K,u\), every launch position with minor radius strictly below \((a_--d)_+\) stays inside the comparison tube until \(T\). This event alone suffices for retention in the actual core. The toroidal volume element is \(R\,dR\,dZ\,d\phi\). In the integral over a centered disk, the term odd in \(R-R_0\) vanishes, so a circular tube's volume is exactly \(2\pi^2R_0 r^2\). Uniform volume sampling and the outer inclusion give the conditional first-hit bound

\[
 f_{\rm hit}(K,u)\le1-\left(\frac{(a_--d)_+}{a_+}\right)^2
                \le 0.0004 +\frac{2d}{a}.
\]

Equality at a single radial cutoff has zero position measure. The bound includes large \(d\), where the conservative affine upper estimate can exceed one. Isotropy gives a uniform \(u\in[-1,1]\), hence \(\langle\sqrt{1-u^2}\rangle=\pi/4\). Initial kinetic-energy weighting preserves its independence of \(K\). Integrating now gives both the particle-number fraction and the initial-energy fraction below without discarding any tail. Magnetic forces conserve each particle's kinetic energy before its first hit. This also bounds the cumulative energy taken out in a model that removes each particle on first hit. Repeated crossings or subsequent reflection would require a different flux calculation.

### Jüttner means without an energy cutoff

Use \(j=0\) for number weighting and \(j=1\) for weighting by initial kinetic energy. Put \(x=K/\Theta,\ M=mc^2\) in keV, \(\tau=\Theta/M,\ k=j+3/2,\ h=j+2\). The radial density in \(dx\), up to its normalizing constant, is

\[
 x^{k-1}e^{-x}(1+\tau x)\sqrt{1+\tau x/2}.
\]

This follows directly from \(p^2\,dp\) and the relativistic mass shell. The often-used gamma laws of shapes 3 and 4 bound increasing moments through the decreasing Jüttner-to-gamma likelihood ratio. Tighter constants follow by keeping the factors above. The normalization is at least \(\Gamma(k)(1+k\tau)\). Multiplying the density by \(pc=\sqrt{2M\Theta}\sqrt{x}\sqrt{1+\tau x/2}\) removes the second square root. Its numerator integrates **exactly** as a quadratic polynomial times \(x^{h-1}e^{-x}\). For the energy numerator use \(\sqrt{1+y}\le1+y/2\) for \(y\ge0\). Euler's gamma integral gives

\[
\begin{aligned}
 \langle pc\rangle_j &\le \sqrt{2M\Theta}\,
 \frac{\Gamma(h)}{\Gamma(k)}
 \frac{1+\tfrac32 h\tau+\tfrac12 h(h+1)\tau^2}{1+k\tau},\\
 \langle K\rangle_j &\le \Theta k
 \frac{1+\tfrac54(k+1)\tau+\tfrac14(k+1)(k+2)\tau^2}{1+k\tau}.
\end{aligned}
\]

The two gamma ratios are \(2/\sqrt{\pi}\) and \(8/(3\sqrt{\pi})\). In the force term use \(|v|=c(pc)/(M+K)\le c(pc)/M\). Take the following conservative rest-energy intervals in keV: D \([1875000,1877000]\), T \([2808000,2810000]\), e \([510,512]\). For \(L\le M\le U\), use \(15/L\) in the two polynomial numerators, \(15/U\) in each denominator and \(U\) in the momentum prefactor. This gives the species-dependent loss bounds in the opening table. Explicitly, with momentum and \(K\) both recorded in keV as above, the SI conversion yields

\[
 f_{{\rm hit},j}\le 0.0004+\frac{2}{2.72}
 \left[\frac{1000(1+\pi/4)\langle pc\rangle_j}{299792458\cdot 4.999}
 +16\left(\frac{2000\langle K\rangle_j}{5(4\times10^9)}
 +10^{-13}\,\frac{299792458\langle pc\rangle_j}{L}\right)\right].
\]

The factor \(1000\) converts keV per elementary charge to volts. Replacing \(\pi\) by 3.142 in the first term rounds upward. The six results use rational upper bounds \(7504,9182,124\) keV on \(\sqrt{30U}\), respectively. The estimates concern a whole *hot-core* population. A percentage of the entire vessel inventory requires its separate radial loading, and a percentage of time-integrated one-way heat flow would require counting repeat crossings. [Lean clearance integration, moment ingredients and numerical bounds](../../PlasmaLean/Design/HotCoreThermalRetention.lean)

The same equilibrium therefore supports its two marked transforms, ideal stability with a rigid liner, static pressure, and this finite-time thermal-orbit test. This is collisionless propagation in a prescribed equilibrium field. Absorption, a sheath, interspecies collisions, fusion depletion and alpha heating could change the actual momenta and fields. The result supplies an operational confinement estimate for each thermal species; it does not establish a self-consistent C1–C5 reacting history, a power-producing cycle or small gross incidence on a physical wall. [Static and kinetic common-witness limits](shaped-wall-marked-pressure-scaling.md)
