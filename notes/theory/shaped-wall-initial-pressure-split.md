# The core and repaired collar have incompatible initial pressure rates

| Field | Value |
|---|---|
| ID | N-381 |
| Kind | Interior obstruction to maintained scalar MHD force balance under Maxwell evolution |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-256 microscopic thermal-rate certificate, N-258 daughter energy and Jüttner defect, N-275 kinetic sources, N-280 ignition force, N-350 cold ball, N-369 angular repair, N-379 full-vessel launch, N-380 fast-shell energy fraction |
| Requires | The two original interior plateaus, the nominal unit BGK rate, retained charged products, the selected D–T reaction, \(E(0)=0,\ B(0)=H\), Maxwell evolution and the local initial traces stated below |
| Produces | An interior, normalized weak static-force test exceeds \(163900\,t\) Pa at all sufficiently early positive times. A necessary relaxation rate for exactly matching the two initial pressure slopes is below \(0.658\ {\rm s}^{-1}\) in the exterior. |
| Status | Manuscript kinetic and Maxwell moment argument. Lean certifies the numerical bounds, the weak magnetic stress limit and the two-region force test. |
| Last updated | 11 December 2026 |

Starting from the N-379 full-vessel loading, thermal relaxation raises the scalar pressure of the cold, anisotropic exterior faster than reacting matter raises it in the 15 keV core. Initially both read \(p_*=480652.9902\) Pa. The exterior initial slope exceeds **479050 Pa/s**, whereas the core slope is below **315102 Pa/s**. A Maxwell field starting at the harmonic guide with zero electric field cannot supply the resulting first-order static force. The obstruction uses tests supported strictly inside the gas. It holds for every angular degree of the repaired family whenever the original plateau preparation and the stated fast momentum lower bound hold, including the linked large-parameter sequence. [Full launch](shaped-wall-weak-angular-pulse.md) · [Static force with the Ampère current](../../PlasmaLean/Theory/Equilibrium/VacuumPressure.lean)

## The pressure rates on two open sets

Use actual raw scalar pressure \(p=\sum_s\int w_s f_s\,d^3p\) with \(w_s=\boldsymbol p\cdot\boldsymbol v_s/3\). All launch distributions are even in momentum, also in the two-lobe collar with axes depending on position. The initial scalar streaming flux \(\sum_s\int w_s\boldsymbol v_s f_s\,d^3p\) vanishes identically. The Lorentz rotation contributes zero to this scalar moment at every time: \(\nabla_p w_s\) is radial and \(\boldsymbol v_s\times B\) is perpendicular to \(\boldsymbol p\). The electric moment is zero initially since \(E_0=0\). The initial pressure derivatives therefore come from the prescribed local BGK and D–T sources. We need their values only on the two pure plateaus. At reversal-even states, centering the pressure tensor in the local rest frame of the total gas gives the same first derivative for differentiable moments, since the initial energy-momentum flux is zero. In the core the initially absent ash has an isotropic first-order birth distribution. The following numerical comparison counts all retained alphas. [Initial moment identity](shaped-wall-ignition-force-balance.md)

**Exterior.** Set \(n_*=1.505\,10^{22}\ {\rm m^{-3}}\). The number of charged particles per cubic metre is \(N=2n_*\), of which half are electrons. The cold balls cost less than \(0.46\) Pa in total. The retuned fast part thus carries \(p_{\rm f}>480652\) Pa. Fix \(M\ge1000m_Tc\). On each fast species, \(K/(rV)=\mathcal E/(\mathcal E+m_sc^2)\ge1000/1001\), where \(\mathcal E\) is total particle energy. With \(U\) the total kinetic energy density,
\[
 3(1000/1001)\,480652\le U\le 3p_* .
\]
The upper bound uses \(K\le rV\). Every pair with a fast parent is outside the 200 keV incident cutoff. The two cold balls have total incident kinetic energy below 8 keV, so their CM energy is below the selected range. The reaction source at the exterior is exactly zero. These facts depend on the radial supports alone. [Prepared spectra and their reaction cutoffs](shaped-wall-gyrotropic-isobaric-slab.md) · [Fast-shell energy ratio](shaped-wall-reacting-weak-wall-refill.md)

The N-275 gain has common temperature \(\theta\) and zero tilt because the launch has zero momentum. In common energy units the species means \(u_s\) obey
\[
 \tfrac32\theta\le u_s(\theta)
 \le \tfrac32\theta+\frac{15\theta^2}{8m_sc^2-6\theta}.
\]
The first bound and \(U\le3p_*\) give \(\theta<200\) eV on converting \(N\theta\) to Pa. At this single initial temperature all species have \(m_sc^2>510000\) eV, hence \(u_s(\theta)\le1.501\theta\). The gain has scalar pressure \(p_{\rm gain}=N\theta\) in SI and matches \(U\), giving \(U\le1.501p_{\rm gain}\). For the prescribed one-per-second rate this proves
\[
 S_{\rm out}=\dot p(0)=p_{\rm gain}-p_*
 \ \ge\frac{3(1000/1001)\,480652}{1.501}-480652.9902
 >479050\ {\rm Pa/s}.
\]
These bounds permit arbitrary rearrangements of the exterior shell angles that preserve its count, energy, zero total momentum and vanishing pressure streaming flux on the plateau. [Jüttner mean-energy bound](shaped-wall-coupled-collisional-burn.md)

**Core.** Here \(n_D=n_T=n_0=5\,10^{19}\ {\rm m^{-3}}\), \(n_e=2n_0\), and the centered Jüttner laws all have temperature 15 keV. BGK contributes zero. The positive microscopic D–T pair measure has total mass per initial pair per second bounded by \(b'_0\le0.005(2.871108)\). This uses the upper rational value \(717777/250000\) for the thermal mean of the full accepted microscopic response in \(10^{-22}\ {\rm m^3/s}\). The core angular average of the independent thermal parents is already included in this value. [Reproducible rational calculation](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/collisional_thermal_burn.py) · [Bosch and Hale, microscopic cross section](https://doi.org/10.1088/0029-5515/32/4/I07)

For each accepted parent pair the CM direction law is isotropic. Its conditional mean **lab alpha kinetic energy** is \(K_\alpha^*+(\gamma_{\rm CM}-1)\mathcal E_\alpha^*\). N-258 bounds the first term by \(165^2/7454\) MeV and the second by \(0.45\) MeV. The sum is below \(4.11\) MeV. Write \(q_s=\boldsymbol p\cdot\boldsymbol v_s/2\). Since \(q_\alpha\le K_\alpha\) and the two removed parents have \(q_D,q_T\ge0\), the conditional mean of \(q_\alpha-q_D-q_T\) is below \(4110\) keV. Multiplication by the positive reaction measure preserves that bound. Thus
\[
 S_{\rm hot}\le \tfrac23 n_0(1.602176634\,10^{-16})\,
              [0.005(2.871108)]\,4110
 <315102\ {\rm Pa/s}.
\]
Keeping all charged products gives the stated cap. If an explicitly different thermometer omits ash, its core reaction contribution at ignition is nonpositive. [Conditional daughter energy and boost](shaped-wall-coupled-collisional-burn.md)

The core BGK contribution remains zero at any local scalar frequency. If a nonnegative smooth \(\nu(0,x)\) replaces the nominal frequency, pointwise matching of the two initial slopes requires \(\nu(0,x)<0.658\ {\rm s^{-1}}\) throughout the exterior plateau. Indeed the exterior slope is \(\nu(0,x)(p_{\rm gain}-p_*)\) while the hot slope remains below 315102 Pa/s. A single exterior averaging bump gives the same necessary bound on its weighted mean frequency. This is a necessary condition from the two plateau measurements.

## An interior test for Maxwell evolution

In the connected gas interior choose a smooth path \(\gamma\) from a core point to an exterior plateau point. Choose a nonnegative smooth bump \(\phi\) of integral one, with radius small enough that translates at the two ends lie in their respective open plateaus and the swept tube is compactly contained in the gas. Let \(\phi_h,\phi_o\) be the endpoint translates and put
\[
 \xi(x)=-\int_0^1\gamma'(s)\phi(x-\gamma(s))\,ds,
 \qquad \operatorname{div}\xi=\phi_o-\phi_h .
\]
The formula follows by differentiating \(\phi(x-\gamma(s))\) in \(s\). Write \(T(B)=\mu_0^{-1}(|B|^2I/2-B\otimes B)\). The static C4 law \(\nabla p=(\operatorname{curl}B)\times B/\mu_0\) implies \(\operatorname{div}(pI+T(B))=0\) for a solenoidal \(B\), with the same weak statement for locally square-integrable fields. Since \(H\) is harmonic and \(p_*\) is constant, the initial tensor has zero divergence. At any balanced time its difference with the initial tensor must therefore give zero on the test
\[
 \mathcal R(t)=\int (p(t)-p_*)(\phi_o-\phi_h)\,dx+
                  \int[T(B(t))-T(H)]:\nabla\xi\,dx .
\]
This is the static magnetic stress computed from the actual evolving field. Full Maxwell evolution allows a displacement current, and no identification of kinetic current with \(\operatorname{curl}B/\mu_0\) has been used.

For a classical evolution Faraday's law gives \(\partial_tB|_0=-\operatorname{curl}E_0=0\). Thus the magnetic test has zero derivative. The same follows under the following weaker local hypotheses. In a slightly larger interior tube \(K'\) assume a finite-energy Maxwell evolution with the given initial data and \(j_{\rm kin}\in L^2((0,t_1);L^2(K'))\). Put \(b=B-H\). Since \(H\) is a static vacuum field, the perturbation \((E,b)\) has zero initial data and source \(j_{\rm kin}\). On the compact test support \(K\), for sufficiently small time the vacuum Maxwell energy estimate and finite propagation give
\[
 \|(E,b)(t)\|_{L^2(K)}\le C\int_0^t\|j_{\rm kin}(s)\|_{L^2(K')}\,ds
 \le C\sqrt t\left(\int_0^t\|j_{\rm kin}(s)\|_{L^2(K')}^2ds\right)^{1/2}=o(\sqrt t).
\]
For example, cut the current off to \(K'\), solving the zero-data whole-space linear Maxwell equation for that prescribed current. The Maxwell energy norm is equivalent to the displayed \(L^2\) norm and the homogeneous propagator conserves it. Agreement in the causal tube follows from the finite-speed homogeneous difference equation. Equivalently, integrate Poynting's identity on backward cones, whose lateral outward energy flux is nonnegative. The argument only uses the actual local source, including its dependence on the plasma. [Schnaubelt, *Nonlinear Maxwell Equations*, linear energy estimate and finite propagation](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/nmaxw-skript.pdf)

The quadratic magnetic stress paired against \(\nabla\xi\) is \(O(\|b(t)\|_2^2)=o(t)\). The linear part is \(\langle b(t),G_\xi\rangle\), where \(G_\xi\) is a fixed smooth compactly supported vector field made from \(H\) and \(\nabla\xi\). Testing Faraday gives \(\langle b(t),G_\xi\rangle=-\int_0^t\langle E(s),\operatorname{curl}G_\xi\rangle ds=o(t)\). The support of \(\operatorname{curl}G_\xi\) lies in the same compact tube. The kinetic source therefore forces a pressure split at an order where the *weak nonlinear* magnetic stress cannot contribute.

For specificity, the scalar kinetic moment has the required right derivative whenever its weak local balance has the following initial Cesàro traces on the two endpoint boxes: the pressure streaming flux tends to its initially zero value against \(\nabla\phi\), the electric-force moment tends to zero against \(\phi\), and the BGK and reaction pressure moments tend to their evaluated initial values against \(\phi\). Their time-integrated balance gives \(\int(p(t)-p_*)\phi\,dx=tS+o(t)\) with the appropriate \(S\). One sufficient class is strong initial convergence in local \(L^1(dx\,d^3p)\) weighted by \(1+K\), locally uniformly bounded particle and energy densities, and matched BGK parameters in a compact positive-temperature, subluminal-tilt neighborhood with the electron density bounded away from zero on each probe box. The compact reaction and bounded pair rate make its source locally Lipschitz after integrating momentum differences against bounded local densities. The BGK covariance inverse gives the same continuity for the target moments. The streaming flux is bounded by \(c\sum\int w_s f_s\) and passes to its limit in the weighted norm. The electric moment is bounded using \(|\nabla_p w_s|\le 2c/3\), the local density bound and \(E(t)\to0\) in local \(L^2\). These conditions can also be imposed in time-average form when the corresponding products converge in time average. They suffice for the absolutely continuous representatives of the two tested moments. Classical interior solutions meet them locally. A bare finite-energy weak kinetic solution with uncontrolled nonlinear initial traces requires a separate trace theorem.

It follows that \(\mathcal R(t)/t\to S_{\rm out}-S_{\rm hot}>163948\ {\rm Pa/s}\). In particular, \(\mathcal R(t)>163900\,t\) Pa for every sufficiently small positive time of the canonical moment representatives, or on all such regular time slices for an almost-everywhere history. Equilibrium on almost every time of any positive operating interval beginning at launch is therefore impossible. The argument also excludes a sequence of balanced regular snapshots accumulating at launch. For spatially smooth measurements the same test has \(\|\xi\|_{L^1}\le\operatorname{length}(\gamma)\) by the bump normalization. Some point in the tube then has force-density discrepancy above \(163900\,t/\operatorname{length}(\gamma)\) Pa/m when length is in metres. The compact test and finite propagation confine the proof to the interior, independently of material reflection, the diameter of the vessel, or any derivative of the wall trace. The threshold for “sufficiently small” can depend on the particular continuation; a later isolated snapshot or a selected numerical tolerance would require separate information.

## Verification

The module checks the matched temperature ceiling, the thermal energy correction, the exterior source, integration of the conditional daughter bound, the core source, the necessary exterior collision frequency, the weak magnetic limit and the normalized initial force gap. The warning-free build and the eight individual axiom audits used only the standard Lean and Mathlib axioms. The Maxwell local-energy estimate, the weak kinetic moment calculation and the construction of the translated test are supplied above. [Lean certificate](../../PlasmaLean/Design/InitialPressureSplit.lean)
