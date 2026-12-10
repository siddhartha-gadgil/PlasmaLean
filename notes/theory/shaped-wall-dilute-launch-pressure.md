# The original dilute kinetic launch fails static force balance at every scale

| Field | Value |
|---|---|
| ID | N-299 |
| Kind | Exact fixed-launch exclusion and whole-vessel pressure error |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 for the connected harmonic guide, N-265 for the radial enclosure, N-275 and N-285 for the actual kinetic preparation, N-221 for the common-witness finite-pulse interface |
| Status | Lean verifies the nominal pressures, sharp uniform approximation bound, positive-measure least-squares bound, fixed-field force-balance exclusion and robust finite-pulse implication. The physical pressure-moment, volume and weak-stress identifications are derived below. |
| Last updated | 11 December 2026 |

At ignition the N-275/N-285 plasma has **480,652.9902 Pa** of thermal pressure in its core and **0.0003204353268 Pa** in its dilute outer gas. The exact launch field is the harmonic N-220 guide. Every scalar pressure balancing this field on the connected vessel is constant, so even the best constant misses the actual pressure somewhere by **240,326.4949397823366 Pa**. The true whole-vessel RMS error exceeds **211,731 Pa** on the conservative comparison regions and **230,906 Pa** using the full initial plateaus. These bounds apply at every positive physical dilation of the specified admissible shape. The time-dependent kinetic construction at larger scales remains a separate result. [Original preparation](shaped-wall-causal-burn.md) · [1.5-second operating point](shaped-wall-protected-pulse-performance.md) · [Checked theorems](../../PlasmaLean/Design/DiluteLaunchPressure.lean)

## The actual initial moments

The launch uses \(E(0)=0,\ B(0)=H_\ell\) and a convex interpolation \(wF^h+(1-w)F^c\), where \(r=d(x,\text{central circle})/\ell\). The smooth cutoff \(0\le w\le1\) equals one for \(r\le0.70\) and zero for \(r\ge0.75\). A resting Maxwell–Jüttner gas with number density \(n\) and temperature in energy units \(\Theta\) has isotropic pressure \(n\Theta\). Indeed \(\partial_{p_i}f=-v_i f/\Theta\) and integration by parts gives \(\int p_j v_i f\,d^3p=n\Theta\delta_{ij}\); exponential decay eliminates the boundary term. All species have zero mean momentum in the same laboratory frame, including in the convex mixture. Consequently their scalar pressures add and interpolate exactly.

| Species | Hot density, m⁻³ | Hot temperature, keV | Cold density, m⁻³ | Cold temperature, keV |
|---|---:|---:|---:|---:|
| D | \(5\,10^{19}\) | 15 | \(10^{13}\) | 0.1 |
| T | \(5\,10^{19}\) | 15 | 0 | 0, the empty-species reporting convention |
| Electrons | \(10^{20}\) | 15 | \(10^{13}\) | 0.1 |

With initially absent alphas and \(1\,\mathrm{keV}=1.602176634\,10^{-16}\) J these measurements give \(P_h=480652.9902\) Pa, \(P_c=0.0003204353268\) Pa and
\[
 p_0(x)=P_c+(P_h-P_c)w(r),\qquad \Delta=P_h-P_c=480652.9898795646732\ \mathrm{Pa}.
\]
These are the prescribed measurements of this particular launch. A hot core and a cold edge in a generic C5 contract need not give different pressures: for example, changing the edge density gives the separate pressure-matched N-279 preparation. [Source table and cutoffs](shaped-wall-causal-burn.md) · [N-279 alternative preparation](shaped-wall-isobaric-causal-burn.md)

## Uniform and volume errors

The N-220 field satisfies \(\nabla\times H_\ell=0\), so Ampère's law and static force balance give \(\nabla q=0\) for any balancing scalar pressure \(q\). This holds pointwise in the connected interior. For any resulting constant \(z\), the triangle inequality gives \(\max(|z-P_h|,|z-P_c|)\ge\Delta/2\). The midpoint attains equality on the two plateaus and stays within that distance on the entire transition. More generally, fitting the two interior readouts with separate errors \(\delta_h,\delta_c\) requires \(\delta_h+\delta_c\ge\Delta\). No information about the material or pressure at the boundary enters. [Vacuum-pressure constancy](../../PlasmaLean/Theory/Equilibrium/VacuumPressure.lean)

For the true physical volume probability measure \(\nu=dV/|\Omega|\), suppose two disjoint interior plateau subsets have \(\nu\)-fractions at least \(a,b>0\). Discarding the nonnegative transition contribution and completing a square gives
\[
 \int_\Omega(p_0-z)^2\,d\nu
 \ \ge\ a(P_h-z)^2+b(P_c-z)^2
 \ \ge\ \frac{ab}{a+b}\Delta^2 .
\]
The last square has minimizer \(z=(aP_h+bP_c)/(a+b)\). This optimizes the bound using just the listed masses; a measured transition could raise the actual minimum.

Write \(V_1=2\pi^2R\ell^2\) at major radius \(R=N\ell\). A full round tube of dimensionless minor radius \(u\) has exact Euclidean volume \(u^2V_1\). Integration over the poloidal angle cancels the linear term of the toroidal Jacobian. The actual wall lies between the round radii \(0.99966\ell\) and \(1.00034\ell\), so its volume is at most \(1.00034^2 V_1\). The entire hot tube \(r\le r_h\) and cold shell \(r_c\le r<0.99966\) give
\[
 a=\frac{r_h^2}{1.00034^2},\qquad
 b=\frac{0.99966^2-r_c^2}{1.00034^2}.
\]
Thus the fractions and pressure errors are unchanged under dilation. The radius \(0.99966\) itself has zero volume. [Certified shaped-wall enclosure](shaped-wall-electrostatic-sheath.md)

| Initial regions used | \(r_h\) | \(r_c\) | Certified lower bound on whole-vessel RMS pressure error |
|---|---:|---:|---:|
| Regions used for subsequent causal comparisons | 0.65 | 0.80 | \(>211731\) Pa |
| Full initial plateaus | 0.70 | 0.75 | \(>230906\) Pa |

The first computation does not require that causal comparison to have started or a kinetic solution to exist. Both rows evaluate fixed positive-radius volumes in the original initial data.

## Consequence for a finite pulse

For any \(T>0\), a static MHD equilibrium coupled to this very launch over \([0,T]\) must balance the actual field at zero and match its pressure readouts there. These requirements are incompatible, even with the separate tolerances above. The theorem \(\texttt{no_fixed_launch_robust}\) uses the project's finite-pulse realization bridge: one admissible operating input suffices, its equilibrium decoder uses \(H_\ell\), and its realized history returns the table's individual species densities and temperatures at ignition. The same witness must match them. Neither positive kinetic burn yield nor an alternative equilibrium with different fields or preparation fulfills those two conditions on this fixed witness. This excludes the full same-state design for the named dilute launch at every dilation; it does not exclude the successful **operational C2/C5** calculation or other plasma preparations on the N-220 wall. [Robust finite-pulse interface](../../PlasmaLean/Theory/Contract/FinitePulse.lean) · [Original kinetic operating claim](shaped-wall-protected-pulse-performance.md)

If balance is requested only at strictly positive times, there is a related weak test under continuity of the initial data. Let \(S(p,B)=(p+|B|^2/(2\mu_0))I-B\otimes B/\mu_0\). The vector test \(X=\nabla w\) has compact support in the interior transition. At launch the vacuum Maxwell stress has zero divergence and an integration by parts gives
\[
 \int_\Omega S(p_0,H_\ell):\nabla X\,dV
      =-\Delta\int_\Omega|\nabla w|^2\,dV<0 .
\]
The right side is strict since both plateau values are present. If \(p(t)\to p_0\) in local \(L^1\) and \(B(t)\to H_\ell\) in local \(L^2\) as \(t\downarrow0\), the measured stress test is continuous at zero: products of magnetic components converge in local \(L^1\) by Cauchy–Schwarz. It remains nonzero for a positive initial interval, allowing the magnetic field to evolve and requiring no time derivative. The length of this interval depends on the particular evolution. A dynamical momentum or external body-force balance is a different equation from the static scalar one tested here.
