# A pressure-matched material wall excludes the frozen harmonic operating point

| Field | Value |
|---|---|
| ID | N-292 |
| Kind | Joint equilibrium, kinetic wall and robust-design exclusion |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220 for the filled harmonic field, N-234 for direction-preserving changes, N-285 and N-288 for the operating contract and pressure floor, N-290 for the wall estimates |
| Dependency requirement | One connected static scalar-pressure equilibrium joins a sampled core point to the gas-side material pressure trace. The locally neutral D/T/e/fully stripped He wall population obeys semiclassical electron packing, kinetic stress compatibility and passive kinetic energy return. The monitor measures or bounds the corresponding gross incidence. |
| Produces | A lower bound exceeding 100.45 MW/m² at the 429 kPa floor and exceeding 104 MW/m² for a scalar stress tensor. This excludes the frozen harmonic field at the specified 1.5 s operating point, including its robust engineering contract when one admissible input enforces these laws. |
| Status | Lean proves attenuation of the wall moment bounds, the unrestricted-pressure estimate, the gas-side trace and aperture integral, and exclusions for the frozen, analytic-collar and direction-preserving fields. The physical measurement and semiclassical assumptions are explicit. |
| Last updated | 10 December 2026 |

**The N-220 frozen harmonic guide cannot realize the N-285 operating point with a static scalar-pressure equilibrium extending to this material-edge class.** The operating history requires at least 429 kPa at the core. Zero Ampère current makes that pressure constant up to the material. Phase-space packing then forces over **104 MW/m²** of one-way charged kinetic power where microscopic normal and scalar pressures agree. The operating specification allows **600 W/m²**. One simultaneous core and wall reading suffices. The conclusion holds for any fusion dynamics, internal pressure partition or reaction yield compatible with those measurements. [Operating profile and wall allowance](shaped-wall-protected-pulse-performance.md) · [Core pressure consequence](shaped-wall-burn-equilibrium-distance.md) · [Lean results](../../PlasmaLean/Design/HarmonicPulseWallExclusion.lean)

## Local wall law at arbitrary pressure

At a stationary material surface write \(P=\sum_s\int p_n v_n f_s\,d^3p\) for particle normal stress, \(S=\sum_s\int \boldsymbol p\cdot\boldsymbol v f_s\,d^3p/3\) for scalar kinetic stress and \(I\) for gross charged kinetic power per area incident from the plasma. All moments use the material rest frame. Let \(R\) denote kinetic power returned from the material to the plasma over the opposite hemisphere. With \(d\mu=\sum_s\gamma_s m_s f_s\,d^3p\) on the disjoint union of species momentum spaces, put \(M=\int d\mu\), \(w=|v_n|\) and \(k=K/(\gamma_s m_s)\). The relativistic mass shell gives \(w^2\le2k\), hence

\[
 \int w^2\,d\mu=P,\qquad \int w^3\,d\mu\le2\int kw\,d\mu=2(I+R).
\]

Integrating \((w-u)^2(2w+u)\ge0\) gives \(3uP-u^3M\le4(I+R)\) for every \(u\ge0\). Instantaneous passivity \(R\le I\) gives \(3uP-u^3M\le8I\). This permits absorption and diffuse re-emission consistent with the measured energy return. Specular reflection gives \(R=I\). A conductor can supply energy from stored heat or electrical work, so this passivity test is a separate physical assumption.

The semiclassical electron phase density satisfies \(0\le f_e\le2/h^3\) in position–kinetic-momentum phase space. The N-290 momentum-ball calculation yields \(n_e\le A S+D\) with \(A,D>0\); the trial momentum divided by electron mass is 165 km/s. Local charge neutrality gives \(M\le5.011\times10^{-27}n_e+3S/c^2\) in kg/m³ for the stated ion mass-to-charge ratios. Relativistic inertial mass includes kinetic energy. Packing bounds electron number even when ions carry nearly all the pressure. [Occupation inequality and relativistic moment proof](shaped-wall-fermion-wall-pressure.md) · [CODATA mass data](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

For **any** \(P\ge429000\) Pa set \(a=429000/P\). Replacing every phase density by \(a f_s\) scales \(S,P,I,R,n_e,M\) by \(a\). This preserves neutrality, passivity and the electron occupation ceiling since \(0<a\le1\). In particular \(a n_e\le A(aS)+D\). This comparison of moments requires no second plasma solution.

| Wall stress relation | Bounds for attenuated trace | Trial speed | Bound for the actual trace |
|---|---|---:|---|
| \(429S\le481P\) | \(aS\le481000\) Pa, \(an_e<9.75\times10^{25}\) m⁻³, \(aM<0.489\) kg/m³ | 940 m/s | \(I>100453053(P/429000)\) W/m² |
| \(S\le P\), including a scalar stress tensor | \(aS\le429000\) Pa, \(an_e<9.104\times10^{25}\) m⁻³, \(aM<0.45621\) kg/m³ | 970 m/s | \(I>104000000(P/429000)\) W/m² |

Both rows allow arbitrary angular dependence and separate species temperatures. The first follows by dividing \(3(940)(429000)-940^3(0.489)=803624424\) by eight. The second uses the same affine density estimate at the smaller normalized trace and the 970 m/s test. The unscaled pressure has no imposed ceiling.

## Tie the measurements to one equilibrium witness

The contract requires D and T densities of at least \(4.3\times10^{19}\) m⁻³ at pressure temperatures of at least 13.75 keV, and electron density of at least \(10^{20}\) m⁻³ at 15 keV, throughout its core readouts and times. These partial pressures total at least 429000 Pa. Identify one such readout with a core point \(x\) of the equilibrium, allowing additional nonnegative pressure, and use the same time for the wall measurement. The axis at launch is one possible choice. [Pressure floor theorem](../../PlasmaLean/Design/BurnEquilibriumDistance.lean)

For the actual vacuum guide \(H\), static scalar balance gives \(\nabla p=(\nabla\times H)\times H/\mu=0\). Connectedness yields \(p(z)=p(x)\) in the entire plasma. At every sampled surface point \(y\) require the gas-side limit \(p(z)\to P(y)\) as \(z\to y\) from this region. Uniqueness of the limit gives \(P(y)=p(x)\). A separately assigned wall pressure or field traction cannot supply this trace. [Static pressure on a vacuum field](../../PlasmaLean/Theory/Equilibrium/VacuumPressure.lean)

Take a probability measure on the actual measuring aperture. It may represent a single point, a calibrated local weighting or normalized whole-wall area. If the wall laws hold almost everywhere for that measure and the history bounds its mean gross incidence, integration gives at least 100453053 W/m², contradicting 600 W/m². For a whole-wall mean, if the laws hold only on an area fraction \(b\) and gross power is nonnegative elsewhere, the mean is at least \(100453053\,b\). Thus the permitted pressure-bearing fraction is at most \(600/100453053<6\times10^{-6}\). A peak monitor needs only one qualifying point.

The Lean theorem **no_frozen_robust_design** applies to the project's robust finite-pulse design predicate. At one admissible operating input, each original equilibrium witness must use this harmonic field and supply scalar force balance. Every physically realized history on that witness must supply the stated core and wall readouts. The robust predicate would produce a single witness satisfying both equilibrium and finite-pulse performance at that input, contradicting the instantaneous bound. The other operating inputs and the stability and component predicates are unrestricted. [Engineering contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

## Which changes evade this test

The same argument applies to a globally real-analytic field that is vacuum on an open patch intersecting the connected plasma. It also applies to a solenoidal \(C^2\) multiplication \(B=fH\) of the analytic N-220 guide. Along-field variation of \(|H|^2\), supplied by the nonzero Morse well, forces \(f\) and \(p\) constant in that case. Preserving just a magnetic boundary or its flux does not impose either continuation property. [N-234 direction-preserving rigidity](shaped-wall-magnetic-layer.md)

A current-carrying field that changes direction and supports a pressure drop, a plasma–vacuum interface separating the pressure from the material, or additional electric or anisotropic stresses require their own equilibrium and trace laws. A nonneutral sheath, a heavy weakly charged impurity, or a quantum surface-state model can change the wall inequalities. An active wall with \(R>I\) still obeys the two-sided power estimate but can supply part of the necessary kinetic power. Net deposited heat involves \(I-R\) and can vanish under perfect reflection. The exclusion concerns the specified **gross** wall readout. Continuum semiclassical electron occupation is an explicit model assumption; a finite-\(\hbar\) surface requires its own normal-flux model. [Semiclassical fermionic limit](https://arxiv.org/abs/1510.01124)
