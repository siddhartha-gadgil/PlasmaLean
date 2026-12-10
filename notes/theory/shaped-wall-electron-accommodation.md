# How much electron kinetic energy can the material remove through the burn gate?

| Field | Value |
| --- | --- |
| ID | N-270 |
| Kind | Finite-pulse boundary energy test |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-229, N-258, N-261, N-262, N-264, N-267 |
| Produces | Sharp isotropic relativistic incidence bound, scale-dependent material accommodation allowance, and a finite energy–angle test |
| Status | Lean proves the mass-shell and integrated inequalities, the gate clock and numerical reductions. The kinetic refresh argument and material interpretation are in the manuscript. |
| Last updated | 10 December 2026 |

A four-percent D–T pulse with the full N-261 hot electron trace supplies **more than 5.62 TW/m² in one-way incident electron kinetic power** throughout the gate. At major radius 10 m, the fraction of that incident energy irreversibly removed from the plasma energy account through the wall must be **below \(2.86\times10^{-14}\)**, even granting recovery of all available nuclear energy. The same bound applies to the product of an actual trace participation fraction and an actual net energy removal fraction. No mass albedo, magnetic stress, Hodge flux or pointwise electric-field measurement enters. A sheath or a cold edge can reduce participation. The exact elastic boundary of N-267 has zero accommodation. [N-261 kinetic comparison](shaped-wall-radiative-pulse.md) · [N-267 specular realization](shaped-wall-compact-fuel-gain.md)

## A sharp pressure-to-incidence inequality

Use kinetic energies in keV, \(j=1.602176634\times10^{-16}\) J/keV, and \(M=m_ec^2\) in keV. For an isotropic distribution of density \(n_e\) in the material rest frame, let expectation be with respect to its radial number probability. The integral of the incident normal cosine over solid angle, divided by \(4\pi\), is \(1/4\). The one-way power is therefore \(Q=n_e j\langle K|v|\rangle/4\), even for nonthermal spectra. Write \(s=p\cdot v\) in keV, so \(\langle s\rangle=3T_e\) for the pressure temperature. A short first bound uses \(2K\ge s\) and monotonicity of speed with energy. The electrons with \(K\ge5\) keV contribute at least \(|v(5)|(\langle K\rangle-5)\) to the radial moment. At \(M\le512\) keV, \(|v(5)|>4.15\times10^7\) m/s and \(n_e=10^{20}\) m⁻³, \(T_e\ge11.86\) keV gives \(Q>2.1\) TW/m².

A sharp moment inequality improves this threshold. Put \(y=K/(c|p|)\) in consistent units and set \(y=0\) at rest. Then \(0\le y<1\), \(K|v|=csy\), and \(s(1-y^4)=4My^2\). For every \(0\le z<1\),

\[
 2(1+z^4)sy\ \ge\ z(3+z^4)s-4Mz^3 .
\]

The difference multiplied by \(1-y^4\) equals \(4M(y-z)^2(2y+z-y^2z^3)\ge0\). After integration choose the unique \(z\) with \(4Mz^2/(1-z^4)=\langle s\rangle\). This proves \(\langle K|v|\rangle\ge c z\langle s\rangle\), with equality for an isotropic monoenergetic shell. A fixed rational \(z=0.13\) already gives \(\langle sy\rangle>4.687\) keV under the nominal pressure and mass bounds. This yields **\(Q>5.62\times10^{12}\) W/m²**. N-261 supplies the pressure at all times through its gate for a common collision frequency at least 1/s and radiative multiplier at most two. A material pulse with a different kinetic evolution needs a trace comparison on that same interval. [Angular integral](../../PlasmaLean/Theory/Kinetic/IsotropicWall.lean) · [Relativistic support and moment proof](../../PlasmaLean/Design/HotElectronAccommodation.lean)

## Apply the finite energy account once

Let \(A,V,T\) be physical wall area, vessel volume and duration through the first global four-percent gate. Let \(Q_*\) be the strict reference incidence floor above. Write \(I_e\) for total incident electron kinetic energy and \(D_e\) for the **net debit** attributable to those arrivals. Specify \(u,\alpha\ge0\) such that \(I_e\ge u Q_* A T\), \(D_e\ge\alpha I_e\). A lower bound on the outgoing-from-the-gas trace as a measure implies the first inequality after area-time integration. A lower bound on its integrated energy moment also suffices. A time- or area-varying participation must be integrated with its trace power. Accommodation must be weighted by actual incident energy. Multiplying two separately unweighted local averages need not work.

Count energy fed back to the charged gas by reflected primaries, secondary electrons, ions, radiative return, or the electric circuit once according to the chosen account. An electron's gross deposit on one visit cannot be called a permanent debit if that energy returns before the gate closes. A sufficient condition for \(D_e\le E_{\rm available}\) is that all remaining net outputs and final accounted energy are nonnegative after charging every independent input. Gross electron deposits alone can exceed the initial and generated energy by repeated recycling. An externally biased surface, a spent field or wall thermal reservoir, refueling and blanket multiplication add their supplied energy to this ledger. The conservative figures here allow an unchanged guide or otherwise zero net supply from fields, walls and external equipment.

Use at most \(n_0=5\times10^{19}\) actual loaded pairs per cubic metre of vessel, initial nonrest plasma energy below 94 keV per pair and at most 0.04 primary events per initially loaded pair across the device. For a grant of all primary products and even the eventual neutron beta energy, the nuclear mass release is below 18,400 keV per event. Counting the initial heat once gives \(E_{\rm available}/V\le n_0 j(94+0.04\times18400)=n_0j(830)\). The stronger charged-only bound is \(n_0j(258.4)\) if the N-258 reaction's zero conditional CM emission dipole bounds mean lab alpha energy by 4110 keV per event and no neutron or photon energy is reinjected. Grant all alpha kinetic energy without subtracting incident fuel energies. Inter-species collisional relaxation redistributes the charged stock internally. Emitted radiation and terminal charged energy can only reduce this allowance if they stay outside the credited debit. The 830 and 258.4 keV budgets are alternatives. [All-product mass ledger](shaped-wall-magnet-cycle-budget.md) · [Conditional CM angular law](shaped-wall-coupled-collisional-burn.md)

The microscopic rate ceiling \(b'\le0.09\,\mathrm{s}^{-1}\) implies \(T\ge 0.04/0.09>0.44\) s. It holds for the reference mixture. For other pulses it requires the same accepted kernel and adequate fuel-density control or an independently certified clock. For the actual N-220 vessel let \(a\) be its enclosing transverse radius, \(R=N\ell\) its major radius and \(\delta=\sup|R_{\rm cyl}-R|/R_{\rm cyl}<3\times10^{-9}\). The Euclidean transverse vector \(X=(R_{\rm cyl}-R)e_R+Ze_Z\) has \(\mathrm{div}X\ge2-\delta\), \(|X|\le a\). The divergence theorem yields \((2-\delta)V\le aA\), even without a bound on the slope of the wall. With \(a\le2.1536\ell\), \(N\ge1{,}013{,}916{,}310\), and \(B\) the available keV per pair,

\[
 u\alpha\le {n_0 jB\over Q_* T(A/V)}
 \le {n_0 jB\,a\over(2-\delta) Q_* T}
 < 3.489\times10^{-9} B\,(\ell/\mathrm m).
\]

The first expression uses the actual exposure and is sharp for the given scalar ledger. The other bounds allow the worst enclosed minor radius, minimum clock and a rounded-down incidence floor. [Physical radius and repeat count](shaped-wall-size-bound.md) · [Uniform enclosing radius](shaped-wall-coil-scale.md)

| Physical scale | All-product ceiling on \(u\alpha\) | Charged-only ceiling |
| --- | ---: | ---: |
| \(R\le10\) m | \(2.86\times10^{-14}\) | \(8.90\times10^{-15}\) |
| \(R\le100\) km | \(2.86\times10^{-10}\) | \(8.90\times10^{-11}\) |
| \(\ell=4\) m, hence \(R\ge4{,}055{,}665{,}240\) m | \(1.16\times10^{-5}\) | \(3.61\times10^{-6}\) |

All entries are strict upper bounds. The reference value \(\ell=4\) m is a minor length, and the resulting tolerance is independent of further increases in \(N\) at that fixed \(\ell\). For a different major radius one can use \(u\alpha<2.86\times10^{-15}(R/\mathrm m)\) or the charged-only \(8.90\times10^{-16}(R/\mathrm m)\). Filling a smaller hot inventory reduces the available energy for the same prescribed incident trace. A core temperature alone supplies no such boundary trace.

## A band that is populated throughout the model pulse

A material experiment can cover a bounded energy and angle range. In N-261 consider the last 0.1 s of electron BGK refreshes at each time. For elapsed time at least 0.1 s their probability weight is at least \(1-e^{-0.1}>0.09\) by the rate floor. Earlier, the initial population and all refreshes together have age at most 0.1 s. Each birth law is isotropic Jüttner with \(15\le\theta\le44\) keV. The modeled loss along any intervening radiation-only segment is bounded by \(2C(1.04\times10^{20})c/j<10\) keV/s, using the friction coefficient \(C\) defined in N-261. Thus a refresh at \(13\le K\le20\) keV still has \(12\le K\le20\) keV. Angular isotropy of each reference cohort is preserved. [Cooling map and uniform energy-loss coefficient](shaped-wall-radiative-pulse.md)

In the energy variable the normalized Jüttner law is the gamma law of shape \(3/2\) and scale \(\theta\) reweighted by \(w=(1+K/M)\sqrt{1+K/(2M)}\). Since \(w\le 1+1.25K/M+0.25(K/M)^2\), its gamma expectation is below 1.17 at \(M\ge510\), \(\theta\le44\). Integrating the lower density over \([13,20]\), using \(2/\sqrt\pi>1\), \(44^{3/2}<292\), \(\sqrt{13}>3.6\), \(e^{-20/15}>1/4\), gives probability \(>7(3.6)/(292\cdot4\cdot1.17)>0.018\). At least 0.0016 of the **actual homogeneous reference electron number** therefore occupies \([12,20]\) keV at every gate time. Speeds there exceed \(6.3\times10^7\) m/s. For incidence within 30° of the outward normal, the cosine integral divided by \(4\pi\) is \(\sin^2(30°)/4=1/16\). This band and cone alone contribute **over 1.2 GW/m²**. The gate trace of a material realization must dominate a fraction \(u_{\rm band}\) on these occupied crossings, or directly supply the corresponding integrated angular-energy flux.

With an independently validated lower net accommodation \(\alpha_{\rm band}\) for this band and a passive complement, even the 830 keV allowance requires \(u_{\rm band}\alpha_{\rm band}<1.34\times10^{-10}\) at \(R\le10\) m, \(<1.34\times10^{-6}\) at \(R\le100\) km and \(<0.0543\) at \(\ell=4\) m. For example, 10% measured net transfer throughout this bin and full participation would exclude even the four-metre minor-scale pulse. The closure used to derive bin occupation is the N-261 radiative BGK operator; the unrestricted pressure-to-power inequality above does not require it.

Yadav and Shanker measured **number** backscatter from thick Al, Ti, Ag and Pt over a grid of incident energies and angles. For Al at 16 keV they report 0.152 at normal incidence and 0.184 at 30°, with about 5.5% overall uncertainty for the measurements. These values sample the proposed bin. A passive thick sample's backscattered energy fraction can be bounded by the backscattered yield if each counted electron carries at most the incident energy. Uncounted secondaries, transmission, emission into other channels and subsequent return still need to be bounded. Measurements at finitely many beam settings cannot certify a lower accommodation throughout a continuous bin. A validated material response folded against the actual energy- and angle-weighted incidence can directly test the integrated inequality. [Yadav and Shanker, J. Electron Spectrosc. 151, Table 1, p. 73](https://doi.org/10.1016/j.elspec.2005.11.002)

There are independent direct calorimetric examples. Hubbell and Birkhoff measured Al and Cu electron stopping over 11–127 keV in approximately 200 nm evaporated foils with repelling electrodes returning delta rays. Weissman et al. tested a tilted tungsten pin dump, beginning with a 38 keV beam. Its cooling-water calorimetry recorded 11.1 kW at 21.5 kW beam power and 18.5 kW at 39.8 kW. Their separate estimated total absorption uses a factor of 0.55. The measurements concern those foils or that dump and beam geometry. The device's surface condition, energy and angle distribution, potential, thickness, returning secondaries and pulse history enter its own accommodation measurement. [Hubbell and Birkhoff, Phys. Rev. A 26, 2460](https://doi.org/10.1103/PhysRevA.26.2460) · [Weissman et al., JINST 18, Table 1 and §§3–5](https://doi.org/10.1088/1748-0221/18/04/T04001)

Lean checks `mass_shell_support`, `radial_moment`, `nominal_incidence`, `gate_clock`, `trace_integral`, `product_bound`, `nominal_tolerance`, `scale_examples`, `band_power` and `band_tolerance`. The angular projection, kinetic refresh and weak wall-geometry identifications are supplied by the manuscript arguments. No material accommodation is certified by the code. [Lean source](../../PlasmaLean/Design/HotElectronAccommodation.lean)
