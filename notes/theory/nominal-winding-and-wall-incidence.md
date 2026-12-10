# Magnetic surfaces and wall heat at the five-tesla operating point

| Field | Value |
| --- | --- |
| ID | N-226 |
| Kind | Fixed-pressure magnetic-surface calculation and kinetic exclusion |
| Addresses | G-1, G-2, G-8, G-10, Q-30, Q-39 |
| Depends on | N-220 for the invariant-circle construction, N-224 for the ideal-energy assumptions and N-225 for the finite-pressure eccentric center and exact Maxwell exclusion |
| Dependency requirement | The magnetic calculation assumes the smooth weak-interface branch on its perfectly conducting fixed wall. The heat result tests a separate regular model with globally isotropic total-energy distributions all the way to the material surface. |
| Produces | Two specified irrational transforms on the nominal eccentric weak equilibrium, an incident wall-power lower bound for general isotropic spectra, and an exclusion of a true vacuum gap for that kinetic ansatz |
| Difficulty | Transferring the favorable magnetic geometry to a smooth pressure-bearing kinetic state with acceptable material fluxes |
| Status | The transport of the winding intervals and the KAM step are an analytic argument with exact rational enclosures for the averaged map. Angular incidence, moment, opposite-charge and numerical wall bounds compile in the default library. |
| Lean evidence | IsotropicWall.Species.hemisphere_cosine, radial_flux_jacobian, core_moment_floor, opposite_signs, nominal_dt_wall, no_empty_gap, retained_fraction_for_cap |
| Audit evidence | All 26 harmonics, global angular remainder, mean correction and three disjoint energy-level brackets at the bounded finite-pressure center. A positive two-shell fixture checks one-sign energy filtering. |
| Last updated | 10 December 2026 |

**Both winding targets persist on the same 5 T, 320.4 kPa, current-neutral ideal equilibrium.** The fixed-pressure center lies inside a disk of radius \(2\times10^{-7}\) in wall-radius units. At every center in this disk the finite-layer estimate controls the missing azimuthal mean of the second-order response. On the two target collars it gives an error below 0.000274 in the first action derivative of the averaged Hamiltonian and below 0.00618 in its second derivative. The second derivative stays above 1.061. Three separated regular levels bracket \(\sqrt2/8\) and \(\sqrt2/2\), so the average has the required irrational circles with nonzero twist. The analytic invariant-circle argument transfers them to sufficiently weakly shaped N-220 members. The allowable physical wall amplitude remains unevaluated. The preceding ideal stability and finite-pulse Maxwell exclusion apply to the same field. [Finite-center winding derivation and replay](../reasoning/2026-12-10-shaped-wall-equilibrium/nominal-eccentric-winding.md) · [Equilibrium and current-closure assumptions](sharp-sheets-finite-pulse.md)

**A regular thermal model can fail even after removing the sharp current interface.** Suppose each species has a nonnegative global energy spectrum \(F_s\) and \(f_s(x,v)=F_s(m_s|v|^2/2+q_s\phi(x))\), including at the wall. In this nonrelativistic model angular integration gives the one-way incident kinetic power per unit area,

\[
F_{\mathrm{inc},s}(\phi)=\frac{2\pi}{m_s^2}\int(E-q_s\phi)_+^2F_s(E)\,dE .
\]

Lowering a particle's potential energy increases this kernel for every energy. A change in potential from the hot core to any point of the wall lowers the potential energy of at least one charge sign. The same monotonicity for density already excludes an empty annulus if both signs populate the core. For a species with number density \(n_s\), mass \(m_s\) and pressure temperature \(\Theta_s\) in joules, the sharp core incidence floor is

\[
 F_{\mathrm{inc},s}\ \ge\ \frac{3n_s\Theta_s}{8}\sqrt{\frac{3\Theta_s}{m_s}} .
\]

At the illustrative equimolar D–T reference \(n_e=10^{20}\,\mathrm{m}^{-3}\) with all three species at 10 keV, the sum over incident ions and electrons exceeds **65 GW/m² at every wall potential**. A 10 MW/m² *incident* cap fails directly. A 10 MW/m² *deposited* cap would require the surface to retain less than one part in 6500 of the incident kinetic energy under the stated deposition law. Sources that populate only particular orbits, an anisotropic edge or a loss cone change the wall trace and require their own calculation. [Compiled angular, moment, vacuum and wall results](../../PlasmaLean/Theory/Kinetic/IsotropicWall.lean)
