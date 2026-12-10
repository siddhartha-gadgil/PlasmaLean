# A finite reacting core, delayed neutron collection and the pressure of retained ash

| Field | Value |
| --- | --- |
| ID | N-242 |
| Kind | Reacting construction and pressure exclusion |
| Addresses | G-1, G-2, G-4, G-7, G-8, G-10, Q-39 |
| Depends on | N-226, N-238, N-239, N-240, N-241 |
| Dependency requirement | The geometry and initial field endpoints of a chosen tilted sheet, an admissible dilation, local binary D–T reactions and specified thermal, circuit and collection inputs. |
| Produces | A smooth reacting pulse with a finite stopping time, two fuel preparations, a finite neutron flight clock, and a pressure-headroom exclusion independent of burn duration. |
| Status | Smooth relativistic kinetic evolution, boundary geometry and reaction kinematics have manuscript proofs. Lean checks the burn and current/flux implications, neutron geometry, end-of-cycle arithmetic and ash pressure obstruction. |
| Last updated | 10 December 2026 |

A finite-time smooth reacting model now exists on the shaped domain at **fixed initial density and pressure**, after sufficiently large dilation of a chosen ideal template. A smooth current layer widens in physical units and occupies a vanishing fraction of the core. At launch its carrier current equals the curl required by the magnetic field pointwise. On each causal neighborhood of this layer the launch approaches a homogeneous isotropic reaction solution as the device is enlarged. Finite propagation and smooth continuous dependence give the kinetic evolution up to any predeclared finite production time. The model includes D and T depletion, charged alpha births, neutrons and self-consistent electromagnetic fields. It assumes a smooth energy-dependent binary reaction channel. Elastic collisions, neutron scattering and plasma turbulence are outside this evolution. The construction gives no numerical dilation at the specified density. [Reacting curved-layer proof](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md)

In the isolated deep core the evolving fuel and electrons have exactly zero **net** particle flux and kinetic energy flux through each surface element. Momentum reversal pairs opposite velocities with the same evolving density and energy. The magnetic field there is the actual curved harmonic guide. Fuel depletion is a local reaction sink. No particle hits the distant liner during production. These statements address finite-time transport in this model; actual collisional and turbulent transport still need evidence. [Lean flux and fuel estimates](../../PlasmaLean/Design/ThermalWindowBurn.lean) · [Operational transport criterion](../reasoning/2026-12-10-finite-thermal-transport/README.md)

### Maintained fuel and neutron energy

With \(5\times10^{19}\) particles per cubic metre of each fuel, two constructions have explicit thresholds.

| Core preparation | Certified production | Fuel conditions through the first crossing |
| --- | --- | --- |
| Compact isotropic narrow speed shells | 3% of each fuel burns before 16 s | At least 97% of both fuels remain; surviving ion and electron pressure temperatures stay at least 10 keV on the stated shells. |
| Broad, smoothly truncated thermal ion momentum distributions with a 15 keV initial Gaussian parameter | 4% of each fuel burns before 20,000 s | At least 96% remain; both fuel pressure temperatures exceed 10 keV throughout the production interval and electrons retain their 10 keV pressure temperature. |

The microscopic rate is evaluated between surviving particles. In the broad preparation at least one fifth of each fuel initially occupies a useful speed band. Even if every reaction consumes an ion from that band, enough pairs remain to prove the stated rate. The KeV parameter of the truncated initial distribution and its evolving pressure temperature have separate definitions. [Narrow-shell derivation and empirical input](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md) · [Broad thermal derivation and reproducible checks](../reasoning/2026-12-10-shaped-wall-equilibrium/broad-thermal-burn.md)

The distant liner receives **no neutron energy during this production interval** in the dilated construction. On a closed liner contained in a circular tube of minor radius \(a\) with major radius at least \(2048a\), at least 95% of deep isotropic ballistic neutron energy arrives by \(T+6.5a/v_{\min}\). This includes every poloidal orientation in the accepted angular belt. There is a separate finite bound for even exactly tangent rays. A specified fraction of incidence can become useful blanket heat only with adequate absorption, limited parasitic losses and a storage and conversion allowance. At the stated 95% core share, 95% eventual energy recovery, 40% conversion, 50% heating efficiency and declared auxiliary budgets, the narrow example clears a **16 kJ/m³** net cycle target. The broad 15 keV example clears **14 keV per initially loaded pair** under its stated full startup budget. These are sufficient cycle conditions; a built-device recovery or auxiliary-cost guarantee remains open. [Flight and blanket transport model](../reasoning/2026-12-10-shaped-wall-equilibrium/finite-neutron-collection.md) · [Lean neutron flight bounds](../../PlasmaLean/Design/ShapedWallNeutronFlight.lean)

**Physical collection limit.** Including the measured lifetime of a free neutron excludes the assumed 11.4 MeV intact-neutron credit per deep birth in the 16-second construction, even after unlimited collection time. Sufficiently large fixed-template dilations lose positive net electricity from the remote intact-neutron channel. [Free-flight lifetime and cycle exclusion](shaped-wall-neutron-decay.md)

### A fixed pressure cap fails during this burn

Every event adds more than 1.55 MeV times the event density to the total isotropic charged-particle pressure when its alpha remains in the homogeneous core and the incident lab energies are below 60 keV. This counts the pressure of both consumed ions. At 3% burn the increase exceeds **372 kPa**. A fixed cap already saturated by the initial thermal pressure is violated as soon as the fuel begins reacting. There is also an exclusion at every duration. If the full initial thermal stock is charged, at most the full nuclear yield is credited, and heating times electrical conversion efficiency is at most 0.20, positive net export from this retained event population requires **over 66% headroom above the initial charged pressure**. If at least 95% of all credited events occur in such a core, the analogous lower bound is over 62.7% for the stated uniform startup ledger. [Charged-stress calculation and hypotheses](../reasoning/2026-12-10-shaped-wall-equilibrium/broad-thermal-burn.md) · [Lean ash and pressure exclusion](../../PlasmaLean/Design/RetainedAshPressure.lean)

The warm outer taper in this kinetic launch also fails exact static scalar-pressure force balance. Its finite-time existence follows from the evolution equations. N-241 establishes an ideal static sheet at the same prescribed initial pressure with adjustable drive. Proving stability of an evolving smooth edge, accommodating ash pressure or exporting ash energy, and realizing the current, scale and cycle budgets on one device remain necessary for a full design. [Static edge test and current budget](shaped-wall-drive-and-edge.md)
