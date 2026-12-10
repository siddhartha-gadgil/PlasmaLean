# Which momenta confine full particles on the shaped wall?

| Field | Value |
| --- | --- |
| ID | N-231 |
| Kind | Exact symmetry obstruction and finite-time full-orbit bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 for the wall and harmonic wells, N-226 for the alternate plasma core, N-229 for the major-radius floor |
| Dependency requirement | Euclidean fixed geometry and a vacuum magnetic well for the rigidity result. A measured guide-field error, spatial clearance and launch distribution for the pulse estimate. |
| Produces | The full finite wall symmetry group, exclusion of affine particle integrals on open interior patches and a quantitative 16-second alternative |
| Difficulty | Certifying the amplitude needed for the guide-field tolerance and controlling the self-consistent field, collisions and sources |
| Status | Local dynamical and algebraic lemmas checked in Lean. The wall classification, analytic continuation, thermal tails and magnetic convergence are manuscript deductions. |
| Lean evidence | Kinetic.affineMomentum_jet_iff, affineMomentum_speedSphere_iff, affineMomentum_zero_at_morse, affineMomentum_vacuum_axis_derivative_zero, FullOrbitPulse.cylindrical_excursion and sixteen_second_heat_margin |
| Audit evidence | The discrete symmetry proof uses two noncancelling wall harmonics. The positive confinement estimate checks both signs of particle charge and a common energy cutoff for displacement and tails. |
| Last updated | 10 December 2026 |

**The original shaped vacuum field has no nonconstant, time-independent first integral affine in velocity on any open interior spatial patch** in the sufficiently small amplitude regime with a strict positive magnetic well. Writing an integral as \(mK(x)\cdot v+q\psi(x)\) and testing the full equations at different velocities forces \(K\) to be a Euclidean Killing field preserving magnetic strength. Analytic continuation carries this condition from a patch to the wells. Three noncollinear images of a strict minimum fix a rigid motion. Alternatively, one positive vacuum Morse minimum suffices by the local curl, divergence and Hessian identities. At zero electric field, an open set of directions at one positive speed already gives the obstruction. The physical wall has exactly the dihedral symmetry group of order \(2N\), and the oriented normalized field and wall together retain the cyclic subgroup of order \(N\). [Affine obstruction](../reasoning/2026-12-10-shaped-wall-equilibrium/affine-momentum.md) · [Wall symmetries](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md) · [Lean proof components](../../PlasmaLean/Theory/Kinetic/AffineMomentum.lean)

**A finite-time orbit bound survives.** In cylindrical coordinates write the comparison guide as \((C/R)e_\phi\). For actual particle momentum \(p\) and charge \(q\), track \((R-Rp_z/(qC),\ z+Rp_R/(qC))\). Differentiation cancels the leading gyromotion and bounds its drift by the curvature, electric force and local field error. The estimate applies to relativistic and nonrelativistic momenta and to either sign of charge. [Derivation and operating envelope](../reasoning/2026-12-10-shaped-wall-equilibrium/full-orbit-pulse.md) · [Lean excursion theorem](../../PlasmaLean/Theory/Kinetic/FullOrbitPulse.lean)

For the 2 m reference minor radius and a 5 T guide, the worked example uses zero electric field, a magnetic error at most \(10^{-13}\) relative to the guide on the protected tube, and the stated near-circular radius bounds. For independent uniform spatial launches in the named region and 10 keV Maxwell–Jüttner momenta, more than **95.73% of particles and 95.37% of initial kinetic energy** of each species stay inside through 16 s. The convergence argument gives sufficiently small wall amplitudes and leaves their numerical threshold open. Collisions, heating, fusion and the plasma's field response require separate bounds to meet the full finite-pulse criteria. [Volume, cutoff and tail calculation](../reasoning/2026-12-10-shaped-wall-equilibrium/full-orbit-pulse.md) · [Operating criteria](../reasoning/2026-12-10-finite-thermal-transport/README.md)
