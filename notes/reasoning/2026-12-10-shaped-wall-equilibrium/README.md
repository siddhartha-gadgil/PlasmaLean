# A pressure-bearing, ideally stable core on the prescribed shaped wall

| Field | Value |
| --- | --- |
| ID | N-458 |
| Kind | Constructive equilibrium, stability analysis and candidate exclusions |
| Addresses | G-1, G-2, G-4, G-8, G-10, Q-30, Q-39 |
| Depends on | N-44 for the straight close-wall interface estimate, N-456 for the repeated Euclidean wall and its twist, N-457 for the finite-pulse contracts |
| Dependency requirement | Smooth harmonic Neumann fields, fixed conducting wall, a movable tangential discontinuity and the ideal plasma–vacuum energy principle. Finite-pulse applications additionally require an independently specified kinetic and operating model. |
| Produces | A weak equilibrium and all-period ideal interface bound on the same wall, two internal tori, a kink exclusion, two pressure obstructions and current–pressure screening |
| Difficulty | Obtaining thermal D–T and electron fluxes, wall loads and output for the same pressure-bearing field at independently specified machine settings |
| Status | Analytic proofs in the stated models. The nonlinear interface construction, stability transfer and KAM theorem are informal. Scalar kink and pressure screens compile in Lean. Full C1–C5 feasibility remains open. |
| Lean evidence | The default modules ConductingWallKink, CollisionalBarrier, WallMomentum and ShapedWallPulse check the kink interval, pressure–current constraint, stochastic crossing reduction, kinetic trace laws, wall energy flux and finite-gain duration. CylinderInterfaceGap supplies the conditional straight-cylinder lower bounds. |
| Audit evidence | Exact rational enclosures for the fixed-interface obstruction. Independent checks of the shape derivative, magnetic-flux projection and thin-shell limit. |
| Last updated | 11 December 2026 |

**One pressure-bearing configuration on the N-456 outer wall has both prescribed rotational transforms and a nonnegative ideal-MHD potential energy for every admissible full-device perturbation.** The construction uses a plasma–vacuum interface inside a rigid perfectly conducting wall. It requires a toroidal sheet current. The energy controls displacement of the interface in a half-derivative Sobolev norm. Fluid relabelings can have zero energy. The proof does not give bulk displacement coercivity, stability to resistive perturbations or a burning plasma.

## Verdict for the finite operating pulse

[Pressure and transport investigation log](log.md)

The two original magnetic rotations persist in the ideal sharp-sheet construction. Its ideal stability proof and the operating measurements of the later kinetic pulses apply to different states. The table identifies which state has been tested against which condition.

| Candidate on the shaped vessel | What the same state achieves | Decisive test |
|---|---|---|
| Original harmonic guide, connected scalar equilibrium, neutral specular material | The vacuum field supplies the marked rotations. Anisotropic particles can match the scalar core and cold-edge readings at launch. | A gyrotropic wall distribution through an interval, including rotation-covariant collisions in the classical grazing model, gives **more than 1144 W/m²** of whole-wall mean gross incidence. The cap is 600 W/m². Gyrotropy in a gas-side collar at one smooth operating time gives a stronger pointwise bound. [Boundary geometry](../../theory/shaped-wall-gyrotropic-wall-compatibility.md) · [Grazing transport](../../theory/shaped-wall-grazing-gyrotropy.md) · [Collision-source comparison](../../theory/shaped-wall-paired-grazing.md) |
| Ideal sharp pressure interface on the stable tilted branch | The marks, distributional force balance and all-mode nonnegative ideal energy hold for the ideal fluid sheet. | The jump needs over **994 kA/m**. Including massive surface carriers in the measured scalar pressure excludes that current even on one slice. The specified sharp 15 keV freely crossing launch also fails its wall or startup-energy test at every duration covered by its rate and gap estimates. [Surface-carrier test](../../theory/shaped-wall-kinetic-surface-stress.md) · [Particle launch](../../theory/shaped-wall-finite-gap-triton-dose.md) |
| Smooth fuel-separated transition with ordinary current | The two marks, thermal and material readouts, and modeled absorbed gain of at least **1.69 in 1.5 s** hold on a sufficiently dilated vessel. | Its D/e layer gives a nonzero scalar force on an interior box throughout the pulse, including after averaging the stress. [Kinetic construction and box test](../../theory/shaped-wall-evolving-thermal-pedestal.md) |
| Rotating smooth layer with exactly matched initial core and collar pressure | A finite planar solution realizes both tilted field vectors and the measured scalar balance. Closing the layer around the marked reacting core retains the finite-pulse performance. | Fuel consumption breaks scalar equilibrium immediately. At the gate the normalized trace virial is below **−1470 Pa** and the peak radial force density times minor length exceeds **62.8 kPa**. The launch test applies at every size admitting the preparation and its smooth local evolution. [Planar solution](../../theory/shaped-wall-thermal-trace-arc.md) · [Closed pulse](../../theory/shaped-wall-reacting-trace-arc.md) · [Local force](../../theory/shaped-wall-minor-radius-force.md) |
| Smooth anisotropic loading on the original harmonic guide | A stationary collisionless planar comparison has no total current, constant scalar pressure and two cold walls. Its distributions give valid shaped-vessel launch readouts. | Turning on the prescribed D–T reaction gives distinct hot and cold pressure derivatives in the interior. Its static force balance cannot persist. [Kinetic construction](../../theory/shaped-wall-gyrotropic-isobaric-slab.md) · [General trace budget](../../theory/shaped-wall-kinetic-trace-ignition.md) |
| Repaired two-beam preparation | At ignition the same trace carries 480652.9902 Pa, has zero first normal scalar-force error, and stays below 597 W/m². | Its smooth specular launch fails in the prescribed collisionless and matched Maxwell–BGK models. A weak collisionless test-particle solution can stay below 600 W/m² through a finite gate in the prescribed guide. Its nuclear output is zero, and restoring the prescribed collisions in the same guide exceeds the material cap. With evolving Maxwell fields, the global reacting preparation loses scalar equilibrium at ignition for every nonnegative scalar relaxation rate under the interior trace conditions. [Interior fuel test](../../theory/shaped-wall-mixed-fuel-ignition.md) [Launch condition](../../theory/shaped-wall-bgk-grazing-launch.md) · [Weak continuation](../../theory/shaped-wall-weak-angular-pulse.md) · [Reacting comparison](../../theory/shaped-wall-reacting-weak-wall-refill.md) |
| Staged fuel exchange on the same wall | The 15 keV core, low-incidence wall, scalar pressure and its first time derivative match at ignition. | The core pressure accelerates more than 676,000 Pa/s² faster than a uniform tritium-free region. This excludes maintained scalar equilibrium with evolving Maxwell fields under local second-derivative assumptions. In the prescribed magnetic field the same wall exceeds 632 W/m² by 2.5 ns. [Construction and verdict](../../theory/shaped-wall-staged-pressure-production.md) |
| Dense angular electron belts with radial cold ions | At fixed density the material spectra can match every pressure attained by the reacting core. Their instantaneous gross incidence is below 539 W/m². | Maintaining them on the current-free guide at the nominal rate would send more than **5,604 J/m²** of first-impact alpha energy to the wall. The pulse allows **900 J/m²**. [Core and pressure range](../../theory/shaped-wall-core-pressure-window.md) · [Pulse exclusion](../../theory/shaped-wall-alpha-recoil-incidence.md) |
| Cold ions redistributed into four velocity boxes | This repair passes the near-wall normal-stress comparison and stays below 580 W/m² as a material distribution. | A deeper cut within **0.90 μm** needs more than **0.103 Pa·s** of additional inward impulse per unit wall area. Supplying it by the specified D–T reaction would deliver over **3.786 MJ/m²** of gross alpha incidence. [Construction](../../theory/shaped-wall-skipping-ion-trace.md) · [Deeper pulse exclusion](../../theory/shaped-wall-deep-skipping-stress.md) |
| Protected core and controlled fuel-free buffer | Their charged distributions solve the specified local kinetic and Maxwell equations, with the same scalar pressure throughout the **full 1.5-second gate**. | This matching is on separate interior regions. The transition, the material and the stability of an assembled device still require a common solution. A separate stationary planar construction preserves all bulk moments while reducing material incidence. [Full-gate tracking](../../theory/shaped-wall-full-buffer-tracking.md) · [Canonical-momentum slab](../../theory/shaped-wall-canonical-harmonic.md) |
| Controlled radial buffer feeding a transparent material collar | The separated core and buffer match pressure throughout 1.5 s. The earlier canonical slab supports cold material in a flat comparison. | No ash-free convex mixture of the tested single harmonics reaches the late pressure. A fully covering transmitting layer up to 350 m thick in the specified geometry delivers over **577,000 J/m² by 4 µs**, when the allowance is **0.0024 J/m²**. Gates shorter than this miss absorbed breakeven under the whole-device fuel-overlap bound. With a changing electric field up to 100 MV/m the original buffer still delivers over 565,000 J/m² by four microseconds. A separate thin-layer test covers other conservative radial buffer spectra. [Harmonic limit](../../theory/shaped-wall-harmonic-density-ceiling.md) · [First arrivals](../../theory/shaped-wall-buffer-transmission.md) · [Any duration](../../theory/shaped-wall-buffer-gain-duration.md) · [General radial buffers](../../theory/shaped-wall-buffer-energy-defect.md) · [Bounded electric deflection](../../theory/shaped-wall-bounded-electric-flight.md) |
| Angular pressure carriers on the harmonic guide | A fixed direction can graze a local patch. Fresh collisions generate electrons independently of the initial angular spectrum. | More than 5.9% of a weak shaped torus faces each fixed direction in the stated cone. The 16 mm thermal refill test exceeds the entire 1.5 s incidence allowance. Maintained gyrotropy on the actual guide forces spatially constant species spectra in each connected region under the stated kinetic sources. [Refill](../../theory/shaped-wall-pressure-driven-refill.md) · [Gauss map](../../theory/shaped-wall-toroidal-normal-coverage.md) · [Gyrotropic rigidity](../../theory/shaped-wall-homogeneous-buffer-rigidity.md) |
| Whole-device energy and exterior fuel | Enlarging the protected hot radius to 0.95 of the minor scale clears 1.935 absorbed gain with the full initial load charged. | At uniform endpoint pressure the specified narrow fuel-separated and dense cold-fuel preparations have gain below 1.534 and 1.583. Continuing the wide core’s controlled buffer to the material instead violates the 100 eV species limits. [Energy budget and wide core](../../theory/shaped-wall-exterior-burn-budget.md) · [Cold fuel](../../theory/shaped-wall-cold-fuel-yield.md) |
| Fixed-energy, dense D/e wall for the wider core | Explicit smooth specular wall distributions track the entire pressure curve with constant energy per species, temperatures below 100 eV and gross incidence below 470 W/m². | An empty interval of electron energies forces zero thermal production in a nearby gas collar. Short returning flights through that collar contradict the falling maximum at another energy. A separate rate and depth test excludes some populated-gap repairs. [Variable thermal targets](../../theory/shaped-wall-variable-target-refill.md) · [Conservative spectra](../../theory/shaped-wall-conservative-edge-trace.md) · [Returning-particle exclusion](../../theory/shaped-wall-returning-trace-gap.md) |
| Positive thermal background and a collisionless edge with inner inflow | A strictly positive gas carries the nominal pressure at the actual material for 1.5 s. Angular corrections preserve all radial moments and give zero pressure, charge and current gradients on that wall, with gross incidence below 480 W/m². | The collar can be very thin. Its incoming particles must be supplied by the next layer. A deeper gas containing the tested returning flights can fail even with a positive electron background. [Positive spectra](../../theory/shaped-wall-grazing-thermal-trace.md) · [Return test](../../theory/shaped-wall-returning-thermal-floor.md) · [Exact transport](../../theory/shaped-wall-transported-thermal-edge.md) · [Boundary force and current](../../theory/shaped-wall-pressure-matched-edge.md) |
| Closed collisionless supply and exact pressure inside the gas | An initial particle distribution on the closed vessel supplies the entire nominal wall history below 425 W/m², with extreme high-energy particles. | The preceding two-endpoint transported layer fails exact C4 for every positive thickness and open gate interval. A collisionless exterior surrounding the nominal core cannot produce the required integrated scalar pressure under any loading. A source-bearing or current-carrying alternative remains open. [Closed initial data](../../theory/shaped-wall-kinetic-annular-extension.md) · [Local pressure obstruction](../../theory/shaped-wall-pressure-clock-rigidity.md) · [Exterior source balance](../../theory/shaped-wall-exterior-pressure-production.md) · [Return averaging](../../theory/shaped-wall-return-averaging.md) · [Sheath test](../../theory/shaped-wall-electrostatic-edge-barrier.md) · [Thermal replenishment](../../theory/shaped-wall-thermal-return-aperture.md) · [Fuel transmission](../../theory/shaped-wall-core-tritium-transmission.md) |
| Current-carrying fields and a transmitting graded gas | A prescribed straight-field buffer can carry real tritons and track the burn for 1.5 s. On the shaped core rim, retuned particle spectra satisfy successive Maxwell and pressure launch constraints. | A preloaded magnetic field fails on a passive conducting launch with no initial electric field. Analytic field continuation and finite-degree bounds also limit repairs to the wide protected core. [Magnetic response](../../theory/shaped-wall-magnetic-pressure-production.md) · [Geometric transfer](../../theory/shaped-wall-magnetic-conjugacy.md) · [Controlled transition](../../theory/shaped-wall-controlled-pressure-transition.md) · [Spatial continuation](../../theory/shaped-wall-protected-core-continuation.md) · [Coupled current response](../../theory/shaped-wall-graded-current-response.md) |
| Homogeneous hot gas on the actual harmonic guide | Changed active D/T ratios reproduce the nominal burn pressure for 1.5 s. Tail and electron tuning preserve the three species’ density and temperature floors, zero signed flux and absorbed gain above 2.30. | Each wall point receives over 8 TW/m² from electrons for the full pulse against 600 W/m² permitted. A position-dependent edge would have to change the incident spectrum. [Pressure control](../../theory/shaped-wall-hot-pressure-control.md) · [Prepared and angular straight-guide comparisons](../../theory/shaped-wall-prepared-hot-pulse.md) · [Core and wall verdict](../../theory/shaped-wall-hot-core-thermometry.md) |
| Spatially distinct hot and cold populations | A positive reacting hot gas can cross a zero in the pressure response inside its operating gate. On a separate curved toroidal comparison, angular distributions can change the material flux while preserving pressure and reaction output. | A cold collisional edge on the actual harmonic field has a measured pressure-supply requirement. Transmitting the hot toroidal momentum law to the material also forces a gate-mean meridional stress below 0.015 eV per electron at the specified cap. [Pressure crossing](../../theory/shaped-wall-interior-pressure-crossing.md) · [Curved angular transport](../../theory/shaped-wall-curved-angular-transport.md) · [Cold-edge pressure supply](../../theory/shaped-wall-spatial-electron-shielding.md) · [Finite-size material test](../../theory/shaped-wall-cold-edge-collision-clock.md) · [Toroidal-label heat bound](../../theory/shaped-wall-toroidal-momentum-exposure.md) |
| Pressure inflow at the cold material | A closed neutral slab tracks the burn curve below 400 W/m² on a positive submicrometre layer. A shaped inner annulus admits a self-consistent inflow for a positive interval. | A centered grazing distribution at the true curved wall forces a normal pressure gradient. Changing the angular distribution and its inflow removes successive launch obstructions. [Can inward pressure transport supply the curved cold layer?](../../theory/shaped-wall-inflow-pressure-layer.md) · [Can a reflecting material layer carry the full pressure history?](../../theory/shaped-wall-ballistic-pressure-inflow.md) · [Can the curved material support the correct pressure at ignition?](../../theory/shaped-wall-grazing-notch.md) |
| Angular scattering and material resolution | A radial cold electron population stays outside an initially empty energy shell under arbitrarily fast pure angular scattering. | Freely scattering zonal populations fail under the stated clocks. A degree-one-million fit to the nominal heat-weighted polar distribution has total variation error above 0.88. [What changes when collisions scatter directions at fixed speed?](../../theory/shaped-wall-angular-diffusion-edge.md) · [Can angular diffusion preserve a curvature-compatible trace?](../../theory/shaped-wall-angular-curvature-rigidity.md) · [What angular resolution can distinguish a pressure-bearing cold edge?](../../theory/shaped-wall-material-angular-resolution.md) |
| Shifted observation and driven fields | The specified dilute preparation retains its absorbed-gain estimate. | Shifted and time-averaged observations retain a quantitative stress mismatch. An externally driven alternative has an additional, measurable momentum budget. [Does any finite window of the original pulse admit a common equilibrium?](../../theory/shaped-wall-fixed-pulse-verdict.md) · [Can an electrical drive cycle maintain scalar equilibrium?](../../theory/shaped-wall-dynamic-pressure-support.md) |
| Corrected two-band layer at ignition | Reflection and scalar force balance hold through two time derivatives. | The third derivative excludes the launch. On the sufficiently weak fixed shaped family even arbitrary grazing retuning and cubic changes retaining its second time trace fail under the stated material bounds. [Can the corrected cold layer pass third reflection?](../../theory/shaped-wall-third-reflection.md) · [Does the corrected layer generate a compatible magnetic force?](../../theory/shaped-wall-third-magnetic-response.md) · [Can a narrow grazing correction survive the third derivative?](../../theory/shaped-wall-third-angular-obstruction.md) · [Can several angular corrections work everywhere on the shaped wall?](../../theory/shaped-wall-third-wall-rank.md) |

A separate instantaneous test applies to arbitrary angular distributions. At the operating wall limit more than 99.93% of kinetic trace must lie within 3.59° of the tangent plane. A neutral nongyrotropic collar realizes the low-power particle trace on the actual wall, but its current disagrees with the prescribed harmonic guide. At 600 W/m², separately drifting isotropic species with a single electronic rest population can carry less than 18.47 Pa of mean proper thermal pressure. With the specified cold material-frame pressure-per-particle readings, even arbitrary D/T ion directions demand over 1800 W/m² under the single-electron-rest-frame hypothesis. [Angular budget](../../theory/shaped-wall-angular-budget.md) · [Nongyrotropic collar](../../theory/shaped-wall-transverse-wall-population.md) · [Rest-frame thermal pressure](../../theory/shaped-wall-drifting-thermal-wall.md)

The remaining tests depend on how the wall particles evolve. A dense D/e preparation with conservative thermal relaxation exceeds 750 W/m² in 3 ns. If the electrons instead have one isotropic rest frame at each wall event, even ratios of whole-gate pressure and density means force incidence above 920 W/m² under the stated ion budget. In the collisionless prescribed field both plateaus survive at fixed minor length on sufficiently weak members. Continuing the transverse wall population with its own magnetic field yields an exact stationary kinetic collar, whose scalar pressure violates C4 on a convex patch. [Collisional source](../../theory/shaped-wall-collisional-wall-refill.md) · [Mean thermometry](../../theory/shaped-wall-thermal-wall-mixtures.md) · [Finite-time orbits](../../theory/shaped-wall-characteristic-aperture.md) · [Self-consistent collar](../../theory/shaped-wall-ampere-collar-continuation.md)

The self-consistent magnetic collar reaches the correct material pressure and cancels the first force error. A positive angular profile can match any prescribed finite number of normal derivatives of pressure and current. Every fixed nonconstant common aperture in this construction ultimately fails a derivative at the actual device size. In a spherical comparison, the interior pressure supplies an independent constraint. [Magnetic collar](../../theory/shaped-wall-grazing-pressure-collar.md) · [Fixed-size obstruction](../../theory/shaped-wall-fixed-size-collar-rigidity.md) · [Spherical comparison](../../theory/shaped-wall-spherical-billiard-rigidity.md)

Two rotating beams reach 480652.9902 Pa and gross incidence below 597 W/m² at launch. The first beam law fails the wall pressure derivative. The revised law matches that derivative, but its grazing spectrum cannot be the initial trace of any smooth specular collisionless pulse of positive duration with the prescribed guide and zero electric field. The same preparation fails in the common thermal relaxation model under the stated launch-field conditions. A fixed, nonisotropic analytic prescription depending only on the material normal and shared across a momentum band also fails the collisionless test for sufficiently weak shaping, with a threshold depending on the prescription. [Actual beam laws](../../theory/shaped-wall-rotation-orbits.md) · [Repaired launch](../../theory/shaped-wall-resonant-grazing-launch.md) · [Meridian holonomy](../../theory/shaped-wall-grazing-launch-holonomy.md) · [Relaxation at launch](../../theory/shaped-wall-bgk-grazing-launch.md)

Comparing two different helical phases of the same toroidal cell also excludes compact families of retuned angular profiles that retain a nonzero second pitch coefficient. If smoothness at grazing is relaxed, an actual characteristic solution in the prescribed guide can preserve the repaired wall readings to the specified margins for any fixed finite pulse, with sufficient shell energy and dilation. The same history can maintain an exact 15 keV core with arbitrarily small whole-vessel scalar-pressure and current errors. Its nuclear gain is zero. When the prescribed thermal relaxation and D–T reaction sources are restored in the fixed guide, the charged-particle incidence exceeds the operating budget. A self-consistent reacting Maxwell history with different data remains open. [Retuned lobes](../../theory/shaped-wall-phase-pair-obstruction.md) · [Weak finite-pulse continuation](../../theory/shaped-wall-weak-angular-pulse.md) · [Reacting weak-history test](../../theory/shaped-wall-reacting-weak-wall-refill.md)

Two interior pressure measurements decide the global repaired launch even if the electromagnetic field evolves. The hot core starts below 315,102 Pa/s. At the specified relaxation rate the outer gas starts above 479,050 Pa/s. Near equal mixing, fusion between hot deuterons and cold tritons alone produces over 1.94 MPa/s, and the thermal relaxation term is nonnegative. Thus changing that rate, including turning it off, cannot restore the required scalar equilibrium. The initial spectra, initial fields and interior moment traces enter this conclusion. A different fuel loading can change the answer. [Two-region pressure comparison](../../theory/shaped-wall-initial-pressure-split.md) · [Mixed-fuel comparison](../../theory/shaped-wall-mixed-fuel-ignition.md)

The spatial size of the buffer also constrains changes of the fuel preparation. At unit relaxation frequency the sustained pressure balance would require more than 130,000 Pa/s² of acceleration from velocity transport or other local sources. No initial velocity distribution can supply this throughout a tritium-free ball of radius 2.00 × 10⁹ m. A sharp tensor comparison also bounds curved layers and regions containing some reactive fuel. [Kinetic moment calculation](../../theory/shaped-wall-fuel-buffer-curvature.md) · [Geometric restriction](../../theory/shaped-wall-fuel-buffer-geometry.md)

Time-dependent scattering can synchronize the pressures of two separated interiors on the actual guide for at least 0.23 s. In the originally prepared reacting exterior, satisfying both the gross incidence and the three measured temperature limits would put an interior pressure below 484,014 Pa, while the protected core exceeds 636,000 Pa near the gate. The contradiction in the prescribed harmonic field holds uniformly for every integrable temporal scattering schedule common across that exterior. The size assumptions and the outer spectra still matter. [Controlled histories](../../theory/shaped-wall-synchronized-buffer.md)

Two whole-vessel tests complement the interior probes. A Neumann pressure measurement prices the relative volumes of the reacting and inactive regions without a lower bound on their widths. Independently, the two endpoint virials and the charged energy ledger determine what the requested gain must cost in mechanical traction or electric storage, even with changing interior magnetic fields. The 56% energetic loading also has an explicit realization on sufficiently weak vessels. [Pressure and volume](../../theory/shaped-wall-global-ignition-balance.md) · [Gain and mechanical measurements](../../theory/shaped-wall-burn-gain-traction.md)

Spatially varying scattering leaves a gap above 48 kPa even after averaging over the entire wall and gate for the prepared exterior with the stated modulation and exposure bounds. A momentum bound on local kinetic gains also tests arbitrary changes in the rate. For a denser wall gas at late pressure, a gyrotropic electron population would require over 79.9 kPa of helium pressure. Changing the angular distribution of the cold electrons yields positive instantaneous alternatives up to 1.4 MPa. [Whole-gate test](../../theory/shaped-wall-spatial-collar.md) · [Arbitrary rate variation](../../theory/shaped-wall-grazing-envelope.md) · [Cold wall inventory](../../theory/shaped-wall-gyrophase-density.md)

The vacuum return has a stable elliptic magnetic axis. A third invariant torus surrounds over one fifth of the vessel with winding below 0.12 throughout its punctured interior. The two original marks retain their target rotations. [Vacuum return and physical axis](../../theory/shaped-wall-vacuum-return.md)

The dense belts have enough instantaneous pressure capacity for the protected core over the gate. A normal extension into 0.1 μm of gas exceeds the gate-mean power limit at unit scattering, and conserved momenta exclude a stationary current-free planar continuation of the same trace. Independent of all angular assumptions, 100 eV thermometry paired with gross incidence caps the D/T/e pressure below 1.923 MPa. A separate energy account for the older reacting exterior uses a single cumulative incidence measurement to bound its bulk pressure. [Shaped-wall orbit test](../../theory/shaped-wall-dense-belt-evolution.md) · [Canonical momenta at a flat wall](../../theory/shaped-wall-canonical-belt.md) · [Protected core pressure](../../theory/shaped-wall-core-pressure-window.md) · [Unrestricted count capacity](../../theory/shaped-wall-wall-count-capacity.md) · [Whole-gate power test](../../theory/shaped-wall-integrated-incidence.md)

In the dense pressure-matching belt, outward mean neutron momentum could supply the missing force only by sending more than 5,604 J/m² of alpha energy to the material. Its entire 1.5-second gross allowance is 900 J/m². This rejects the reacting belt on the current-free curved guide even when the interior populations are free, under the stated pressure, phase-density and collision inputs. [Curved collar force](../../theory/shaped-wall-curved-belt-momentum.md) · [Native pulse rejection and alpha transport](../../theory/shaped-wall-alpha-recoil-incidence.md)

Redistributing the cold ions can repair the normal stress at the original measurement depth while retaining the material limits. The same populations are constrained by measurements deeper inside the gas. [Modified wall spectra](../../theory/shaped-wall-skipping-ion-trace.md) · [Deeper momentum test](../../theory/shaped-wall-deep-skipping-stress.md)

A simultaneous test of all depths now distinguishes incompatible mixtures from genuine low-power launch spectra in the planar model. At the original pressure, some spectra pass every normal-stress comparison even though more than 15% of their electrons necessarily lie outside the cone that passes for each isolated symmetric pair. Compatibility depends on compensation between populations. [All-depth feasibility](../../theory/shaped-wall-depth-duality.md) · [Angular cost and harmonic depth probes](../../theory/shaped-wall-depth-safe-directions.md)

Convex angular pressure on an elliptic wall patch would force mean gross incidence of at least 495 kW/m² at the specified operating pressure. A separate collision test starts at the point where each electron is scattered. Under the stated gain measurements in a 1.5 nm gas layer, local drifts of 92.5–93.5 km/s in arbitrary directions force a 1.5-second mean above 845 W/m². This forward count covers opposing flows with negligible overlap in their momenta. [Angular pressure](../../theory/shaped-wall-convex-angular-pressure.md) · [Slow-flow test](../../theory/shaped-wall-magnetized-wall-refill.md) · [Opposite drifts](../../theory/shaped-wall-opposite-bulk-drifts.md) · [Counting emitted electrons](../../theory/shaped-wall-emitted-wall-returns.md)

For the original vacuum guide, exact realization by free-space closed filaments entails at least 1,013,916,310 linked loops unless a conductor spans more than √3 times the major radius. A finite-tolerance estimate separately measures the cost of using 70 confined current packages. The project’s five physics clauses specify no coil count. [Coil count and finite field error](../../theory/shaped-wall-repeated-coils.md)

**Unresolved on the original wall.** A material distribution can distinguish positions with the same normal, change its angular form across energies, or have nonanalytic variations flat at grazing. A kinetic trace defined only almost everywhere in time also needs a physical launch condition: changing the values prescribed at a single time leaves cumulative transport unchanged, whereas a smooth trace at startup has the one-sided derivatives used in the launch proof. Weighted regularity away from grazing is common in kinetic boundary problems. [Guo et al. on specular regularity](https://arxiv.org/abs/1212.1694) The collisional tests depend on the actual electron source and material law. Positive divergence-free stresses with small wall-normal pressure exist on this geometry. Realizing one with a kinetic history satisfying all the operating criteria, or ruling out all such histories, remains open. [Stress construction](../../theory/shaped-wall-stationary-stress.md) · [Finite-pulse criteria](../2026-12-10-finite-thermal-transport/README.md)

The gain estimates credit the energy released in the modeled fusion events. They use a selected nonradiating D–T channel and an insulated specular liner. Electrical collection and conversion require a separate energy account. The operational confinement test uses particle and energy losses on the specified cuts through the declared pulse. [Finite-time transport and literature](../../theory/shaped-wall-finite-first-passage.md) · [Supplied sources used in the candidate search](../2026-12-09-conceptual-stellarator-design/supplied-sources.md)

## How the stable configuration is selected

Normalize the outer radius to one for the geometric construction. For physical formulas let \(a\) and \(b\) be the dimensional reference interface and outer radii, \(B_i\) the core guide field and \(\mu_0\) the permeability. Choose

\[
0<s\leq 1/4,\qquad 1<b/a\leq1+s/16,\qquad
B_e=B_i\sqrt{1-3s/4},\qquad K=a B_i\sqrt{s}.
\]

At the straight reference the exterior has axial field \(B_e\) and azimuthal field \(K/r\). Set the pressure difference to \(sB_i^2/(8\mu_0)>0\). Solve the total-pressure matching equation for the moving interface while fixing these periods, the pressure difference and the actual N-456 wall. Invertibility on one cell gives a weak MHD equilibrium on the whole closed torus. An estimate uniform in the phase gained between cells transfers the cylinder's positive interface energy to the shaped device. The proof retains a separate flux projection for exactly periodic displacements, including uniform expansion. Choosing \(s>0\) sufficiently small first, then the wall amplitude sufficiently small for that fixed \(s\), gives tori of transforms \(\sqrt2/8\) and \(\sqrt2/2\) inside the hot core. There is no evaluated joint amplitude or reactor-scale operating point. [Close-wall existence, energy and winding proofs](close-wall.md) · [Shape derivative and pressure matching](ift-check.md) · [Supplied cylinder construction](../../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex)

| Criterion | Evidence on this configuration |
| --- | --- |
| C1, current and winding | Core meridional cuts bounded by the constructed tori carry zero current. A cut extending beyond the sheet carries \(2\pi |K|/\mu_0\), which must meet the specified device limit. The two transforms hold at the same pressure. |
| C2, thermal transport | In the stable core a \(c\sqrt{\epsilon}\) collisionless thermal cohort makes repeated true bounces for the stated finite horizon. A separate collisional full-Lorentz calculation bounds whole-core number and energy lost across the interface. A physical two-species heat flux and electric-field closure over a burn remain open. |
| C3, finite-pressure stability | All-mode nonnegative linear ideal energy, with a strictly positive bound for nonzero interface displacement. The perturbations may vary between cells. The wall is perfectly conducting throughout the pulse. |
| C4, existence | Exact distributional static force balance with a piecewise smooth magnetic field, positive uniform core pressure and a current sheet. Two nested embedded magnetic tori are proved. A smooth finite-pressure profile or a volume-filling smooth foliation is a stronger requirement. |
| C5, thermal performance | No realized D–T burn interval has been established. Temperature and density, wall conditions, fueling, alpha deposition, radiation and available heating must fit the same physical realization. |

In particular one cannot lower the device current independently of the pressure and physical radius along this branch. The imposed pressure jump and the meridional period give the exact relation

\[
32\pi^2 a^2 (p_{\rm core}-p_{\rm edge})=\mu_0 I_{\rm sheet}^2 .
\]

Here \(a\) is the design's reference radius, held fixed in specifying its pressure and periods; the interface is subsequently displaced in the exact solution. A pressure floor \(p_{\min}\) and a current ceiling \(I_{\max}\) exclude the branch if \(32\pi^2a^2 p_{\min}>\mu_0 I_{\max}^2\), with \(p_{\min}\) a lower bound on the *pressure difference*. A distinct configuration could carry pressure through a different current distribution. [Lean operating and instability tests](../../../PlasmaLean/Theory/Stability/ConductingWallKink.lean)

## Finite pulses and the operating point

**A conditional current exclusion.** At \(10\) keV and \(n_e=10^{20}\,\mathrm{m}^{-3}\), an equimolar, impurity-free common-temperature D–T plasma has pressure \(320.4\) kPa. With a vacuum exterior, \(a=1\) m requires \(8.97\) MA for this family. A predeclared 4 MA device ceiling would exclude it at this radius, regardless of how small the wall corrugation is or how short the burn is. The 4 MA is an illustrative design comparison. Direct full-orbit estimates also give prompt alpha and thermal-triton losses for particular birth distributions, gap widths and fields. These count initial hits at an absorbing material boundary. [SI operating window and comparisons](thermal-window.md)

**A bounded fraction over ten deflection times.** For an initially uniform whole-core Maxwellian, kill particles at their first exit from the free interface. With length \(a\), one-dimensional thermal speed \(\sigma_T\), and thermal deflection rate \(\nu_T\), take \(T\sigma_T/a=100\), \(\nu_Ta/\sigma_T=0.1\), and \(|\Omega_i|a/\sigma_T\ge10^4\). The upper bounds on both the number and the initial kinetic energy lost are below 4.1% on the stable shaped branch for sufficiently small wall amplitude. The example covers elastic angular diffusion at constant rate or a heavy-scatterer deflection rate proportional to \(v^{-3}\). The conservative estimate charges the entire birth collar as lost. Separate estimates cover velocity diffusion in a fixed thermal bath. The branch's physical ion and electron collision rates and pulse budgets still need to be reconciled at a common operating point. Lean checks the perpendicular generator cancellation, the pathwise crossing argument and the final event-measure bound. [Stochastic barrier and dimensions](collisional-barriers.md) · [CollisionalBarrier.lean](../../../PlasmaLean/Theory/Kinetic/CollisionalBarrier.lean)

**Collisionless finite-bounce comparison.** Regular longitudinal mirror wells survive transmission through the thin shell. On the same equilibrium a fixed family of launch conditions has Maxwellian mass at least \(c\sqrt{\epsilon}\) and makes \(k\) true mirror cycles with controlled excursion when \(k(\rho_{\rm th}/\ell)\sqrt{\epsilon}\le c'\), in the static Littlejohn model. This is a population lower bound and a bounce clock. It supplies neither a heat flux nor the persistence of the original three-dimensional all-time well. [Regular mirrors on the stable core](stable-core-wells.md)

**Minimum burn duration.** In the uniform quasineutral D–T model, assume the startup account includes at least the stored thermal energy and allow any nonnegative sustaining power. At 10 keV, pressure at most \(320.4353268\) kPa and absorbed gain ten, the pulse must last more than 5.94 s. For the 1 m close-wall branch with a 4 MA total current cap, lowering the density to meet the cap gives a stricter minimum of 29.91 s. Both results use a supplied empirical Bosch–Hale reactivity ceiling and are necessary conditions. [Calculation and exact operating assumptions](operating-gain.md) · [Lean gain theorems](../../../PlasmaLean/Design/ShapedWallPulse.lean)

**An exact kinetic interpretation of the sheet fails.** Ordinary particles in finite electromagnetic fields cross a magnetic surface when their velocities have a normal component. The normal transport jump law equates the inner and outer normal kinetic pressure, so a true vacuum cannot meet an exact positive isotropic pressure trace on a freely traversable internal surface. This excludes a literal classical kinetic realization of the discontinuous branch on any positive time interval under the stated regularity and source assumptions. The ideal-MHD sheet can represent a layer, but that use requires a thickness, consistent current carriers, field error and loss estimates. At a material surface the corresponding one-way energy bound for passive reflection is \(p_{nn}^{3/2}/(4\sqrt{\rho})\), with \(p_{nn}\) the particle normal pressure and \(\rho\) an upper bound on the mass density of its trace. [Internal-interface proof](kinetic-interface.md) · [Material-wall proof](wall-momentum.md) · [Lean trace bounds](../../../PlasmaLean/Theory/Kinetic/WallMomentum.lean)

**A smooth kinetic replacement in a slab.** Two positive populations depending on conserved tangential canonical momenta yield an exact stationary neutral Vlasov–Maxwell layer with the prescribed inner and outer magnetic *vectors* and bulk pressure. One population sets the pressure drop and the other sets the change of direction. The equilibrium has a dilute exterior tail. An absorbing edge in its fixed fields has explicit finite-time number and energy flux bounds. The construction uses two translation symmetries, and its transfer to the toroidal wall and its material evolution remain open. [Smooth kinetic layer and flux formulas](kinetic-shear-layer.md)

**Finite wall conductivity.** In the straight reference the external perturbation can grow if the wall admits magnetic flux on the time scale of the pulse. For an illustrative 0.50 mm passive conducting sheet the calculated growth time is 16.7 ms per e-fold. A specified growing-mode seed of 1 μm reaches 0.10 mm at about 0.0767 s. That model and seed cannot meet both the displacement limit and the 5.94 s minimum for absorbed gain ten. The proof of a transparent-wall negative energy on a bent device uses explicit assumptions on the exterior. The timing is a cylinder calculation. [Wall circuit, energy principle and pulse comparison](resistive-wall.md)

## What fails and why

* **The two original N-456 magnetic surfaces as pressure steps.** In the three original subregions, even arbitrary vacuum periods and independent sheet currents cannot generate a nonzero pressure jump. Two exact interval determinants exclude all proposed pressure-matching coefficients. [Proof and replay](fixed-shell-rank.md)
* **A moving interface with equal axial guide fields.** It produces a genuine weak equilibrium, but a full-device external kink gives negative energy. At reference radii \(a=3/4,b=1\), the normalized trial has energy at most \(-7/32\) at its optimal continuous axial wave number. The negative sign persists for periodic wave numbers nearby and for sufficiently small bending and shaping. This is a geometric exclusion for that branch. [Energy calculation](stability-new-branch.md)
* **An exactly neutralized pair of sheets centered on the axis.** The straight cylinder can have nonnegative energy at every wave number. Under the stated centered continuation hypotheses the bend produces a transverse force proportional to an integrated pressure excess plus a positive magnetic term. The N-456 wall lacks the compensating mode at this order. [Neutralized pair and force calculation](neutralized-sheets.md)
* **Preserving the entire original vacuum line field.** An exact smooth equilibrium \(B=aH\) on this domain has constant pressure. Thin smooth transition layers can satisfy force balance approximately with zero net toroidal current. A moving Diophantine interface with a changed longitudinal period also gives a first-order pressure jump at zero meridional current. [Bulk pressure and current](pressure-continuation.md) · [Moving-interface variation](linear-moving-interface.md)
* **Using a spatially uniform Maxwellian at a material wall.** A specular-wall elastic model admits an exact collisional equilibrium, but its one-way incident heat flux is large even when net heat flux is zero. A cool absorbing edge and fuel consumption change the solution. [Kinetic and material-wall audit](kinetic-audit.md)

The starting design and the search for pressure obstructions came from the user's proposed shaped-wall, Hodge and obstruction program. The close-wall parameters and cylinder gap come from the supplied complex-geometry continuation. The new steps are the fixed-wall perturbation, long-wave energy comparison, matching of the winding surfaces and the candidate-specific exclusions. The [wall and virial audit](wall-audit.md) and the [uniform-pressure stability calculation](stability.md) distinguish a material boundary carrying stress from a free plasma edge. Published stepped-pressure existence results use different boundary inputs. [Enciso, Luque and Peralta-Salas](https://ems.press/journals/jems/articles/13816001)

[Follow-up N-223](../../theory/shaped-wall-operating-exclusion.md) checks the winding at the SI reference pressure, derives a weak growing mode on the shaped torus with a finite conducting wall and continues the kinetic layer to a filled straight cylinder.

[Follow-up N-224](../../theory/current-neutral-shaped-wall.md) constructs the eccentric pair, checks both prescribed twists on relocated collars, studies all ideal Bloch sectors and bounds the pressure that a thin intervening layer can support.

[N-225](../../theory/sharp-sheets-finite-pulse.md). At 5 T the ideal construction balances a 320.4 kPa core. Ordinary plasma currents cannot maintain its exact sheet field over any positive pulse, even on average. Lean checks the same-equilibrium exclusion under the localized Maxwell law.

[N-226](../../theory/nominal-winding-and-wall-incidence.md). The two prescribed transforms survive on the actual eccentric ideal state at 320.4 kPa. At the reference density and temperature, a globally isotropic energy-only distribution exposes every wall point to more than 65 GW/m² of incident kinetic power.

[N-227](../../theory/smooth-kinetic-shaped-pulse.md). A sufficiently dilute smooth plasma avoids the wall over a duration fixed in advance. A model with actual D–T reactions gives positive finite yield. Lean checks the necessary density-duration product for a prescribed absorbed gain.

[N-228](../../theory/shaped-wall-stress-obstruction.md). The smooth pulse's launch field admits no hot, static ideal-MHD equilibrium for any nonnegative scalar pressure profile. Matching the vacuum force on the wall also bounds the allowable mean pressure for arbitrary interior fields.

[N-229](../../theory/shaped-wall-size-bound.md). The N-456 wall requires at least 1,013,916,310 repeats for its radius to stay nonnegative. At one metre reference minor radius, a 1% hot fraction at the nominal density and temperature stores over 96.1 TJ.

[N-230](../../theory/fixed-field-thermal-profiles.md). A static equilibrium on the literal harmonic field has uniform pressure. A quasineutral D–T energy-only distribution has uniform species temperatures. The 10 keV / 100 eV profile needs at least 98% endpoint charge imbalance under common pressure in this closure.

[N-231](../../theory/shaped-wall-orbit-momentum.md). A positive vacuum well excludes every full-particle affine momentum integral. At 5 T a suitable member of the prescribed wall family retains over 95% of thermal particles and initial kinetic energy for 16 s in a collisionless guide-field comparison.

[N-232](../../theory/shaped-wall-hot-cold-pulse.md). A reflecting collisionless weak solution retains regional inventories and thermal energies at nominal density to any prescribed bulk accuracy over a fixed pulse. The smooth launch has a 100-to-1 temperature contrast and over 5.25 TW/m² of incident hot-electron power at the wall.

[N-233](../../theory/shaped-wall-material-edge.md). A passive quasineutral D–T material trace carrying 320 kPa delivers at least 51.2 MW/m² of one-way kinetic power under the semiclassical electron occupation bound. A 10 MW/m² incident cap allows less than 34% of that normal particle stress.

[N-234](../../theory/shaped-wall-magnetic-layer.md). Smooth rescaling along the original vacuum guide cannot carry a pressure gradient. A direction-changing collar on the prescribed wall preserves the protected interior, supports a nominal pressure profile with a small local force residual, and exactly satisfies every affine force and torque test.

[N-235](../../theory/shaped-wall-pressure-levels.md). The two-parameter pressure layer passes every affine test but fails static scalar equilibrium for all sufficiently small positive shaping amplitudes. Its guide crosses the inner parallel pressure surface. The Fourier response gives a different first-order shape for a magnetic matching surface.

[N-236](../../theory/shaped-wall-invariant-sheet.md). A supported winding closes a zero-net-current pressure sheet on the original vessel for a positive-measure set of small pressures at fixed guide strength. A vacuum annulus extending directly to the wall has a certified pressure mismatch on either marked torus.

[N-237](../../theory/shaped-wall-sheet-instability.md). Every sufficiently small positive pressure jump on either marked torus with the original harmonic core and zero net toroidal current admits a negative ideal-energy displacement in the passive free-interface model. This rules out C3 for the N-236 sheet at weak shaping.

[N-238](../../theory/shaped-wall-tilted-sheet.md). Every sufficiently small prescribed pressure on the outer marked surface admits a small toroidal current and a close passive perfect conductor giving nonnegative ideal energy. A same-field 16 s collisionless launch retains over 95.37% of initial thermal energy for each species in the stated four-metre reference experiment.

[N-239](../../theory/shaped-wall-finite-conductivity-pulse.md). A smooth nonreacting edge can persist for a fixed pulse after dilation. A finite-conductivity liner has an all-time-within-pulse displacement bound. At 5 T and 16 s, full-startup thermal D–T net export requires more than 46.79265 kPa at the modeled efficiency product of 0.20.

[N-240](../../theory/shaped-wall-pulse-window.md). At a four-metre reference length the full-core 16 s startup exceeds 24.35 PJ for common species temperatures and 0.6125 PJ for the broader thermal model. A Diophantine trace yields an explicit sufficient liner-gap formula in terms of device constants.

[N-241](../../theory/shaped-wall-drive-and-edge.md). Adjustable guide drive permits a stable sharp sheet at any prescribed dimensional pressure and positive current allowance. Six quadratic frequencies give a full-clock divisor. Smooth warm carriers face a static vacuum-edge obstruction.

[N-242](../../theory/shaped-wall-reacting-core.md). A smooth dilated core at fixed density burns 3% of narrow-shell D–T fuel before 16 s or 4% of broad thermal fuel before 20,000 s. Retained ash raises charged pressure by over 372 kPa at 3% burn. The model quantifies delayed neutron collection and conditional cycle gain.

[N-243](../../theory/shaped-wall-ash-exhaust.md). With the stated retained energy per reaction and final energy distribution, a net-electric cycle needs over 45% pressure-volume headroom without export. Even expansion inside a liner at 20% of minor radius cannot absorb it at the starting mean pressure.

[N-244](../../theory/shaped-wall-burn-pressure.md). With a one-percent liner gap and 95% of the marked volume participating, both fuel preparations require energy export at their burn milestones to hold the initial mean pressure. The result allows arbitrarily energetic final particles.

[N-245](../../theory/shaped-wall-neutron-decay.md). For the specified 16-second construction, free-neutron decay caps expected intact-neutron collection at 9.75 MeV per deep birth. The example cycle requires 11.4 MeV. More collection time cannot close the gap.

[N-246](../../theory/shaped-wall-finite-pulse-virial.md). A flux-matched harmonic vacuum field and the energy-momentum balances give a lower bound on the measured wall-force moment during a hot pulse. The transient correction falls with the inverse square of duration.

[N-247](../../theory/shaped-wall-neutron-escape-area.md). At 95% participation the protected 16-second burn delivers less than 3.9 MeV of intact-neutron energy per deep birth, even to an ideal absorber at the hot boundary. At 98.5%, intact neutrons alone cannot repay full startup under the stated efficiencies.

[N-248](../../theory/shaped-wall-marked-shell-rigidity.md). Any fixed finite stack of eligible original guide tori with limiting radii from 15/32 to 17/32 has zero free pressure jumps for sufficiently weak shaping in current-free bulk regions.

[N-249](../../theory/shaped-wall-collisional-current.md). The electron-ion relative velocity imposes an entropy-production floor proportional to squared conduction current under an explicit pair-moment bound. A finite pulse with prescribed current and entropy allowance requires a minimum carrier area.

[N-250](../../theory/shaped-wall-pressure-leaf-hodge.md). Smooth pressure depending only on signed distance near either marked torus requires a magnetic change exceeding four times the guide scale times the shaping amplitude. Warped pressure surfaces have a necessary angular spacing.

[N-251](../../theory/shaped-wall-warped-pressure-jet.md). Varying the normal spacing preserves the original field on either marked torus and solves scalar pressure balance to every transverse order there. Every nearby constructed leaf has zero meridional circulation and nonzero rotational transform.

[N-252](../../theory/shaped-wall-poloidal-current.md). A smooth regular toroidal pressure layer with zero meridional current and a monotone pressure drop must change its longitudinal magnetic circulation. At the specified shaped-wall size, 320 kPa of drop and a 5 T ceiling require over 1.60 quadrillion amperes of signed poloidal current across a full toroidal ribbon.

[N-253](../../theory/shaped-wall-transverse-virial.md). At 320 kPa, retaining the original cut flux inside the outer marked torus forces the peak field above 5.057 T, allowing internal free sheets and arbitrary enclosed current. The nominal single free sheet separately requires over 5.079 T.

[N-254](../../theory/shaped-wall-axisymmetric-and-braided-seeds.md). Axisymmetric fields with dense torus orbits, the cited small-braid family, and the explicit sheared family each carry a nonzero meridional circulation on the relevant surfaces. They cannot reproduce the specified zero-current guide trace there.

[N-255](../../theory/shaped-wall-neutron-daughter-pulse.md). In the collisionless narrow-fuel model, at least 0.495% of deep neutrons decay before the first 3% burn and each decay deposits over 11.84 MeV into charged daughters at birth. With at most 0.0064 other events per initial pair the specified prompt cycle misses startup.

[N-256](../../theory/shaped-wall-collisional-thermal-burn.md). A homogeneous 15 keV thermal-bath model at the specified density burns 4% of each fuel before five seconds while both fuels stay above 10 keV. At 99% protected volume, an intact-neutron-only cycle through that crossing returns less than 83 keV against at least 90 keV of startup.

[N-257](../../theory/shaped-wall-closed-collisional-burn.md). With no external fuel heat, independent self-collisions in D and T give a four-percent passage between 2.49 and 10.87 seconds. Both ion pressure temperatures stay above 10.06 keV through the crossing.

[N-258](../../theory/shaped-wall-coupled-collisional-burn.md). A homogeneous closed four-species collision model at 15 keV initial temperature reaches four-percent burn before 6.2 seconds. With zero mean CM emission direction per incident pair, the gate exceeds 1.04 MPa even while the ash exchanges energy with the fuels and electrons.

[N-259](../../theory/shaped-wall-any-horizon-neutron-budget.md). At nominal density and at least 99.73% protected fuel, intact neutrons cannot repay full 15 keV startup for any burn duration or fraction. At 99.9% protection a density increase sufficient for break-even violates a 5.05 T ceiling in the stated unforced, flux-preserving static vessel.

[N-260](../../theory/shaped-wall-cross-section-flux.md). At 320 kPa a 5.05 T cap fails on the weakly shaped vessel if the original whole-vessel flux and longitudinal drive are retained and the gap outside the outer mark is vacuum. A powered gap at the four-metre scale would have to carry over 3.9 × 10¹³ A through one full ribbon.

[N-261](../../theory/shaped-wall-radiative-pulse.md). The homogeneous 15 keV mixture reaches four-percent burn before 6.2 seconds even at twice the specified electron–ion radiation rate. With nominal cooling the charged pressure exceeds 884 kPa at the crossing. The soft-photon first-scattering estimate requires a measured electron column.

[N-262](../../theory/shaped-wall-coil-scale.md). At major radius up to 100 km, over half of each thermal fuel species reaches the wall within 4 ns under the stated Lorentz-field bounds. At a 10 m major radius, the entire nominal unreplenished fuel releases under 13 µJ even at full burn. At a four-metre minor scale, the required bore field stores over 3.44 EJ.

[N-263](../../theory/shaped-wall-sheath-traction.md). A passive wall under 10 MW/m² carries less than 350 Pa of kinetic traction with the specified hot incident phase density. The final 10 ms of the closed four-percent burn force a peak above 5.05 T if at least 21% of the vessel follows the homogeneous history and the stated flux, force and endpoint budgets hold.

[N-264](../../theory/shaped-wall-magnet-cycle-budget.md). Even full energy recovery from the hot stock and primary products at the stated efficiencies requires at least 31 fresh four-percent burns on the original outer marked core to repay one completely unrecovered magnetic charge. An already energized persistent field has a separately measured cycle debit.

[N-265](../../theory/shaped-wall-electrostatic-sheath.md). In the explicit weak-shaping range and at major radii up to 350 km, a grounded electrostatic sheath stays below 0.40 MV/m for 2.4 ps. With field strength up to 5.2 T, over 97% of each nominal hot species reaches the wall.

[N-266](../../theory/shaped-wall-compact-wall-load.md). At a major radius up to 100 km the specified pressure and flux history lasts less than 35 µs if the wall removes at least 1% of incident rest mass and 1% of incident kinetic energy, under the stated stock and source bounds.

[N-267](../../theory/shaped-wall-compact-fuel-gain.md). At 10 m major radius, 99.5% permanent first-hit capture under the tested interruption and field bounds excludes all-duration net gain. On the same guide an ideal specular charged wall, neutron calorimeter and small net auxiliary draw permit positive continuum-model output with a hot edge.

[N-268](../../theory/shaped-wall-maxwell-first-contact.md). On the at-most-10-nm minor scale, electromagnetic energy of at most 100 keV per initially loaded pair above the harmonic guide implies that over 90% of D and T and over 83% of electrons reach the wall on their first collisionless flights. Avoiding half the fuel contacts costs over 4.3 MeV per loaded pair.

[N-269](../../theory/shaped-wall-reactive-wall-stability.md). On the original rigid wall, the linear density-responsive fluid has perturbation-energy amplification below 11 through the first 4% burn at nominal radiation and below 17 through double radiation. The response law is specified independently of the kinetic base state.

[N-270](../../theory/shaped-wall-electron-accommodation.md). A wall fed by the homogeneous radiating electron trace sees over 5.62 TW/m² of incident electron power. At a 10 m major radius, the full-stock budget requires the product of hot-trace participation and net energy accommodation to be below three parts in 10¹⁴.

[N-271](../../theory/shaped-wall-quantum-launch.md). At a 10 m major radius in the high-repeat branch, a hard nominal density cap excludes every closed-fuel reaction. A mean cap bounds the chance of even one below 0.081%. In the specified whole-space quantum model the nominal launch energy cannot localize 82.11% of the electron ensemble.

[N-272](../../theory/shaped-wall-maxwell-fuel-exclusion.md). For reference minor length up to 0.5 nm, the stated Maxwell energy, first-hit capture, interruption and efficiency bounds exclude positive electricity at every duration, even crediting all tritium decay. A 7 km member contains 273,000 to 274,000 nominal pairs at full density and misses break-even by over 63.74 keV per pair.

[N-273](../../theory/shaped-wall-passive-maxwell-burn.md). On a passive, fixed-flux high-repeat wall, the startup plasma and the limited early reactions bound the Maxwell field energy available to steer fuel. At a reference minor length up to 0.2 nm, even 99% permanent capture excludes gain at every duration under the specified launch, interruption and conversion bounds.

[N-274](../../theory/shaped-wall-pressure-energy-rigidity.md). At fixed magnetic cut flux, total energy and integrated dilation work, the monatomic static state has the original harmonic field and constant pressure. A 320 kPa contrast on the specified bore regions requires more than 15.7 mT RMS field departure under the stated guide-strength bound.

[N-275](../../theory/shaped-wall-causal-burn.md). At sufficiently large dilation, a nonradiating kinetic model has a 15 keV hot core and a 0.1 keV dilute material edge over a four-percent local burn shorter than 6.2 s. Whole-load absorbed gain exceeds 5.59 and charged wall incidence is below 73 kW/m². The continuation scale remains unevaluated.

[N-276](../../theory/shaped-wall-local-energy-escape.md). At the minimum causal scale of the dilute cold-edge example, the earliest signal from newly released fuel energy reaches the wall after 33.28 s, beyond the burn gate. Recovery at later times depends on energy transport, collection and the cumulative cost of waiting.

[N-277](../../theory/shaped-wall-juttner-temperature.md). For a massive species that maintains an exact local drifting Jüttner law with a velocity-affine normalized source, a 10 keV point assigns at most 1% harmonic measure to gas-boundary temperatures at or below 100 eV. A four-momentum diagnostic measures departures from this closure.

[N-278](../../theory/shaped-wall-isotropic-charge.md). On a connected neutral filled conducting vessel, charged populations with laboratory-isotropic spectra and momentum-even sources throughout an interval must have spatially uniform spectra under the stated trace and regularity hypotheses. A strictly colder edge excludes finite-pulse performance at every size in this class.

[N-279](../../theory/shaped-wall-isobaric-causal-burn.md). The dense cold-edge model starts at 480.65 kPa in a stable ideal-MHD equilibrium and has whole-load absorbed gain above 3.249 over its four-percent core burn. The wall receives 817–818 GW/m² of one-way charged power and the gate violates static equilibrium even with arbitrary magnetic response in the transition.

[N-280](../../theory/shaped-wall-ignition-force-balance.md). The pressure-matched radial launch loses static scalar force balance immediately for every smooth initial electric drive. Its core pressure rises faster than 140,750 Pa/s. With fixed wall traction even a nonradial mixture of the same spectra fails if its pure hot region exceeds 37/317 of the vessel.

[N-281](../../theory/shaped-wall-electric-work-spectrum.md). For a persistently isotropic species with an even source, finite electric work cannot turn the hot tritium tail into an empty edge. An explicitly charged stationary two-temperature mixture nevertheless has pressure temperatures of 11.2625 and 0.06495 keV at its two ends.

[N-282](../../theory/shaped-wall-even-fuel-transport.md). For every positive prefix of the model burn, some tritium crosses the initial outer edge of its support. The protected core still has zero signed flux. Sustained directional symmetry throughout the transition is incompatible with the hot tail and tritium-free cold gas under the stated source law.

[N-283](../../theory/shaped-wall-finite-fuel-leakage.md). In the hot-core model a sufficiently large admissible dilation with minor reference length at least 5.7 × 10¹¹ m bounds the cumulative net outward tritium at its initial support edge below 1% of the loaded stock at every prefix through the four-percent core burn. Tighter positive allowances can be achieved by dilation.

[N-284](../../theory/shaped-wall-slow-profile-transport.md). Under the large-dilation kinetic continuation estimate, signed D, T and electron number and kinetic-energy flux densities in the transition are bounded by a constant divided by minor length. Over the finite pulse the cumulative flux divided by an extensive reference stock decays as the inverse square of dilation for a bounded-area family of scaled surfaces.

[N-285](../../theory/shaped-wall-protected-pulse-performance.md). The dilute-edge kinetic construction meets a fixed 1.5-second operating point with absorbed gain at least 1.69 and gross charged wall incidence below 546 W/m². Lean proves the finite-pulse predicate from the physical moment inputs. Smooth kinetic continuation still requires an unevaluated large dilation.

[N-286](../../theory/shaped-wall-isobaric-heat-control.md). Bounded cooling per existing alpha cannot regulate the initially ash-free ignition. An alternative fluid model maintains uniform pressure by transferring energy and momentum to a neutral receiver at each reaction. Its dense wall still exceeds the incidence limit.

[N-287](../../theory/shaped-wall-isolated-guide-stress.md). In a horizon-free Einstein initial-data realization with an untrapped enclosing boundary, the dense cold collar has proper width below 4.0 × 10¹⁵ m and the common hot band below 4.4 × 10¹⁶ m. A separate flat-space guide calculation counts the stresses of an isolated installation.

[N-288](../../theory/shaped-wall-burn-equilibrium-distance.md). Throughout the fixed 1.5-second pulse a static equilibrium fitting both pressure measurements within 10 kPa needs a field more than 27 mT RMS from the actual field, under the guide and response bounds. At the four-percent core crossing the gaps exceed 36 mT for the dense edge and 69 mT for the dilute edge.

[N-289](../../theory/shaped-wall-charged-edge-incidence.md). With persistent lab-frame isotropy for the mobile charges, momentum-even sources and a connected conducting wall, at least one hot charge sign reaches the wall with gross incidence above 28.6 GW/m² under the stated density and temperature floors. The test permits arbitrary net charge and finite momentum support.

[N-290](../../theory/shaped-wall-fermion-wall-pressure.md). For a locally neutral, specular D/T/e/helium wall trace obeying semiclassical electron occupation, at least 430 kPa normal and at most 481 kPa scalar kinetic pressure require over 100 MW/m² gross charged incidence. The bound allows different ion and electron temperatures and arbitrary angular distributions.

[N-291](../../theory/shaped-wall-mean-burn-stress.md). The measured finite-pulse pressure contrast requires over 522 mT RMS magnetic fluctuations if the mean field stays within 1 mT of the guide and only magnetic stress supplies the balance. When both field variations stay below 1 mT, over 109 kPa of averaged work is missing from that balance.

[N-292](../../theory/shaped-wall-harmonic-pulse-wall-exclusion.md). The fixed harmonic field cannot supply both scalar-MHD equilibrium and the declared operating point in a filled vessel with the specified locally neutral, passive kinetic wall trace. The operating pressure forces at least 100.45 MW/m² of gross wall incidence against a 600 W/m² cap, even with anisotropic spectra.

[N-293](../../theory/shaped-wall-wall-pressure-field-budget.md). A 600 W/m² gross incidence cap limits the weighted mean wall pressure to less than 18.5 Pa in the stated wall model. A static field supporting the operating core must change by more than 19.17 mT in the bore or increase the wall RMS strength by more than 19.17 mT, with no transition pressure measurement.

[N-294](../../theory/shaped-wall-axisymmetric-core-matching.md). The Fourier wall excludes a nonzero laboratory-axisymmetric vacuum exterior in the stated weak-shaping range. A localized smooth equilibrium attains arbitrary positive pressure contrast, but its field vanishes on the plateaus and its hot volume fails the operating pressure and wall tests.

[N-295](../../theory/shaped-wall-resonant-pressure-current.md). On either irrational marked torus a pressure gradient forces parallel current. Its mean-zero profile approaches a cosine as shaping weakens. Rational surfaces impose a distinct orbit-average condition whose failure on a dense set is open.

[N-296](../../theory/shaped-wall-gyrotropic-pressure-support.md). The planar Vlasov moment equations bound the departure from gyrotropy needed to reach a vacuum edge. A sheared positive scalar-pressure solution uses a populated exterior. In a curved layer of buffered radius ratio at most 1.0081 with fixed endpoint tractions, the modeled burn needs over 372 kPa while the 5.2 T magnetic fields can supply less than 350.5 kPa.

[N-297](../../theory/shaped-wall-reactive-field-slew.md). The homogeneous hot model exceeds 637 kPa at 1.5 s. Fitting the pressure change requires over 7.4 mT of magnetic motion even when the field already carries current at ignition. Two endpoint fields with the specified spatial derivative limits require more than 172 kV/m of time-mean RMS electric field at the geometric scale.

[N-298](../../theory/shaped-wall-harmonic-launch-response.md). For the prescribed dilute launch, a smooth self-consistent evolution has a nonzero fourth time derivative in one whole-field measurement. The harmonic field departs on arbitrarily short intervals at every finite dilation.

[N-299](../../theory/shaped-wall-dilute-launch-pressure.md). The fixed hot core and dilute edge exclude static scalar-pressure balance on the prescribed harmonic field at ignition. Every constant pressure has peak error of at least 240.326 kPa, independently of device size or wall physics.

[N-300](../../theory/shaped-wall-concentric-pressure-band.md). At ignition the prescribed pressure varies across concentric circular tori. Surface Hodge theory and three normal-force readings exclude every smooth scalar-MHD equilibrium on this preparation, including fields with arbitrary currents. A warped axisymmetric flux solves the local equilibrium equation.

[N-301](../../theory/shaped-wall-warped-pressure-profile.md). On the polynomial warped tori, every regular scalar-pressure equilibrium has affine pressure in the flux label. At the dilute operating contrast a transition between the two prescribed levels would need more than 3.06 T poloidal field.

[N-302](../../theory/shaped-wall-marked-pressure-collar.md). A bounded-domain construction yields a continuous weak pressure equilibrium on the entire vessel with both original magnetic traces, conditional on the described chamber extension. Constancy of total pressure on its boundaries forces equipartition of integrated magnetic energy.

[N-303](../../theory/shaped-wall-isobaric-pressure-response.md). Variable initial pressure on a complete circular band rules out smooth equilibrium at ignition. If initial pressure is constant and its production varies radially, independently chosen smooth static fields at times approaching ignition require unbounded magnetic energy under the stated regularity.

[N-304](../../theory/shaped-wall-chamber-flux-energy.md). At 4.999 T retained flux, filling the vessel with constant-total-pressure chambers costs more than 14.91 MJ per cubic metre. A 1.5-second closed pulse with 12 MJ/m³ available initially and the stated reaction ceiling supplies at most 14.529 MJ/m³.

[N-305](../../theory/shaped-wall-dirichlet-pressure-pedestal.md). A smooth equilibrium inside the circular bore realizes the actual hot and dilute pressure plateaus, 5 T on its axis and less than 5.12 T throughout, at sufficiently small curvature. Its cold collar is current free. The two prescribed transforms and the vessel boundary still need matching.

[N-306](../../theory/shaped-wall-axisymmetric-sheet-trace.md). On a smooth torus of revolution a smooth closed magnetic trace with axisymmetric strength inherits rotational symmetry. The original wall excludes its nonzero axisymmetric vacuum continuation under the stated packet tests. A positive free pressure jump cannot match a zero-pressure vacuum by this route.

[N-307](../../theory/shaped-wall-finite-transform-ordering.md). For the specified smooth pedestal on the radius-0.90 bore, elliptic comparison and horizontal force balance bound the poloidal field from below. In the checked regular mark bands at the original repeat floor the lifted winding exceeds 130,000, outside both prescribed values.

[N-308](../../theory/shaped-wall-shielded-pulse-equilibrium.md). In the protected pulse an interior cut still has its cold vacuum-reference traction. Throughout the 1.5-second gate a static fit to the measured hot pressure would require over 546 kPa of additional horizontal traction moment per unit enclosed volume. This permits arbitrary finite-energy fields and balanced internal sheets.

[N-309](../../theory/shaped-wall-cold-mantle-current.md). For an initially neutral cold mantle with zero initial electric field and isotropic charge-weighted second velocity moment, the prescribed relaxation makes a nonzero force-free current incompatible with a magnetic field fixed on any positive interval, under the stated conducting boundary conditions.

[N-310](../../theory/shaped-wall-cold-quadrupole-carriers.md). In a flat periodic 5 T helix, a smooth deuteron and electron preparation cancels the initial current derivative while preserving its total pressure tensor. A signed component of the magnetic field departs at fourth order.

[N-311](../../theory/shaped-wall-cold-current-residence.md). In the periodic cold 5 T benchmark, static field maintenance with zero electric field ends before 50.4 ps for arbitrary angular spectra at the measured energy. The pressure-isotropic launch gives 25.2 ps. A separate tensor test retains the current, geometry and boundary fluxes of a curved mantle.

[N-312](../../theory/shaped-wall-mantle-onset.md). Outside the pressure core, closing the shaped wall with a normalized magnetic change of order ε requires a parallel-current factor bounded away from zero. The estimate allows smooth thin layers and fields that break cell symmetry.

[N-313](../../theory/shaped-wall-helical-pressure-matching.md). One retained signed winding fixes the vacuum exterior up to field strength. Any single free pressure sheet below this mark has zero pressure jump when its core is also current-free. Adjusting a harmonic period realizes nearby rotations on the same marked torus.

[N-314](../../theory/shaped-wall-marked-pressure-scaling.md). The supported ideal equilibrium admits 480.65 kPa if the guide and liner can vary. A separate smooth modeled pulse preserves both marked rotations through 3% fuel burn before 10.75 s. Its core pressure rise exceeds 553 kPa and violates static equilibrium at the burn gate.

[N-315](../../theory/shaped-wall-marked-normal-crossings.md). Four points on each original torus exclude every axisymmetric candidate field there, for any proposed current and winding. They bound the peak three-dimensional correction at the measured radius, inside the five-tesla pressure core.

[N-316](../../theory/shaped-wall-marked-vacuum-stress.md). If the annulus from the inner mark through the outer mark to the wall is current-free, both geometric marks fix the vacuum field up to strength, even with free winding. Bounded external strength excludes a fixed positive mean pressure excess inside, for arbitrary core currents and cut flux at sufficiently weak shaping.

[N-317](../../theory/shaped-wall-beltrami-marked-core.md). A small constant force-free factor yields a smooth, ideally stable, uniform-pressure state on the original rigid vessel with both rotations on nearby surfaces. A signed normal Fourier component forces both original geometric tori to move.

[N-318](../../theory/shaped-wall-fixed-guide-tilted-sheet.md). With a supported winding and a sufficiently close conducting liner, an ideal equilibrium preserves both original tori at 5 T guide normalization and 480.65 kPa. The field in the plasma and neighboring vacuum stays below 5.12 T. The standoff and allowable shaping are existential.

[N-319](../../theory/finite-pulse-magnetic-well-transitions.md). A finite pulse can tolerate radial drift and changes of magnetic well. Correcting the action by one offset per well gives a first-hit bound. Cycle sums determine the smallest uniform transition discrepancy in a finite table.

[N-320](../../theory/shaped-wall-hot-core-thermal-retention.md). At 5 T guide normalization and 480.65 kPa, fewer than 0.96% of tritons and 0.066% of electrons first exit the core in 16 s in the collisionless prescribed-field experiment, including the high-energy tails of their 15 keV spectra.

[N-321](../../theory/shaped-wall-hot-core-scattering.md). At one isotropic direction reset per second, fewer than 1.97% of tritons first exit the 5 T core in 1.5 s. Continuous angular diffusion at the same first-moment relaxation rate gives a 2.72% bound. These are prescribed-field elastic-scattering tests.

[N-322](../../theory/shaped-wall-thermal-sheet-first-contact.md). A 15 keV hot triton trace cannot maintain an exact sharp vacuum edge under bounded collisionless forces, even with singular sheet carriers. On a stable close-liner selection, first triton arrivals in one nanosecond exclude a 190 MW/m² gross incidence ceiling.

[N-323](../../theory/shaped-wall-juttner-pedestal.md). An exact neutral planar kinetic equilibrium matches the two field traces of the operating branch as asymptotes. A specular wall 41 cm beyond half pressure receives less than 15 W/m² from the full thermal spectra of deuterons, tritons and electrons.

[N-324](../../theory/shaped-wall-thermal-tail-access.md). An isotropic hot triton population on any positive-volume interior subset reaches the enclosing vacuum with positive mass within 14 ns in the prescribed 5.12 T magnetic experiment. The selected high-energy cohort has probability below three times exp(−120000) at 15 keV.

[N-325](../../theory/shaped-wall-liner-current-capacity.md). The fixed wide sheet requires over 8 MA. A 40 μm annular section with nominal charge inventory can carry less than 6.83 MA. At the same density a carrier-only repair needs more than 47 μm even at the causal speed limit.

[N-326](../../theory/shaped-wall-tilted-liner-gap.md). At sufficiently weak shaping every fixed positive minimum gap admits a full-device ideal kink on the nominal wide sheet. If the liner instead comes within 5 μm and its local slope is at most 0.004, the 15 keV launch violates the gross incident-power limit near that point.

[N-327](../../theory/shaped-wall-helical-trial-tilt.md). A low-degree helical displacement excludes the second exterior rotation at every fixed minimum clearance in the weak-shaping limit. The trial changes sign at a third rotation while the nominal compression margin persists.

[N-328](../../theory/shaped-wall-pedestal-edge-temperature.md). The bare thermal pedestal exceeds the 0.1 keV edge ceiling. Adding neutral 1 eV gas and adjusting the hot preparation meets the core density and temperature floors, an edge temperature below 0.0111 keV, and incident power below 15.0012 W/m² in one stationary planar slab.

[N-329](../../theory/shaped-wall-tilt-window.md). At the nominal pressure, a rotation of one over the square root of six admits a 19 mm cylindrical liner gap. A second rotation admits 5 mm. The ideal energy estimates cover all axial periods and meridional harmonics.

[N-330](../../theory/shaped-wall-uniform-tilted-collar.md). At the third tilt, one positive liner clearance independent of sufficiently weak shaping preserves the two marks, 5 T guide, 480.65 kPa pressure and full-device ideal stability. For a full thermal launch under the stated rate and density bounds, no pulse duration gives both literal vacuum and absorbed break-even.

[N-331](../../theory/shaped-wall-finite-gap-triton-dose.md). On the curved 15 keV sharp launch, 195–255 keV tritons exceed 800 W/m² of gross incidence within 9.1 ns across gaps up to 19.05 mm. Shorter pulses cannot repay startup under the stated reaction and inventory bounds. Every pulse duration fails the operating specification.

[N-332](../../theory/shaped-wall-reflected-thermal-pedestal.md). Two canonical momenta and a neutral cold population give an exact planar current layer at the stable branch's end fields. The same slab meets the nominal hot floors, keeps all three edge temperatures below 0.020 keV and limits gross wall incidence to less than 27 W/m².

[N-333](../../theory/shaped-wall-evolving-thermal-pedestal.md). A sufficiently dilated curved pulse reaches absorbed gain 1.69 over 1.5 s. Its thermal current layer fails scalar force balance throughout that same interval, even after time averaging. Retained products independently give more than 34 kPa excess mean pressure at the gate.

[N-334](../../theory/shaped-wall-cylindrical-thermal-pedestal.md). A sufficiently broad cylinder realizes the 5 T axis and both prescribed wall-field components, with edge temperatures below 0.020 keV and gross incidence below 27 W/m². Exact zero enclosed current forces zero rotation on its circular marks.

[N-335](../../theory/shaped-wall-kinetic-momentum-symmetry.md). The two cutoff populations cannot keep their prescribed form on any open patch of the actual curved interface through a collisionless pulse, even with variable weights, directions and offsets. Principal curvature gives a quantitative lower bound on the kinetic residual coefficient.

[N-336](../../theory/shaped-wall-thermal-scalar-stress.md). Two interior cuts of the exact planar D/T/e front differ by more than 100 Pa in scalar normal traction. A divergence-free scalar fit to a specified square prism must change its measured face tractions by more than 100/3 Pa somewhere.

[N-337](../../theory/shaped-wall-affine-thermal-current.md). An exact finite slab meets the magnetic and thermal end conditions, has isotropic pressure and minimizes the ideal potential energy. A 600 W/m² cap forces its width above 46 million m. The filled cylindrical version has an ideal interchange instability.

[N-338](../../theory/shaped-wall-affine-thermal-torus.md). A smooth axisymmetric solid torus has an isotropic hot core, below 0.035 keV at the material wall, less than 491 W/m² incident power and an all-time orbit bound. Every regular meridian encloses plasma current, exceeding 2.24 × 10¹⁴ A at the hot-core boundary.

[N-339](../../theory/shaped-wall-conformal-current.md). The original wall and each original magnetic mark have no nonzero tangent ambient conformal field. A neutral gas on the specular equipotential wall with electrostatic force and at most angular dipoles cannot sustain a dipolar plasma current on any positive interval under the specified source law.

[N-340](../../theory/shaped-wall-finite-first-passage.md). Certified first-exit probabilities can imply thermal-energy and inventory limits at every radius and time. For the stated fuel reserve, a conservative loss-only estimate leaves 0.5% uncompensated first-exit allowance. Returning particles and arrivals allow more first exits at the same net loss.

[N-341](../../theory/shaped-wall-odd-angular-rigidity.md). In the original fixed vacuum guide, a source-free population with isotropic even angular distribution cannot sustain a hot core and cold edge on any open time interval with zero electric field and a specular wall. The proof allows arbitrary odd angular harmonics.

[N-342](../../theory/shaped-wall-thermal-moment-width.md). With the measured nominal hot and cold moments, a stationary planar scalar equilibrium needs more than 1.1 mm even if its particle stress is anisotropic. An exactly gyrotropic layer would have to supply over 32 Pa (T m)² of the wall fourth moment from particles above 2 TeV under the 600 W/m² gross bound.

[N-343](../../theory/shaped-wall-trace-thermal-equilibrium.md). A neutral D/T/e layer connects the full hot and cold relativistic spectra with measured scalar pressure in exact force balance. A finite outer cut has incidence below 1 W/m². The two magnetic end strengths are attained asymptotically with a fixed direction.

[N-344](../../theory/shaped-wall-thermal-trace-arc.md). One finite planar D/T/e equilibrium realizes both prescribed field vectors at its cuts, exact scalar force balance and the hot core floors. Its outer cut stays below 0.002 keV and 0.02 W/m². Its ideal potential energy is minimal for the stated slab displacements.

[N-345](../../theory/shaped-wall-kinetic-wall-impulse.md). On the fixed harmonic guide a 600 W/m² mean wall cap excludes a stationary state even with anisotropic wall stress if the specified hot core has vertical stress at least 0.3% of its scalar pressure. At the stated endpoint pressure and inventory bounds a 1.5 s pulse with an isotropic core requires a minor length above 135.5 km.

[N-346](../../theory/shaped-wall-reacting-trace-arc.md). The closed shaped-wall pulse matches initial core and collar pressures, carries ordinary layer current and reaches an absorbed gain of at least 1.69 in 1.5 s. Loss of thermal fuel forces a negative normalized equilibrium virial after ignition, below −1470 Pa at the gate. Including fast charged products gives the opposite sign there. The launch derivative excludes uninterrupted static equilibrium at any finite size admitting this preparation and its smooth evolution.

[N-347](../../theory/shaped-wall-kinetic-surface-stress.md). The sharp N-330 field needs over 994,000 A/m of surface current. Full kinetic scalar pressure excludes massive singular carriers on any slice. A separate curvature test excludes a time-dependent carrier sheet when the actual bulk normal traction matches the prescribed jump.

[N-348](../../theory/shaped-wall-kinetic-trace-ignition.md). Any angular distribution on an undriven cut with vanishing trace flux and fixed boundary traction has an ignition obstruction under the selected reaction. At the nominal event count the thermal trace debit exceeds 1,550 J/m³ per hot volume. Ordinary signed kinetic-energy flux alone does not determine the trace flux.

[N-349](../../theory/shaped-wall-stationary-stress.md). On sufficiently weak members of the actual shaped family there are positive divergence-free tensors with constant scalar pressure and arbitrarily low normal wall stress. At 480.65 kPa one example has vertical stress below 0.02 Pa throughout the inner 0.60 minor radii.

[N-350](../../theory/shaped-wall-gyrotropic-isobaric-slab.md). A neutral current-free collisionless slab has scalar pressure 480652.9902 Pa, hot core readings and two cold walls below 600 W/m². Rotating the reservoirs onto the actual marked guide gives the same initial readouts. Starting the selected reaction separates the hot and cold pressure derivatives and excludes maintained scalar equilibrium for that loading.

[N-351](../../theory/shaped-wall-gyrotropic-wall-compatibility.md). For the sufficiently weak fixed shaped-wall family, smooth specular evolution with a population gyrotropic in a wall collar at one time forces isotropy of its wall trace. With all charged populations of this form and the stated neutral semiclassical wall law, the original harmonic scalar-pressure branch exceeds the 600 W/m² gross wall limit.

[N-352](../../theory/shaped-wall-gyrotropic-wall-residual.md). On a positive fraction of the original wall the 600 W/m² mean gross cap requires a quantitative departure from gyrotropy in the normal stress or in the kinetic transport derivative. The curvature scale enters explicitly, so a bound on distribution values alone cannot test this condition.

[N-353](../../theory/shaped-wall-minor-radius-force.md). In the reacting N-346 pulse, peak radial stress divergence times minor length exceeds 62.8 kPa for thermal pressure alone. The force after time averaging over 1.5 s still exceeds 29.2 kPa on that scale. Both bounds are independent of the major radius.

[N-354](../../theory/shaped-wall-grazing-gyrotropy.md). On the original harmonic guide, a smooth collisionless trace gyrotropic only at the wall throughout an interval must be isotropic there. The qualifying operating point exceeds 104 MW/m². An endpoint test also excludes certain pulses with gyrotropy only in the time-averaged even distribution.

[N-355](../../theory/shaped-wall-paired-grazing.md). Independent of the local collision rate, gyrotropic material traces of all participating populations through an operating interval force isotropy on a certified patch. With the specified neutral semiclassical wall, its contribution alone places the whole-wall mean gross incidence above 1144 W/m².

[N-356](../../theory/shaped-wall-angular-budget.md). At the qualifying 600 W/m² readout, more than 99.93% of kinetic trace must lie within 3.59 degrees of the tangent plane. Even an isotropic angular subpopulation can supply less than 0.01789% of the total trace pressure. The bounds allow arbitrary angular distributions elsewhere.

[N-357](../../theory/shaped-wall-transverse-wall-population.md). A neutral, smooth stationary test-particle collar on the actual curved wall can have low incident power and vanish near grazing. Its interior current has a nonzero normal derivative at the material, which rules out a self-consistent realization with the prescribed harmonic field.

[N-358](../../theory/shaped-wall-drifting-thermal-wall.md). Wall-tangent species drifts allow less than 18.47 Pa of mean proper thermal pressure at 600 W/m² when each population is isotropic in its own rest frame and the electron gas has one such frame. With material-frame edge thermometry under the stated 100 eV cap, a single isotropic electron rest population also excludes D/T ions with arbitrary angular distributions.

[N-359](../../theory/shaped-wall-collisional-wall-refill.md). In the dense cold D/e preparation, energy-conserving relaxation at one inverse second forces wall incidence above 750 W/m² at 3 ns on sufficiently weak or dilated members under the specified clearance. A separate 0.63 m source measurement tests arbitrary pre-existing angles.

[N-360](../../theory/shaped-wall-ampere-collar-continuation.md). A positive-width stationary Vlasov–Maxwell collar realizes the low-power material distributions with its own magnetic field. At a convex patch the scalar pressure derivative times the minor length exceeds 432587 Pa in magnitude while the wall current vanishes.

[N-361](../../theory/shaped-wall-thermal-wall-mixtures.md). Even with varying electron drift and only ratios of whole-gate pressure and density means, one electron rest frame with a radial distribution requires gross incidence above 920 W/m² at the operating pressure. Ion directions may vary freely under the stated temperature budgets.

[N-362](../../theory/shaped-wall-characteristic-aperture.md). For every fixed finite pulse and minor length at least 1 mm, sufficiently weak original members retain the collisionless hot-core and cold-wall readouts in the prescribed guide. The excursion estimate permits arbitrarily many specular returns.

[N-363](../../theory/shaped-wall-grazing-pressure-collar.md). An exact kinetic collar with nonzero grazing population has zero material force and zero current gradient. The first chosen distribution fails the next scalar force derivative at every size. A second can match it, but every fixed nonconstant angular profile of the stated family fails on sufficiently dilated copies.

[N-364](../../theory/shaped-wall-spherical-billiard-rigidity.md). In a stationary field-free ball, uniform volume pressure fixes the reversal-even angular trace and excludes the wall-power cap. An exactly self-consistent, low-power, isobaric open spherical collar shows why extending the pressure condition to the interior matters.

[N-365](../../theory/shaped-wall-magnetized-wall-refill.md). On sufficiently weak original members, a 0.83 micrometre gas layer with the stated cold raw particle readings and slow total flow forces more than 610 W/m² over the full 1.5 s gate. Electrons below 0.32 eV suffice independently of the initial angular distribution.

[N-366](../../theory/shaped-wall-glancing-pitch-rigidity.md). On the sufficiently weak shaped guide, short collisionless flights force a continuous wall spectrum symmetric about the material normal to be constant on a band of grazing angles. Analyticity in pitch then forces isotropy and over 104 MW/m² at the operating pressure.

[N-367](../../theory/shaped-wall-angular-degree.md). At the operating pressure and power cap, a positive aggregate angular polynomial of degree at most 1,313,269 cannot carry the measured wall trace. The shellwise exclusion reaches degree 1,412,945. Smooth collisionless grazing traces of uniformly finite degree are stationary geodesic integrals on the torus.

[N-368](../../theory/shaped-wall-fixed-size-collar-rigidity.md). Every fixed nonconstant common angular aperture in the tuned collisionless collar fails a finite scalar-pressure derivative on the actual curved wall at every size. For any chosen finite derivative order, a different positive aperture passes all tests up to that order.

[N-369](../../theory/shaped-wall-rotation-orbits.md). Two rotated populations give a smooth angular loading below 597 W/m². The first fails scalar force balance at the actual curved wall. A revised loading matches that force there and requires infinitely many angular harmonics at all but countably many times of a smooth collisionless pulse. A Chern-class argument gives the same degree obstruction for nonconstant finite-degree grazing laws that depend on position only through the wall normal.

[N-370](../../theory/shaped-wall-opposite-bulk-drifts.md). Two cold neutral layers with zero current and opposite bulk drifts leave less than 0.00007 W/m² in any common electron gain profile. A separate moving material population exceeds 100 m/s in momentum per rest-mass density with incident power below 597 W/m².

[N-371](../../theory/shaped-wall-convex-angular-pressure.md). For a reversal-even gas, convexity of its pressure-weighted angular density as a function of tangential momentum direction forces either a scalar-force error on an elliptic wall patch or isotropic stress there. At the operating pressure the resulting whole-wall mean is at least 495 kW/m² on sufficiently weak members.

[N-372](../../theory/shaped-wall-intrinsic-killing-obstruction.md). On sufficiently weak members of the actual shaped family, intrinsic curvature and its gradient exclude a nonzero local Killing field on any open part of the wall. A source-free grazing trace with the stated persistent symmetry therefore excludes nonconstant single tangent-axis profiles in the tested class.

[N-373](../../theory/shaped-wall-resonant-grazing-launch.md). The repaired beams cannot start a smooth collisionless pulse of any positive duration on the sufficiently weak shaped wall, for every degree and orientation. A zero in the launch spectrum would propagate along a straight line trapped on the compact material.

[N-374](../../theory/shaped-wall-repeated-coils.md). Exact filament generation of the prescribed guide requires at least 1,013,916,310 linked current loops unless one conductor spans more than √3 times the major radius. At the four-metre scale, 70 kilometre-wide current packages matching the guide within 0.1 T require more than 1.38 × 10²⁹ A m.

[N-375](../../theory/shaped-wall-grazing-launch-holonomy.md). Every fixed nonisotropic analytic angular law depending on wall position through its normal and shared by one species over an open momentum band fails as a smooth collisionless launch on sufficiently weak members. This includes positive mixtures of repaired lobes.

[N-376](../../theory/shaped-wall-emitted-wall-returns.md). Electron gains with the specified very cold proper temperature and bulk speeds of 92.5–93.5 km/s, in arbitrary directions, force mean gross wall incidence above 845 W/m² on sufficiently weak members. The gain measurement need extend only 1.5 nm into the gas.

[N-377](../../theory/shaped-wall-bgk-grazing-launch.md). The repaired two-beam loading also fails smooth Maxwell–BGK launch under the stated initial field and specular wall conditions. The argument admits a smooth positive common relaxation rate and unrestricted later angles.

[N-378](../../theory/shaped-wall-phase-pair-obstruction.md). For a compact family of repaired angular spectra with a uniformly positive average second pitch coefficient, retuning the weights and axes as the shaping changes cannot produce smooth launches on arbitrarily weak members. A nonzero helical mode detects the discrepancy.

[N-379](../../theory/shaped-wall-weak-angular-pulse.md). An exact weak collisionless history for the prescribed magnetic guide can start from the repaired two-beam family and keep wall power below 600 W/m² for any fixed finite gate at sufficient energy and dilation. The associated collar moments can approximate the prescribed pressure and temperatures.

[N-380](../../theory/shaped-wall-reacting-weak-wall-refill.md). In the prescribed guide, restoring the specified complete thermal relaxation and D–T reaction channel to the repaired exterior takes the characteristic solution above 729 W/m² by 1 ns, against its 600 W/m² material cap, at sufficiently large shell momentum and dilation.

[N-381](../../theory/shaped-wall-initial-pressure-split.md). The repaired pulse begins with uniform pressure. At the specified unit relaxation rate the outer gas gains over 479,050 Pa/s and the hot core gains less than 315,102 Pa/s. An evolving Maxwell field with the stated initial data cannot maintain scalar force balance through ignition.

[N-382](../../theory/shaped-wall-mixed-fuel-ignition.md). Near equal mixing in the smooth fuel transition, fusion between hot deuterons and cold tritons alone raises pressure by more than 1.94 MPa/s. This excludes maintained scalar equilibrium at every nonnegative scalar relaxation rate with the stated interior launch traces.

[N-383](../../theory/shaped-wall-staged-pressure-production.md). A neutral loading on the shaped vessel matches initial pressure and its first time derivative everywhere. The hot core and a fuel-separated plateau then differ in pressure acceleration by over 676,000 Pa/s². In a prescribed field the gross electron incidence exceeds 632 W/m² by 2.5 ns.

[N-384](../../theory/shaped-wall-fuel-buffer-curvature.md). A buffer containing an interior ball of radius 10¹⁰ m cannot preserve scalar equilibrium through ignition in the stated cold or fuel-separated model. The estimate permits arbitrary angular structure and spatially varying relaxation with initial core rate at most twice per second.

[N-385](../../theory/shaped-wall-fuel-buffer-geometry.md). At unit scattering rate, a tritium-free ball of radius 2.00 × 10⁹ m or greater cannot balance the reacting core under the stated launch conditions. The geometric constant for a ball is sharp among positive tensors with the prescribed trace cap.

[N-386](../../theory/shaped-wall-synchronized-buffer.md). A fuel-free interior gas follows the actual burning-core pressure for at least 0.23 s. For the original reacting exterior in the prescribed harmonic guide, every time-dependent rate uniform across the collar fails the full 1.5 s pressure and wall tests under the stated scale conditions.

[N-387](../../theory/shaped-wall-global-ignition-balance.md). With 50% ordinary hot gas, 0.3% fuel exchange and rate ramp, and 49.7% inactive gas, the core pressure accelerates over 5600 Pa/s² faster than the vessel mean. This excludes maintained scalar equilibrium at every size for the specified loading and boundary conditions.

[N-388](../../theory/shaped-wall-burn-gain-traction.md). A separated loading with energetic reservoirs over at least 56% of the vessel requires more than 7742 J/m³ in combined traction change, electric storage and exported energy. In the closed harmonic guide a measured gate pressure at most 482270 Pa caps gain below 1.676.

[N-389](../../theory/shaped-wall-spatial-collar.md). With controlled spatial variation in the scattering rate the original prepared exterior and protected core cannot match pressures. For a bounded total exposure even diagnostics averaged over the full wall and 1.5 s gate give under 484001 Pa outside and over 533000 Pa in the core.

[N-390](../../theory/shaped-wall-grazing-envelope.md). For the measured bounds on target temperature, density and drift, arbitrary changes in scattering leave wall pressure below 597000 Pa at the required incidence. The reacting core exceeds 636000 Pa near the declared gate.

[N-391](../../theory/shaped-wall-vacuum-return.md). An additional invariant torus of transform 5√2/64 encloses over 20% of the vessel. Winding on each circuit inside it is below 0.12, while the original two marked surfaces keep their transforms above 1/8.

[N-392](../../theory/shaped-wall-gyrophase-density.md). At a 636 kPa readout a gyrotropic electron trace requires over 79900 Pa of ash. With at most 10000 Pa of ash, more than 11% of electrons must lie outside every gyrotropic subpopulation. Positive wall spectra with variable angular width reach 1.4 MPa under 539 W/m².

[N-393](../../theory/shaped-wall-dense-belt-evolution.md). Continuing the dense wall belt by the material normal into the first 0.1 μm of gas produces mean gross incidence above 1480 W/m² collisionlessly and above 695 W/m² at the nominal collision rate. This includes weak shaping at each fixed minor radius of at least 1 mm.

[N-394](../../theory/shaped-wall-canonical-belt.md). In a flat 5 T guide, wall-connected electrons 1.63 nm inside the gas supply more normal stress than all particles at the wall. Maintaining this trace for 1.5 s also exhausts the available momentum in the stated collisionless current-free slab.

[N-395](../../theory/shaped-wall-core-pressure-window.md). The stated homogeneous reacting core stays within the dense spectrum’s instantaneous pressure capacity through the 1.5-second gate under the hypotheses of the note.

[N-396](../../theory/shaped-wall-wall-count-capacity.md). The measured 100 eV and 600 W/m² ceilings imply fewer than 6 × 10²² electrons/m³ averaged over the wall. This caps measured D/T/e pressure below 1.923 MPa. A positive spectrum realizes 1.775 MPa under 596 W/m².

[N-397](../../theory/shaped-wall-integrated-incidence.md). For the originally prepared exterior with the specified spatial and exposure bounds, the single gate-integrated wall heat measurement already rules out sustained scalar equilibrium. The pressure estimate includes all species and permits short high-scattering episodes.

[N-398](../../theory/shaped-wall-curved-belt-momentum.md). At large finite dilation the 1.5-second pulse needs more than 0.00014 Pa·s of inward impulse per square metre of material in its outermost 1.7 nm. This includes time-dependent pressure-matching weights and unobserved interior populations.

[N-399](../../theory/shaped-wall-alpha-recoil-incidence.md). Maintaining the dense belt on the current-free shaped guide would deliver more than 5604 J/m² from first alpha impacts. The 1.5-second operating condition allows 900 J/m². The native finite-pulse predicate fails under the stated transport and trace inputs.

[N-400](../../theory/shaped-wall-skipping-ion-trace.md). Changing the cold ions at fixed pressure and electron density can pass the necessary normal-stress test in the first nanometres under the material limits. The result concerns the selected inner section.

[N-401](../../theory/shaped-wall-deep-skipping-stress.md). Within 0.90 μm of the wall the inward-moving quarter of each cold ion population already requires more than 0.103 Pa·s of additional impulse over the gate. If D–T recoil supplies it, its alphas deliver over 3.786 MJ/m² against the 900 J/m² allowance.

[N-402](../../theory/shaped-wall-depth-duality.md). Two depth probes can reject every spectrum in a class even when no single probe rejects it. A separate smooth nongyrotropic spectrum passes every planar normal-stress comparison at the initial pressure under 596 W/m².

[N-403](../../theory/shaped-wall-depth-safe-directions.md). For a tangentially symmetric pair the section stress never exceeds its material value exactly when the perpendicular tangential momentum is at most √3 times the normal momentum. At the ash-free launch more than 15% of electrons must lie outside this angular cone under the wall limits.

[N-404](../../theory/shaped-wall-full-buffer-tracking.md). The nominal reacting hot pressure increases and stays below 955137 Pa through 1.5 s. The fuel-free interior buffer has pressure capacity above 959000 Pa and follows the actual core exactly over the entire gate with a finite nonnegative scattering rate.

[N-405](../../theory/shaped-wall-canonical-harmonic.md). A tangential canonical-momentum harmonic lowers electron incidence below the gyrotropic minimum in the stated bounded search while preserving density, current and scalar pressure in the whole planar slab. Selected smooth neutral preparations also attain the stated material operating range.

[N-406](../../theory/shaped-wall-harmonic-density-ceiling.md). Under 600 W/m² and 100 eV thermometry, the three measured species carry less than 604500 Pa for any convex mixture of individually occupation-capped single harmonics. An ash-free 637000 Pa trace costs over 666 W/m².

[N-407](../../theory/shaped-wall-buffer-transmission.md). A transparent interface cannot join the radial buffer to the canonical slab. A fully covering transmitting layer up to 350 m thick under the stated field and curvature bounds delivers over 577000 J/m² by four microseconds at unit relaxation.

[N-408](../../theory/shaped-wall-buffer-gain-duration.md). The nominal core alone needs more than 0.2494 s to reach absorbed breakeven. An assembly exposing the controlled buffer to the stated transparent collar fails at every duration under the early fuel-overlap and emitting-area bounds, including when its transition burns.

[N-409](../../theory/shaped-wall-buffer-energy-defect.md). Any radial fuel-free D/e buffer conserving kinetic energy and tracking the full core pressure must carry fast particles near ignition. An exposed thin transmitting layer receives more energy than the specified wall allows under the stated field, curvature and survival bounds.

[N-410](../../theory/shaped-wall-bounded-electric-flight.md). With electric field up to 100 MV/m and magnetic field up to 5.2 T, the original buffer still delivers over 565000 J/m² by four microseconds across the specified 350 m layer. The duration test survives a wall limit averaged over the entire 1.5 s when at least 0.16% of the wall has the stated transmission.

[N-411](../../theory/shaped-wall-pressure-driven-refill.md). With the fixed D/e target through the last 16 mm, tracking the hot pressure without inward pressure supply sends over 949 J/m² to material in 1.5 s against the 900 J/m² limit, for arbitrary launch angles.

[N-412](../../theory/shaped-wall-toroidal-normal-coverage.md). Every fixed direction meets an outward cone with cosine above 0.8 on more than 5.9% of a sufficiently weak shaped torus. The specified fast population crossing a 120 μm layer exceeds the material limit even with one percent angular deficit.

[N-413](../../theory/shaped-wall-homogeneous-buffer-rigidity.md). Under the stated kinetic sources, smooth maintained gyrotropy forces each species to be radial and spatially constant on every connected open region of the sufficiently weak shaped guide. A bridge between the two tritium counts must break this symmetry.

[N-414](../../theory/shaped-wall-exterior-burn-budget.md). The fuel-separated layout has absorbed gain below 1.534 on every prefix through 1.5 s at equal pressure. A wider protected core clears 1.935 at the endpoint, but its direct buffer continuation fails the 100 eV edge test.

[N-415](../../theory/shaped-wall-cold-fuel-yield.md). The original dense homogeneous cold buffer produces fewer than 4.35 × 10¹⁰ D–T events per cubic metre in 1.5 s. Even admitting all possible transition births, the specified fuel-rich shaped layout has gain below 1.583 at uniform endpoint pressure.

[N-416](../../theory/shaped-wall-variable-target-refill.md). The tested density and pressure interval guarantees a thermal electron component carrying over 11850 J/m³. Through 21 cm at unit minimum relaxation it produces more than 932 J/m² in 1.5 s, even when the temperature and density vary.

[N-417](../../theory/shaped-wall-conservative-edge-trace.md). Explicit D/e spectra follow the full nominal pressure curve with fixed counts and fixed kinetic energy for each species. Each thermometer stays below 100 eV and the gross material flux below 470 W/m².

[N-418](../../theory/shaped-wall-returning-trace-gap.md). The fixed-energy trace has an empty energy band and a falling maximum on a different band. A locally occupied thermal gas cannot realize that exact history at any admissible relaxation schedule. A separate 20 m test gives over 860 W/m² even with the gap populated.

[N-419](../../theory/shaped-wall-grazing-thermal-trace.md). A strictly positive D/e trace tracks the 1.5 s burn with constant counts and energies and under 472 W/m² incident power. It equals its own matched thermal state throughout a grazing strip and at all sufficiently high energies.

[N-420](../../theory/shaped-wall-returning-thermal-floor.md). In the specified 3 µm gas neighborhood, 4 ps of rising pressure exclude every fixed heat-admissible repair at sufficiently large finite dilation. Returning 125 eV electrons reveal the rate, and a second population tests it.

[N-421](../../theory/shaped-wall-transported-thermal-edge.md). A positive collisionless gas in a nonzero layer of the actual shaped wall realizes the entire 1.5 s material history under 475 W/m². The required initial data, inner inflow and signed transfer are identified.

[N-422](../../theory/shaped-wall-pressure-matched-edge.md). The transported positive layer can keep pressure, charge and current gradients zero at the material throughout 1.5 s, with incidence below 480 W/m² and fixed species counts and kinetic energies.

[N-423](../../theory/shaped-wall-return-averaging.md). Complete returns through an 80 µm gas layer require more than 239 kJ/m³ of regenerated electron kinetic energy at the material for each fixed smooth trace at sufficiently large finite dilation.

[N-424](../../theory/shaped-wall-electrostatic-edge-barrier.md). For the fixed tested spectra, monotone distance sheaths of either sign still admit incompatible returns at large finite dilation. Bounded space charge also excludes a sign-changing distance sheath through the first 3 nm under the stated gas measurements.

[N-425](../../theory/shaped-wall-kinetic-annular-extension.md). A closed collisionless gas supplies the wall history from initial data alone at less than 425 W/m². Its programmed particles cost below 258 J/m² of wall area and have individual energies above 2×10¹⁹ eV.

[N-426](../../theory/shaped-wall-pressure-clock-rigidity.md). The implemented two-endpoint spectra fail exact scalar force balance on every positive-thickness collar and every open pulse subinterval. The separate closed loading also fails on each fixed local collar at sufficiently large dilation.

[N-427](../../theory/shaped-wall-exterior-pressure-production.md). A collisionless exterior fails independently of its spectra and initial loading. A fuel-free thermal relaxation exterior needs an average integrated dose above 0.286 over the nominal 1.5 s gate.

[N-428](../../theory/shaped-wall-thermal-return-aperture.md). On the complete electron return paths in the tested 80 µm layer, the required renewed moment exceeds 239,000 J/m³. The allowed thermal source and peak heat limit supply less than 566 J/m³ at any collision rate.

[N-429](../../theory/shaped-wall-core-tritium-transmission.md). The nominal gas sends more than 1.23×10²⁵ tritons per square metre per second across a stationary surface. A sharp tritium-free buffer conflicts with this trace, and a smooth adjoining layer must carry some transmitted fuel.

[N-430](../../theory/shaped-wall-magnetic-pressure-production.md). An initially current-carrying field still fails at ignition for a passive exterior on a stationary conducting vessel with zero initial electric field and the stated finite-current bounds.

[N-431](../../theory/shaped-wall-magnetic-conjugacy.md). A leafwise metric test characterizes scalar equilibrium in a deformed regular annulus. The actual wall excludes the tested purely radial deformations of toroidal circles. A smooth cylindrical layer supports less than 84 kPa under the stated field and radius limits.

[N-432](../../theory/shaped-wall-controlled-pressure-transition.md). A nonuniform reacting gas tracks the nominal pressure throughout 1.5 s near the buffer on a prescribed straight guide. At the curved hot end a separate five-moment repair matches Maxwell and scalar pressure through second order.

[N-433](../../theory/shaped-wall-protected-core-continuation.md). An open nominal core excludes an analytic current-bearing magnetic repair. With inert exterior mean and a wall tracking the core increment, a meridional polynomial needs degree at least 39 for 100 Pa accuracy throughout the wide core.

[N-434](../../theory/shaped-wall-graded-current-response.md). On the actual curved hot rim, coupled deuterium and electron adjustments give a graded launch with zero current through second order and pressure tracking through third order.

[N-435](../../theory/shaped-wall-hot-pressure-control.md). A family with different D/T ratios tracks the nominal pressure on the shaped harmonic field for 1.5 s. The homogeneous material receives over 59 GW/m² from tritons. The simple changed-ratio preparation also misses the electron core floor.

[N-436](../../theory/shaped-wall-prepared-hot-pulse.md). Graded fuel tracks the whole nominal hot pulse on a prescribed straight guide after physical preparation. A separate nonuniform kinetic–Maxwell gas preserves the full pressure tensor and changes local one-way tritium transport on the straight guide.

[N-437](../../theory/shaped-wall-hot-core-thermometry.md). Nearby D/T ratios retain every hot density and temperature floor, the same pressure and absorbed nuclear gain above 2.30. Their homogeneous continuation to the actual material gives over 8 TW/m² from electrons alone.

[N-438](../../theory/shaped-wall-interior-pressure-crossing.md). A fueled gas crosses zero pressure response inside the gate. A local spatial crossing tracks exactly on a prescribed straight guide. A separate shaped-field gas attains arbitrarily small pressure error over 1.5 s and fails the hot-material test.

[N-439](../../theory/shaped-wall-curved-angular-transport.md). In an axisymmetric toroidal vacuum guide a reacting gas changes actual one-way wall counts while preserving all stress and field moments under the stated angular construction. The shaped wall obstructs the same invariant.

[N-440](../../theory/shaped-wall-spatial-electron-shielding.md). Under the measured thermal source and return conditions, a cold fuel-free edge must import pressure. In the first half micrometre and first second the mean clipped relaxation rate must be below 0.000039 per second.

[N-441](../../theory/shaped-wall-toroidal-momentum-exposure.md). A transmitted angular-momentum population meeting the 600 W/m² wall cap needs a gate-mean meridional pressure below 0.015 eV per core electron. An isotropic 15 keV core tensor gives over 1.75 TW/m² in the mechanical-momentum case.

[N-442](../../theory/shaped-wall-cold-edge-collision-clock.md). At the specified positive electron target and a BGK rate of at least 19,700/s, the material receives over 967 J/m² in 1.5 s, against 900 J/m² allowed. No large-device limit is needed.

[N-443](../../theory/shaped-wall-inflow-pressure-layer.md). A cold inner annulus tracks the prescribed pressure locally. At the material, every smooth continuation of the centered grazing trace has a curvature-forced pressure gradient and fails harmonic force balance.

[N-444](../../theory/shaped-wall-angular-diffusion-edge.md). A cold electron ball stays outside the thermal gain shell at every angular-scattering rate. At 19700/s a gas satisfying the deuteron thermometer and 600 W/m² heat cap needs at least 168433800 W/m² of integrated angular-moment divergence.

[N-445](../../theory/shaped-wall-dynamic-pressure-support.md). On the stated weak torus a closed field cycle with zero mechanical momentum residual places at most 1.5 × 10⁻¹⁴ of integrated electric energy in the toroidal component. If charge is also pointwise mean-neutral and the normal electric field at the material is time-independent, the electric field vanishes.

[N-446](../../theory/shaped-wall-ballistic-pressure-inflow.md). A neutral collisionless slab matches both raw thermometers and the full 1.5-second pressure on a positive submicrometre collar below 400 W/m². Finite families of regular spectra fail on the fixed shaped guide when its measured flight-time rows detect the wall pressure.

[N-447](../../theory/shaped-wall-grazing-notch.md). A small angular depletion repairs the first curved-wall condition. Ordinary and cubic dipoles fail at the second reflection derivative. A smooth two-band inflow and a corrected normal derivative satisfy both reflection and force balance through second order at ignition.

[N-448](../../theory/shaped-wall-angular-curvature-rigidity.md). Freely angular-diffusing zonal pressure with the stated curvature condition has isotropic normal stress on an open interval even for shell rates whose maximum-to-minimum ratio is below 10/3. Under the neutral D/e spin and pressure bounds this costs over 115 MW/m².

[N-449](../../theory/shaped-wall-fixed-pulse-verdict.md). The specified dilute preparation fails at ignition at every dilation. On the protected pulse, every normalized time exposure has a joint error floor above 832.4 kPa. At RMS guide strength up to 5.2 T, an equilibrium fit preserving pressure and cut traction moves the time-mean field by over 204.1 mT RMS.

[N-450](../../theory/shaped-wall-material-angular-resolution.md). At the measured D/e density and 600 W/m² cap the energy-transport angular marginal cannot have degree at most 79730000. Every degree-one-million approximation misses it by over 0.88 in total variation. A second bound prices the angular sharpness of a curvature repair.

[N-451](../../theory/shaped-wall-third-reflection.md). The two-band layer fails third reflection on every smooth closed torus with the specified initial derivatives. A cubic normal stress correction removes this one integrated obstruction.

[N-452](../../theory/shaped-wall-third-magnetic-response.md). For sufficiently weak shaping the two-band launch fails third-order magnetic force balance at every dilation and every constant pressure-flux split between species. A cubic mixed covariance changes this boundary response.

[N-453](../../theory/shaped-wall-third-angular-obstruction.md). A single narrow grazing correction fails at a strictly convex point even with free higher normal derivatives. A second angular scale can remove that scalar defect at one point.

[N-454](../../theory/shaped-wall-third-wall-rank.md). For sufficiently weak shaping in the fixed degree-five family, no position-independent zonal retuning with the specified second time trace can meet third reflection, scalar force balance and the heat cap. Arbitrary cubic changes preserving that trace are covered.
