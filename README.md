# PlasmaLean

This is a library for Lean and AI-assisted mathematics towards the design of a *stellarator*, a
kind of fusion reactor in which the plasma can potentially be stable for extended times. The Lean
code is organized into a *kernel*, which has the basic models, *sanity checks* for the kernel,
proving which increases confidence in the correctness of the kernel, and a library with verified
functions.

**Working paper** · [Magnetic tori, trapped particles and pressure near a circular magnetic axis](paper/circular-stellarator.pdf) · [LaTeX sources and build instructions](paper/)

**The aim: the stellarator contract** (adopted 30 October 2026). Tokamaks confine plasma with a large
toroidal plasma current, which brings current-driven instabilities, disruptions and the need for
current drive; that is why stellarators exist. So the goal is not merely a "non-axisymmetric" or
"non-tokamak" solution, but a candidate with the properties a stellarator needs, which rule out
tokamaks and are achievable by stellarators:

- **C1, current-free rotational transform:** net toroidal plasma current zero or at most a stated
  bootstrap-level bound (a vacuum field is the limiting case), with rotational transform
  |ι| ≥ ι_min > 0 on embedded invariant tori. An axisymmetric current-free field has ι = 0, so C1
  excludes tokamaks.
- **C2, thermal transport.** For a finite pulse, the neoclassical energy and particle losses of
  thermal ions and electrons must fit the heating and fueling budgets through every part of the
  pulse. Exact or approximate omnigeneity, effective ripple in its regime, and trapped-band
  estimates can supply evidence for these losses.
- **C3, MHD stability at finite β:** Mercier, ballooning and interchange stability, with local
  current-driven modes assessed independently of the net-current bound in C1.
- **C4, existence:** nested flux surfaces (certified invariant tori) and force balance.
- **C5, thermal performance.** On the same equilibrium maintain the specified species profiles
  and wall limits for the requested duration. A pulse may target maintenance, fusion yield,
  absorbed-energy gain or net electricity over a complete cycle. Its balance includes alpha heat
  as deposited, radiation, turbulent losses and external heating. [Finite-pulse contract](PlasmaLean/Theory/Contract/FinitePulse.lean)

Non-axisymmetry is a consequence of these clauses, not a goal. The contract is stated precisely in
the [implementation plan](notes/implementation-plan.md) and as model contracts in
[notes/formalization/00-model-contracts.md](notes/formalization/00-model-contracts.md).

Besides the specific goals, this project is an experiment with using the power of modern AI systems with correctly designed Lean verification to address problems that are very useful, hard and mathematical in nature. Work produced and formalized by AI can be queried and understood, and ideas at various levels can be added to guide and spur development of theory and solutions.

Heavy numerics and large certificate builds can be offloaded to a workstation; see
[Workstation.md](Workstation.md).

## Progress

**[Separate finite tests for supporting current, gain and alpha heating](notes/theory/circular-finite-cuts.md) (31 December).** At relative radius 0.0001 a conditional test gives the 20 m pulse. It requires more than 11.19 T around the outer face. Modelled self-heating is the tighter of the two volume requirements.

**[Smoothing costs and a density test for the heating budget](notes/theory/circular-smoothing-costs.md) (31 December).** An 85.3 mm smoothing radius suffices for the sharp launch at sufficiently small relative width. The pressure increment equals one sixth of the self-field squared norm lost by smoothing. The density test removes a dilute exterior from the leading reserve budget.

**[A sufficient physical width and the electromagnetic energy change](notes/theory/circular-sufficient-width.md) (31 December).** At vacuum permittivity a smoothing radius of 1.93 cm times the normalized jump bound suffices at small relative width. The admissible relative widths are still unquantified. At release the leading magnetic loss covers the electric gain, with equality at the two extreme pairs of exposures.

**[Magnetic self-energy and the minimum physical length](notes/theory/circular-magnetic-energy.md) (31 December).** The magnetic energy relative to the coil field drops from launch at early times when the combined deuteron and electron exposure has a fixed positive lower bound. We also obtain an exact length test at fixed relative radius. Checking it for a physical installation remains open.

**[Minimum launch width on a funded pulse](notes/theory/circular-minimum-width.md) (31 December).** The chosen matched launch has an exact minimum width at each sufficiently small relative smoothing radius. The lower endpoint supports the funded pulse, and every smaller positive width gives a negative initial distribution somewhere. The radius and charged thresholds still need physical calibration.

**[Sharp first visits to each interior torus](notes/theory/circular-thermal-visits.md) (31 December).** On a single funded pulse, the mass of distinct histories visiting either prescribed torus is bounded above and below by positive multiples of the inverse square root of the species scattering rate in the stated range. This holds for all four thermal species. The preparation size and required scattering rates still need physical calibration.

**[The thermal displacement scale and neutron escape](notes/theory/circular-thermal-variance.md) (31 December).** Each thermal species has root mean square displacement of order one over the square root of its scattering rate. At zero neutron scattering a separate diameter and collar test forces prompt neutron energy escape. No device satisfying that size test has yet been constructed.

**[Thermal displacement and first visits to internal surfaces](notes/theory/circular-thermal-displacement.md) (31 December).** The first-visit bound now covers the two launch tori and both pressure faces even when surrounded by gas. Thermal paths are tracked from their own starting points. At zero neutron scattering the birth spectrum also determines the neutron population at every time. The required rates and device dimensions remain uncalibrated.

**[One charged rate threshold for thermal contact, burn and radiation](notes/theory/circular-quantitative-pulse.md) (31 December).** One ten-second pulse now has quantitative field and reaction estimates together with a Gaussian bound on thermal contact across a range of distances from the launch gas. The model permits freely streaming neutrons. The result requires sufficiently strong angular scattering on a fixed prepared device.

**[Quantitative relaxation and the electric signal at fixed geometry](notes/theory/circular-quantitative-relaxation.md) (31 December).** At a fixed prepared launch the error in charged densities and energies is bounded by a constant over the square root of the smallest charged scattering rate. The first electric signal has a positive energy coefficient in every measured direction, even with no scattering, whenever the evolution exists. The constants still depend on the launch.

**[Paying for every prefix with freely streaming neutrons](notes/theory/circular-charged-pulse.md) (31 December).** A single prepared pulse can combine gain above 16.398, a positive helium heating reserve at every positive time and exponentially small thermal arrivals across a prescribed gap. Neutrons may stream freely. The launch size and charged scattering rates still have no practical upper bound.

**[Yield and field escape at a fixed launch](notes/theory/circular-fixed-yield.md) (31 December).** A static test on a prepared device suffices for absorbed gain above 16.398 at high scattering. The same pulse has exponentially small thermal visits across a positive gap. The dynamic field approaches an outgoing free wave. Attainable rates and dimensions remain open.

**[Fixed-launch continuation and exponential thermal arrivals](notes/theory/circular-fixed-continuation.md) (31 December).** A given prepared launch lasts ten seconds at sufficiently rapid charged scattering. Thermal arrivals at a separated target are exponentially suppressed. On the large measured launch the same evolution also gives uniform relative electric predictions. Fixed-scale burn yield remains open.

**[First-contact energy and the six angular exposures](notes/theory/circular-first-contact-energy.md) (31 December).** For a closed target at a positive gap from the initial gas, the kinetic energy carried at first contact per launch electron is bounded by a constant times the inverse square of the thermal scattering floor. A single short-time electric formula covers all six scattering rates. The launch is still large.

**[Thermal arrivals and electric measurements](notes/theory/circular-thermal-arrivals.md) (31 December).** On one measured pulse the number of thermal records reaching a target at any positive launch gap can be made arbitrarily small per initial electron by increasing angular scattering. The same choice shortens the time over which a quartic fits the electric energy. The large launch scale and unbounded scattering strengths still limit the physical conclusion.

**[Moving tori and thin vessels](notes/audit/2026-12-31-finite-coils-winding-wall.md) (31 December).** The straight labels on every intermediate magnetic torus have poloidal winding numbers $(1,0)$. For the same reference faces, one wall estimate holds for every sufficiently small positive offset. The corrected equilibrium and linear evolution use the selected vessel.

**[The first wave at release](notes/theory/circular-prompt-energies.md) (29 December).** The electric energy and the energy of the magnetic difference have the same strictly positive initial slope. [Two helium thresholds](notes/theory/circular-diagnostic-comparison.md) distinguish the prescribed conversion rule from continuous slowing of the same births. Read the [stellarator motivation and ideal equilibrium](paper/finite-coils/main.pdf) and the [kinetic pulse and diagnostic tests](paper/kinetic-pulse/main.pdf).

**[Linear stability at the measured launch](notes/theory/circular-dilute-ideal.md) (29 December).** The same [pulse](notes/theory/circular-dilute-vessel.md) has two protected tori, whole-vessel root-mean-square field bounds, [measured helium counts](notes/theory/circular-dilute-helium.md) and [storage for the prescribed extraction](notes/theory/circular-dilute-reservoir.md). The ideal evolution has a unique global linear solution at release. New [nonzero motions](notes/theory/circular-launch-density.md) pass every first-order outer boundary test. Their nonlinear evolution over a time interval remains open.

**[A field ceiling for longer pulses](notes/theory/circular-dilute-radiation.md) (29 December).** A measured pulse meets the model’s absorbed gain target of 16 including photon startup, at any chosen positive magnetic ceiling on a protected tube. [Dilution](notes/theory/circular-dilute-equations.md) lowers the density, increases the duration and the size, and preserves the density–time product. The equations allow unbounded size and scattering thresholds. The result concerns a particular radiation group and gives no net electric output guarantee.

**[What can move at launch](notes/theory/circular-launch-compatibility.md) (29 December).** Even strict inequalities for every scalar test can miss a necessary boundary equality. We derive the full first variation of the weak sheet law. Separately, Lean now verifies [paired martingales along one helium trajectory](notes/theory/circular-helium-martingales.md) and [signed currents for sharp intervals](notes/theory/circular-signed-intervals.md).

**[The field required for analytic return](notes/theory/circular-return-cost.md) (29 December).** The present proof of return forces the field on the protected tube above 3.9 × 10¹⁷ T with the stated calibration and envelope. This rules out the moderate-field target within that argument. An alternative criterion measures the residual after a predictor. It still needs a verified pair of separated surfaces.

**[Signed conduction current](notes/theory/circular-angular-relaxation.md) (29 December).** Any reference device admits a ten-second measured pulse with arbitrarily small smooth signed meridional current relative to its winding current, given large enough scattering rates. [The spectral estimates](notes/theory/circular-spectral-budget.md) include a conditional inverse-frequency prescription and its startup cost.

**[Comparison over the whole vessel](notes/theory/circular-whole-comparison.md) (29 December).** The mean square magnetic and material stress errors are bounded by a constant divided by length. The [outer pressure test](notes/theory/circular-outer-rigidity.md) gives a necessary condition on the initial velocity. [Helium flight](notes/theory/circular-helium-completion.md) now includes the work along a trajectory through thermal conversion.

**[Comparing two ten-second pulses](notes/theory/circular-moving-comparison.md) (29 December).** The measured kinetic solution and an ideal radial motion on the same scaled device agree to order inverse length in magnetic field and material stress near both marked tori. The pressure discrepancy is strictly positive in magnitude at each positive time. Exact coupling remains open.

**[Moving interfaces](notes/theory/circular-expanding-core.md) (29 December).** The inner surface can [translate](notes/theory/circular-translating-contact.md), expand or contract while the exterior stays fixed. A common dilation near both sides of a nonzero pressure jump forces the adiabatic exponent 4/3. Lean proves [local existence](notes/theory/circular-local-cauchy.md) and [prescribed duration at fixed launch densities](notes/theory/circular-spatial-duration.md) when the vessel size can vary. [Nonlinear stability](notes/theory/circular-fourth-moment.md) still requires additional hypotheses.

**[Four particle histories](notes/theory/circular-four-trajectories.md) (29 December).** Almost surely the deuteron and triton meet where the fast helium and neutron start. The common law recovers the count, conserves four-momentum and accounts separately for every fast birth and loss to thermal helium.

**[Angular noise](notes/theory/circular-stochastic-integral.md) (29 December).** On the measured paths, stochastic integration recovers both the kinetic tests and the momentum noise. [Uniform estimates](notes/theory/circular-observation-uniform.md) control every run satisfying the complete measurement and raw evolution laws.

**[Ideal motion and pressure interfaces](notes/theory/circular-ideal-motion.md) (29 December).** The equilibrium solves the ideal equations at rest. For a given smooth motion from the original geometry, [energy conservation](PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionConservation.lean) and a single Fourier tail bound prevent an excursion for sufficiently small initial kinetic energy under the stated chart conditions. [Vacuum work](notes/theory/circular-vacuum-derivative.md) requires only square-integrable magnetic fields. General moving-interface existence and propagation of the tail bound remain open.

**[Particle momentum](notes/theory/circular-angular-motion.md) (29 December).** The observed trajectories have the Lorentz and angular drifts with exact conditional covariance. The [physical radial sensor](notes/theory/circular-common-aperture.md) is fixed before the winding and scattering coefficients.

**[Stability of the two interfaces](notes/theory/circular-nonlinear-minimum.md) (29 December).** [Lean proves](PlasmaLean/Design/CircularMovingGraphWallFinitePhysical.lean) a local minimum of the physical potential on all three moved regions. The energy controls both surface displacements, density errors and the vacuum field error. A bound on fine-scale variation is required to exclude an excursion of the interfaces.

**[Continuous particle histories](notes/theory/circular-continuous-process.md) (29 December).** The [path law](PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingGridProcessRecord.lean) recovers the four observed species at every real time, including birth and removal. [Section currents](notes/theory/circular-pointwise-current.md) are continuous at positive times for positive charged scattering. [Momentum and finite-width bounds](notes/theory/circular-preset-support.md) permit vanishing rates.

**[A common field for a ten-second pulse](notes/theory/circular-unified-pulse.md) (29 December).** The [Lean theorem](PlasmaLean/Design/CircularMovingGraphRelUnifiedExistence.lean) realizes launch force balance, two protected invariant tori with transform magnitude at least 1/3, [instantaneous current budgets](notes/theory/circular-peak-current.md) and measured performance with absorbed gain 16. It uses a gated reaction law, positive scattering, a fixed-wall linear stability test, an insulated causal wall and a sufficiently large scale. Engineering scale and net electrical output remain open.

**[Conditional kinetic laws](notes/theory/circular-conditional-kernels.md) (29 December).** On each pulse interval the endpoint and occupation laws are supported in the future light cone of the input state. The occupation clock is exact on every Borel time window.

**[Instantaneous current and prescribed cuts](notes/theory/circular-prescribed-current.md) (29 December).** One choice of field amplitude controls the ten-second absolute charge on every fixed central cut. At each prescribed positive resolution floor a common launch tolerance and scale threshold also give instantaneous current control throughout the resolution range.

**[Every admissible survey](notes/theory/circular-all-surveys.md) and [all-time particle histories](notes/theory/circular-all-time-histories.md) (29 December).** Every supplied survey and safe plant works on the same instrument system for each measured neutral trace. A single law of particle histories recovers the joint position and momentum distribution at every time, with right-continuous momenta and left limits.

**[One momentum process](notes/theory/circular-microscopic-paths.md) and [surveys fixed before launch](notes/theory/circular-neutral-preassignment.md) (29 December).** One law on paths per species and weight gives the exact measured phase and velocity distributions at almost every time. Every swept survey and admissible refinement works for every sufficiently small relative neutral launch change.

**[Which meridians carry current?](notes/theory/circular-absolute-passage.md) (29 December).** A set of angles of positive measure sees a signed short-time signal. A common sharp offset gives small absolute transfer for a finite list of runs.

**[Current on a sharp section](notes/theory/circular-section-current.md) (29 December).** Each prescribed central plane carries a signed current almost everywhere in time. For any fixed positive detector response time its reading can be made small throughout the pulse. The unfiltered peak bound still depends on the momentum cutoff.

**[Neutral surveys](notes/theory/circular-neutral-survey.md) and [complete spatial histories](notes/theory/circular-velocity-windows.md) (29 December).** The entire launch may change while the diagnostic regions remain fixed if the density on one central ball has a common fractional decrease. For the original measured runs, complete paths reproduce the measured momentum stocks at every time and have vanishing integrated squared velocity error as the resolution improves.

**[A meridional detector of fixed width](notes/theory/circular-fixed-width.md) (29 December).** Choose the physical width before choosing the field. At each sufficiently large scale one location controls the mean absolute current throughout the ten seconds. The same measured runs show a nonzero early response near the faces.

**[Neutral transport and individual drift](notes/theory/circular-drift-transport.md) (29 December).** A positive alpha energy reserve survives small neutral perturbations. The measured channel histories follow the local mean velocity. A positive conditional variance rules out recovering the microscopic velocity distribution from those derivatives.

**[Neutral perturbations and vector currents](notes/theory/circular-neutral-paths.md) (28 December).** In the enlarged launch class, the measured fusion ratio remains above **16.398**. Equal initial D and T inventories can fail even for arbitrarily small changes. For the original measured runs, spatial path laws now reproduce the vector currents on every Borel spacetime region.

**[Charging all incident light](notes/theory/circular-incident-light.md) (28 December).** Both one-way photon fluxes per unit volume fall at least as fast as inverse size. With prescribed grey absorption and a raised startup power ceiling, an empty launch gives a **local** fusion ratio above **16.365** even charging every photon import.

**[A paid photon field](notes/theory/circular-grey-radiation.md) (28 December).** In a frequency-integrated radiation model with prescribed opacity, a small initial field covers the extra cyclotron loss on a protected inner tube. Charging the whole outer tube separately leaves an absorbed gain above **16.30698**. [The signed export per unit volume](PlasmaLean/Design/CircularMovingGraphRelStripHistory.lean) falls at least as fast as inverse size on a region surrounding the magnetic axis. A separate [nonlinear stability bound](PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRegional.lean) now covers neutral relative perturbations away from the pressure sheets. The new measured-gain result above uses this larger class.

**[Transport and radiation at startup](notes/theory/circular-cyclotron-startup.md) (28 December).** [The transport proof](notes/theory/circular-measured-transport.md) now bounds gross crossings on both magnetic tori and on measured bands, allowing small angular perturbations near the pressure interfaces. The gain below uses the stated free–free radiation and cooling model. With an additional classical cyclotron law, the same thermal history above two tesla needs more than 1.345 keV of returned power or extra heat per initial electron per second near launch. [Initially empty radiation with bounded causal return](PlasmaLean/Design/CircularMovingGraphRelPhotonDark.lean) cannot supply this by itself.

**[One device for a ten-second pulse](notes/theory/circular-ten-second-device.md) (28 December).** The [combined Lean theorem](PlasmaLean/Design/CircularMovingGraphRelSpatialTenSeconds.lean) gives a pressure-balanced launch, linear ideal stability at a fixed wall and a self-consistent six-species Maxwell pulse. The calibrated fusion yield is at least 816.98 keV per initial electron for 50 keV absorbed input, a gain of at least **16.3396**. Both magnetic tori retain transform of magnitude at least 1/3. [The signed transport measurements](PlasmaLean/Design/CircularMovingGraphRelSpatialDiagnostics.lean) vanish in the marked core, while a magnetic change in the pressure layers is unavoidable. The argument uses unbounded scale, a prescribed local controller and causal isolation of the wall. A practical cooling system and net electric gain remain open.

**[Ten seconds of coupled transport](notes/theory/circular-momentum-tail.md) (28 December).** Lean proves [weak kinetic existence and both energy identities](PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean) on every sufficiently large dilation of the calibrated winding with six nonnegative inverse-cube scattering coefficients. The proof bounds the force by controlling the high-momentum part of a backward light cone. It gives no practical size threshold.

**[Relativistic pulse](notes/theory/circular-relativistic-pulse.md) (27 December).** [Lean constructs both homogeneous solutions on one pressure pair](PlasmaLean/Design/CircularMovingGraphRelKineticWall.lean). Their six species obey [weak kinetic equations](PlasmaLean/Design/CircularMovingGraphRelStationaryVlasov.lean). The ten-second absorbed gain exceeds 16.398 at a preparation cost of 50 keV per initial electron. [Prescribed cooling](PlasmaLean/Design/CircularMovingGraphRelCooling.lean) removes more than 143.42 keV per initial electron. Ideal stability applies at launch.

**[Maxwell feedback after launch](notes/theory/circular-maxwell-continuation.md) (27 December).** Lean proves [finite propagation for Maxwell fields](PlasmaLean/Design/CircularMovingGraphMaxwellGroupForcedCone.lean) and a [spatial pulse test](PlasmaLean/Design/CircularMovingGraphCutSITest.lean) for the same winding and wall. The gain threshold of 16 at large scale assumes a safe plant, a spatial kinetic solution with the stated source, field and uniform bounds, and agreement with the two reference states away from the interfaces. N-474 supplies the solution. The spatial measurement hypotheses remain to be verified on it.

**[All surface modes with a fixed conductor](notes/theory/circular-fixed-wall-performance.md) (27 December).** [Lean proves the energy bound](PlasmaLean/Design/CircularMovingGraphWallFamily.lean) at any two ordered positive pressures. For a specified pair the same winding meets the homogeneous ten-second test with retained helium and an absorbed gain threshold of 16.34. The [quadratic form](PlasmaLean/Design/CircularMovingGraphWallIdeal.lean) has a unique least-energy vacuum response. [Lean identifies the second variation](PlasmaLean/Design/CircularMovingGraphWallVariationFamily.lean) for independent tangential velocities and proves linear energy conservation. The measured-history proof assumes the spatial inputs. The result depends on the wall model and substantial prescribed cooling.

**[The winding and the ten-second pulse](notes/theory/circular-spatial-performance.md) (27 December).** [Lean proves a common equilibrium theorem](PlasmaLean/Design/CircularMovingGraphBurnJoint.lean) with two protected tori, the measured volumes and pressure jumps, and homogeneous operating limits conditional on plant safety. A [separate transfer theorem](PlasmaLean/Design/CircularMovingGraphBurnSpatialTransfer.lean) permits signed transport with explicit errors. Deriving those errors from the [spatial equation](notes/theory/circular-planar-continuation.md) is informal. The argument uses prescribed magnetic fields and heat removal in a sufficiently large dilation.

**[Thermal pressure and a finite burn](notes/theory/circular-isobaric-burn.md) (27 December).** Lean verifies a neutral three-species launch on the [finite-coil pressure domains](PlasmaLean/Design/CircularMovingGraphGasLaunchCoil.lean). Lean also [constructs a controlled ten-second burn](PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean), checking all 1,312 panels of the selected reaction kernel, the fuel equations and the gain comparisons to absorbed startup and auxiliary heat. The model prescribes heat and ash removal. The informal [full Poisson comparison](notes/theory/circular-reacting-poisson.md) transfers both absorbed-input ratios to large dilations with compact local interaction windows. [Absolute work and cumulative first-exit heat](notes/theory/circular-poisson-work.md) vanish after volume normalization. A common C1–C5 design and net electrical gain remain open.

**[Circular vacuum axis in Lean](notes/theory/circular-formalization.md) (21 December, Q-41).** The circular vacuum field, periodic axis, nonresonant linearized equation and integral control selection compile in Lean. Physical return-map twist and confinement remain open.
**Can several angular corrections work everywhere on the shaped wall? (21 December, N-454).** For sufficiently weak shaping in the fixed degree-five family, no position-independent zonal retuning with the specified second time trace can meet third reflection, scalar force balance and the heat cap. Arbitrary cubic changes preserving that trace are covered. [Proof and scope](notes/theory/shaped-wall-third-wall-rank.md)

**Can a narrow grazing correction survive the third derivative? (21 December, N-453).** A single narrow grazing correction fails at a strictly convex point even with free higher normal derivatives. A second angular scale can remove that scalar defect at one point. [Proof and scope](notes/theory/shaped-wall-third-angular-obstruction.md)

**Does the corrected layer generate a compatible magnetic force? (21 December, N-452).** For sufficiently weak shaping the two-band launch fails third-order magnetic force balance at every dilation and every constant pressure-flux split between species. A cubic mixed covariance changes this boundary response. [Proof and scope](notes/theory/shaped-wall-third-magnetic-response.md)

**Can the corrected cold layer pass third reflection? (21 December, N-451).** The two-band layer fails third reflection on every smooth closed torus with the specified initial derivatives. A cubic normal stress correction removes this one integrated obstruction. [Proof and scope](notes/theory/shaped-wall-third-reflection.md)

**What angular resolution can distinguish a pressure-bearing cold edge? (11 December, N-450).** At the measured D/e density and 600 W/m² cap the energy-transport angular marginal cannot have degree at most 79730000. Every degree-one-million approximation misses it by over 0.88 in total variation. A second bound prices the angular sharpness of a curvature repair. [Proof and scope](notes/theory/shaped-wall-material-angular-resolution.md)

**Does any finite window of the original pulse admit a common equilibrium? (11 December, N-449).** The specified dilute preparation fails at ignition at every dilation. On the protected pulse, every normalized time exposure has a joint error floor above 832.4 kPa. At RMS guide strength up to 5.2 T, an equilibrium fit preserving pressure and cut traction moves the time-mean field by over 204.1 mT RMS. [Proof and scope](notes/theory/shaped-wall-fixed-pulse-verdict.md)

**Can angular diffusion preserve a curvature-compatible trace? (11 December, N-448).** Freely angular-diffusing zonal pressure with the stated curvature condition has isotropic normal stress on an open interval even for shell rates whose maximum-to-minimum ratio is below 10/3. Under the neutral D/e spin and pressure bounds this costs over 115 MW/m². [Proof and scope](notes/theory/shaped-wall-angular-curvature-rigidity.md)

**Can the curved material support the correct pressure at ignition? (11 December, N-447).** A small angular depletion repairs the first curved-wall condition. Ordinary and cubic dipoles fail at the second reflection derivative. A smooth two-band inflow and a corrected normal derivative satisfy both reflection and force balance through second order at ignition. [Proof and scope](notes/theory/shaped-wall-grazing-notch.md)

**Can a reflecting material layer carry the full pressure history? (11 December, N-446).** A neutral collisionless slab matches both raw thermometers and the full 1.5-second pressure on a positive submicrometre collar below 400 W/m². Finite families of regular spectra fail on the fixed shaped guide when its measured flight-time rows detect the wall pressure. [Proof and scope](notes/theory/shaped-wall-ballistic-pressure-inflow.md)

**Can an electrical drive cycle maintain scalar equilibrium? (11 December, N-445).** On the stated weak torus a closed field cycle with zero mechanical momentum residual places at most 1.5 × 10⁻¹⁴ of integrated electric energy in the toroidal component. If charge is also pointwise mean-neutral and the normal electric field at the material is time-independent, the electric field vanishes. [Proof and scope](notes/theory/shaped-wall-dynamic-pressure-support.md)

**What changes when collisions scatter directions at fixed speed? (11 December, N-444).** A cold electron ball stays outside the thermal gain shell at every angular-scattering rate. At 19700/s a gas satisfying the deuteron thermometer and 600 W/m² heat cap needs at least 168433800 W/m² of integrated angular-moment divergence. [Proof and scope](notes/theory/shaped-wall-angular-diffusion-edge.md)

**Can inward pressure transport supply the curved cold layer? (11 December, N-443).** A cold inner annulus tracks the prescribed pressure locally. At the material, every smooth continuation of the centered grazing trace has a curvature-forced pressure gradient and fails harmonic force balance. [Proof and scope](notes/theory/shaped-wall-inflow-pressure-layer.md)

**Can a 20 micrometre cold edge pass the finite material heat test? (11 December, N-442).** At the specified positive electron target and a BGK rate of at least 19,700/s, the material receives over 967 J/m² in 1.5 s, against 900 J/m² allowed. No large-device limit is needed. [Proof and scope](notes/theory/shaped-wall-cold-edge-collision-clock.md)

**Can a toroidal angular-momentum distribution protect the shaped wall? (11 December, N-441).** A transmitted angular-momentum population meeting the 600 W/m² wall cap needs a gate-mean meridional pressure below 0.015 eV per core electron. An isotropic 15 keV core tensor gives over 1.75 TW/m² in the mechanical-momentum case. [Proof and scope](notes/theory/shaped-wall-toroidal-momentum-exposure.md)

**How much thermal relaxation can a cold edge hide from the wall? (11 December, N-440).** Under the measured thermal source and return conditions, a cold fuel-free edge must import pressure. In the first half micrometre and first second the mean clipped relaxation rate must be below 0.000039 per second. [Proof and scope](notes/theory/shaped-wall-spatial-electron-shielding.md)

**Can a curved field carry a nonuniform distribution invisible to pressure? (11 December, N-439).** In an axisymmetric toroidal vacuum guide a reacting gas changes actual one-way wall counts while preserving all stress and field moments under the stated angular construction. The shaped wall obstructs the same invariant. [Proof and scope](notes/theory/shaped-wall-curved-angular-transport.md)

**Can a reacting gas pass through zero pressure response during operation? (11 December, N-438).** A fueled gas crosses zero pressure response inside the gate. A local spatial crossing tracks exactly on a prescribed straight guide. A separate shaped-field gas attains arbitrarily small pressure error over 1.5 s and fails the hot-material test. [Proof and scope](notes/theory/shaped-wall-interior-pressure-crossing.md)

**Can the core meet its operating temperatures and survive direct material contact? (11 December, N-437).** Nearby D/T ratios retain every hot density and temperature floor, the same pressure and absorbed nuclear gain above 2.30. Their homogeneous continuation to the actual material gives over 8 TW/m² from electrons alone. [Proof and scope](notes/theory/shaped-wall-hot-core-thermometry.md)

**What can a graded or angular particle distribution change over the pulse? (11 December, N-436).** Graded fuel tracks the whole nominal hot pulse on a prescribed straight guide after physical preparation. A separate nonuniform kinetic–Maxwell gas preserves the full pressure tensor and changes local one-way tritium transport on the straight guide. [Proof and scope](notes/theory/shaped-wall-prepared-hot-pulse.md)

**Can a different hot fuel ratio reproduce the whole nominal burn pressure? (11 December, N-435).** A family with different D/T ratios tracks the nominal pressure on the shaped harmonic field for 1.5 s. The homogeneous material receives over 59 GW/m² from tritons. The simple changed-ratio preparation also misses the electron core floor. [Proof and scope](notes/theory/shaped-wall-hot-pressure-control.md)

**Can fuel and electron spectra cancel the next electromagnetic response together? (11 December, N-434).** On the actual curved hot rim, coupled deuterium and electron adjustments give a graded launch with zero current through second order and pressure tracking through third order. [Proof and scope](notes/theory/shaped-wall-graded-current-response.md)

**How accurately can a low-degree field protect the wide core? (11 December, N-433).** An open nominal core excludes an analytic current-bearing magnetic repair. With inert exterior mean and a wall tracking the core increment, a meridional polynomial needs degree at least 39 for 100 Pa accuracy throughout the wide core. [Proof and scope](notes/theory/shaped-wall-protected-core-continuation.md)

**Can moving tritons enter the buffer while pressure keeps tracking the burn? (11 December, N-432).** A nonuniform reacting gas tracks the nominal pressure throughout 1.5 s near the buffer on a prescribed straight guide. At the curved hot end a separate five-moment repair matches Maxwell and scalar pressure through second order. [Proof and scope](notes/theory/shaped-wall-controlled-pressure-transition.md)

**Which deformations preserve scalar magnetic equilibrium? (11 December, N-431).** A leafwise metric test characterizes scalar equilibrium in a deformed regular annulus. The actual wall excludes the tested purely radial deformations of toroidal circles. A smooth cylindrical layer supports less than 84 kPa under the stated field and radius limits. [Proof and scope](notes/theory/shaped-wall-magnetic-conjugacy.md)

**Can a preloaded magnetic field respond to the first rise in core pressure? (11 December, N-430).** An initially current-carrying field still fails at ignition for a passive exterior on a stationary conducting vessel with zero initial electric field and the stated finite-current bounds. [Proof and scope](notes/theory/shaped-wall-magnetic-pressure-production.md)

**Can the protected core meet a tritium-free buffer directly? (11 December, N-429).** The nominal gas sends more than 1.23×10²⁵ tritons per square metre per second across a stationary surface. A sharp tritium-free buffer conflicts with this trace, and a smooth adjoining layer must carry some transmitted fuel. [Proof and scope](notes/theory/shaped-wall-core-tritium-transmission.md)

**Can thermal relaxation supply the missing returning particles? (11 December, N-428).** On the complete electron return paths in the tested 80 µm layer, the required renewed moment exceeds 239,000 J/m³. The allowed thermal source and peak heat limit supply less than 566 J/m³ at any collision rate. [Proof and scope](notes/theory/shaped-wall-thermal-return-aperture.md)

**Which plasma outside the hot core must produce scalar pressure? (11 December, N-427).** A collisionless exterior fails independently of its spectra and initial loading. A fuel-free thermal relaxation exterior needs an average integrated dose above 0.286 over the nominal 1.5 s gate. [Proof and scope](notes/theory/shaped-wall-exterior-pressure-production.md)

**Can the transported wall spectra sustain exact pressure in an open layer? (11 December, N-426).** The implemented two-endpoint spectra fail exact scalar force balance on every positive-thickness collar and every open pulse subinterval. The separate closed loading also fails on each fixed local collar at sufficiently large dilation. [Proof and scope](notes/theory/shaped-wall-pressure-clock-rigidity.md)

**Can initial particles supply the changing material pressure? (11 December, N-425).** A closed collisionless gas supplies the wall history from initial data alone at less than 425 W/m². Its programmed particles cost below 258 J/m² of wall area and have individual energies above 2×10¹⁹ eV. [Proof and scope](notes/theory/shaped-wall-kinetic-annular-extension.md)

**Can a static electric sheath remove the conflicting returns? (11 December, N-424).** For the fixed tested spectra, monotone distance sheaths of either sign still admit incompatible returns at large finite dilation. Bounded space charge also excludes a sign-changing distance sheath through the first 3 nm under the stated gas measurements. [Proof and scope](notes/theory/shaped-wall-electrostatic-edge-barrier.md)

**How much of the late electron population must be renewed? (11 December, N-423).** Complete returns through an 80 µm gas layer require more than 239 kJ/m³ of regenerated electron kinetic energy at the material for each fixed smooth trace at sufficiently large finite dilation. [Proof and scope](notes/theory/shaped-wall-return-averaging.md)

**Can the transported layer also satisfy the magnetic force at the material? (11 December, N-422).** The transported positive layer can keep pressure, charge and current gradients zero at the material throughout 1.5 s, with incidence below 480 W/m² and fixed species counts and kinetic energies. [Proof and scope](notes/theory/shaped-wall-pressure-matched-edge.md)

**Can a kinetic gas carry the wall spectra for the full finite burn? (11 December, N-421).** A positive collisionless gas in a nonzero layer of the actual shaped wall realizes the entire 1.5 s material history under 475 W/m². The required initial data, inner inflow and signed transfer are identified. [Proof and scope](notes/theory/shaped-wall-transported-thermal-edge.md)

**What do returns reveal above a positive thermal background? (11 December, N-420).** In the specified 3 µm gas neighborhood, 4 ps of rising pressure exclude every fixed heat-admissible repair at sufficiently large finite dilation. Returning 125 eV electrons reveal the rate, and a second population tests it. [Proof and scope](notes/theory/shaped-wall-returning-thermal-floor.md)

**Can the edge carry a positive thermal background? (11 December, N-419).** A strictly positive D/e trace tracks the 1.5 s burn with constant counts and energies and under 472 W/m² incident power. It equals its own matched thermal state throughout a grazing strip and at all sufficiently high energies. [Proof and scope](notes/theory/shaped-wall-grazing-thermal-trace.md)

**Can returning particles realize those wall spectra? (11 December, N-418).** The fixed-energy trace has an empty energy band and a falling maximum on a different band. A locally occupied thermal gas cannot realize that exact history at any admissible relaxation schedule. A separate 20 m test gives over 860 W/m² even with the gap populated. [Proof and scope](notes/theory/shaped-wall-returning-trace-gap.md)

**Which wall spectra track the burn at fixed particle energy? (11 December, N-417).** Explicit D/e spectra follow the full nominal pressure curve with fixed counts and fixed kinetic energy for each species. Each thermometer stays below 100 eV and the gross material flux below 470 W/m². [Proof and scope](notes/theory/shaped-wall-conservative-edge-trace.md)

**What reaches the wall when local thermal targets vary? (11 December, N-416).** The tested density and pressure interval guarantees a thermal electron component carrying over 11850 J/m³. Through 21 cm at unit minimum relaxation it produces more than 932 J/m² in 1.5 s, even when the temperature and density vary. [Proof and scope](notes/theory/shaped-wall-variable-target-refill.md)

**Can the dense cold fuel supply the missing reactions? (11 December, N-415).** The original dense homogeneous cold buffer produces fewer than 4.35 × 10¹⁰ D–T events per cubic metre in 1.5 s. Even admitting all possible transition births, the specified fuel-rich shaped layout has gain below 1.583 at uniform endpoint pressure. [Proof and scope](notes/theory/shaped-wall-cold-fuel-yield.md)

**Which core volumes can pay for a pressure-loaded vessel? (11 December, N-414).** The fuel-separated layout has absorbed gain below 1.534 on every prefix through 1.5 s at equal pressure. A wider protected core clears 1.935 at the endpoint, but its direct buffer continuation fails the 100 eV edge test. [Proof and scope](notes/theory/shaped-wall-exterior-burn-budget.md)

**Can a gyrotropic bridge connect hot fuel to a tritium-free buffer? (11 December, N-413).** Under the stated kinetic sources, smooth maintained gyrotropy forces each species to be radial and spatially constant on every connected open region of the sufficiently weak shaped guide. A bridge between the two tritium counts must break this symmetry. [Proof and scope](notes/theory/shaped-wall-homogeneous-buffer-rigidity.md)

**Can one beam direction avoid the surface of a torus? (11 December, N-412).** Every fixed direction meets an outward cone with cosine above 0.8 on more than 5.9% of a sufficiently weak shaped torus. The specified fast population crossing a 120 μm layer exceeds the material limit even with one percent angular deficit. [Proof and scope](notes/theory/shaped-wall-toroidal-normal-coverage.md)

**How much thermal refill reaches material next to the buffer? (11 December, N-411).** With the fixed D/e target through the last 16 mm, tracking the hot pressure without inward pressure supply sends over 949 J/m² to material in 1.5 s against the 900 J/m² limit, for arbitrary launch angles. [Proof and scope](notes/theory/shaped-wall-pressure-driven-refill.md)

**Can an electric field deflect the buffer particles in time? (11 December, N-410).** With electric field up to 100 MV/m and magnetic field up to 5.2 T, the original buffer still delivers over 565000 J/m² by four microseconds across the specified 350 m layer. The duration test survives a wall limit averaged over the entire 1.5 s when at least 0.16% of the wall has the stated transmission. [Proof and scope](notes/theory/shaped-wall-bounded-electric-flight.md)

**Can a radial buffer carry the required pressure with slower particles? (11 December, N-409).** Any radial fuel-free D/e buffer conserving kinetic energy and tracking the full core pressure must carry fast particles near ignition. An exposed thin transmitting layer receives more energy than the specified wall allows under the stated field, curvature and survival bounds. [Proof and scope](notes/theory/shaped-wall-buffer-energy-defect.md)

**Can a shorter burn rescue the transmitting buffer? (11 December, N-408).** The nominal core alone needs more than 0.2494 s to reach absorbed breakeven. An assembly exposing the controlled buffer to the stated transparent collar fails at every duration under the early fuel-overlap and emitting-area bounds, including when its transition burns. [Proof and scope](notes/theory/shaped-wall-buffer-gain-duration.md)

**What reaches the material from the controlled buffer? (11 December, N-407).** A transparent interface cannot join the radial buffer to the canonical slab. A fully covering transmitting layer up to 350 m thick under the stated field and curvature bounds delivers over 577000 J/m² by four microseconds at unit relaxation. [Proof and scope](notes/theory/shaped-wall-buffer-transmission.md)

**Can canonical harmonics support the late pressure? (11 December, N-406).** Under 600 W/m² and 100 eV thermometry, the three measured species carry less than 604500 Pa for any convex mixture of individually occupation-capped single harmonics. An ash-free 637000 Pa trace costs over 666 W/m². [Proof and scope](notes/theory/shaped-wall-harmonic-density-ceiling.md)

**Can a stationary plasma carry less wall power than the gyrotropic optimum? (11 December, N-405).** A tangential canonical-momentum harmonic lowers electron incidence below the gyrotropic minimum in the stated bounded search while preserving density, current and scalar pressure in the whole planar slab. Selected smooth neutral preparations also attain the stated material operating range. [Proof and scope](notes/theory/shaped-wall-canonical-harmonic.md)

**Can a fuel-free interior track the core for the full pulse? (11 December, N-404).** The nominal reacting hot pressure increases and stays below 955137 Pa through 1.5 s. The fuel-free interior buffer has pressure capacity above 959000 Pa and follows the actual core exactly over the entire gate with a finite nonnegative scattering rate. [Proof and scope](notes/theory/shaped-wall-full-buffer-tracking.md)

**How many electron directions require compensation between populations? (11 December, N-403).** For a tangentially symmetric pair the section stress never exceeds its material value exactly when the perpendicular tangential momentum is at most √3 times the normal momentum. At the ash-free launch more than 15% of electrons must lie outside this angular cone under the wall limits. [Proof and scope](notes/theory/shaped-wall-depth-safe-directions.md)

**Which spectra satisfy the normal-stress tests at all depths? (11 December, N-402).** Two depth probes can reject every spectrum in a class even when no single probe rejects it. A separate smooth nongyrotropic spectrum passes every planar normal-stress comparison at the initial pressure under 596 W/m². [Proof and scope](notes/theory/shaped-wall-depth-duality.md)

**What does a deeper cut measure in the paired cold ions? (11 December, N-401).** Within 0.90 μm of the wall the inward-moving quarter of each cold ion population already requires more than 0.103 Pa·s of additional impulse over the gate. If D–T recoil supplies it, its alphas deliver over 3.786 MJ/m² against the 900 J/m² allowance. [Proof and scope](notes/theory/shaped-wall-deep-skipping-stress.md)

**Can cold ion orbits repair the first normal-stress discrepancy? (11 December, N-400).** Changing the cold ions at fixed pressure and electron density can pass the necessary normal-stress test in the first nanometres under the material limits. The result concerns the selected inner section. [Proof and scope](notes/theory/shaped-wall-skipping-ion-trace.md)

**Can reacting fuel supply the force without overheating the wall? (11 December, N-399).** Maintaining the dense belt on the current-free shaped guide would deliver more than 5604 J/m² from first alpha impacts. The 1.5-second operating condition allows 900 J/m². The native finite-pulse predicate fails under the stated transport and trace inputs. [Proof and scope](notes/theory/shaped-wall-alpha-recoil-incidence.md)

**How much force does the maintained dense belt need on the curved wall? (11 December, N-398).** At large finite dilation the 1.5-second pulse needs more than 0.00014 Pa·s of inward impulse per square metre of material in its outermost 1.7 nm. This includes time-dependent pressure-matching weights and unobserved interior populations. [Proof and scope](notes/theory/shaped-wall-curved-belt-momentum.md)

**Can time averaging hide the difference in core and outer pressure? (11 December, N-397).** For the originally prepared exterior with the specified spatial and exposure bounds, the single gate-integrated wall heat measurement already rules out sustained scalar equilibrium. The pressure estimate includes all species and permits short high-scattering episodes. [Proof and scope](notes/theory/shaped-wall-integrated-incidence.md)

**What is the wall density ceiling with arbitrary electron directions? (11 December, N-396).** The measured 100 eV and 600 W/m² ceilings imply fewer than 6 × 10²² electrons/m³ averaged over the wall. This caps measured D/T/e pressure below 1.923 MPa. A positive spectrum realizes 1.775 MPa under 596 W/m². [Proof and scope](notes/theory/shaped-wall-wall-count-capacity.md)

**Does the dense wall spectrum have enough pressure capacity for the core? (11 December, N-395).** The stated homogeneous reacting core stays within the dense spectrum’s instantaneous pressure capacity through the 1.5-second gate under the hypotheses of the note. [Proof and scope](notes/theory/shaped-wall-core-pressure-window.md)

**Can conserved momenta continue the measured wall belt? (11 December, N-394).** In a flat 5 T guide, wall-connected electrons 1.63 nm inside the gas supply more normal stress than all particles at the wall. Maintaining this trace for 1.5 s also exhausts the available momentum in the stated collisionless current-free slab. [Proof and scope](notes/theory/shaped-wall-canonical-belt.md)

**Does the dense angular belt survive magnetic rotation? (11 December, N-393).** Continuing the dense wall belt by the material normal into the first 0.1 μm of gas produces mean gross incidence above 1480 W/m² collisionlessly and above 695 W/m² at the nominal collision rate. This includes weak shaping at each fixed minor radius of at least 1 mm. [Proof and scope](notes/theory/shaped-wall-dense-belt-evolution.md)

**How many cold electrons can reach the wall within its power budget? (11 December, N-392).** At a 636 kPa readout a gyrotropic electron trace requires over 79900 Pa of ash. With at most 10000 Pa of ash, more than 11% of electrons must lie outside every gyrotropic subpopulation. Positive wall spectra with variable angular width reach 1.4 MPa under 539 W/m². [Proof and scope](notes/theory/shaped-wall-gyrophase-density.md)

**How much of the vessel lies inside the low-transform core? (11 December, N-391).** An additional invariant torus of transform 5√2/64 encloses over 20% of the vessel. Winding on each circuit inside it is below 0.12, while the original two marked surfaces keep their transforms above 1/8. [Proof and scope](notes/theory/shaped-wall-vacuum-return.md)

**Can rapid changes in scattering hide regenerated pressure? (11 December, N-390).** For the measured bounds on target temperature, density and drift, arbitrary changes in scattering leave wall pressure below 597000 Pa at the required incidence. The reacting core exceeds 636000 Pa near the declared gate. [Proof and scope](notes/theory/shaped-wall-grazing-envelope.md)

**Can scattered patches hide pressure from averaged wall diagnostics? (11 December, N-389).** With controlled spatial variation in the scattering rate the original prepared exterior and protected core cannot match pressures. For a bounded total exposure even diagnostics averaged over the full wall and 1.5 s gate give under 484001 Pa outside and over 533000 Pa in the core. [Proof and scope](notes/theory/shaped-wall-spatial-collar.md)

**What must a gain of 1.69 register at the wall or in the field? (11 December, N-388).** A separated loading with energetic reservoirs over at least 56% of the vessel requires more than 7742 J/m³ in combined traction change, electric storage and exported energy. In the closed harmonic guide a measured gate pressure at most 482270 Pa caps gain below 1.676. [Proof and scope](notes/theory/shaped-wall-burn-gain-traction.md)

**How much of the vessel must compensate for missing reactions? (11 December, N-387).** With 50% ordinary hot gas, 0.3% fuel exchange and rate ramp, and 49.7% inactive gas, the core pressure accelerates over 5600 Pa/s² faster than the vessel mean. This excludes maintained scalar equilibrium at every size for the specified loading and boundary conditions. [Proof and scope](notes/theory/shaped-wall-global-ignition-balance.md)

**Can a time-dependent scattering rate make the buffer follow the burn? (11 December, N-386).** A fuel-free interior gas follows the actual burning-core pressure for at least 0.23 s. For the original reacting exterior in the prescribed harmonic guide, every time-dependent rate uniform across the collar fails the full 1.5 s pressure and wall tests under the stated scale conditions. [Proof and scope](notes/theory/shaped-wall-synchronized-buffer.md)

**How large can a region without reacting fuel be? (11 December, N-385).** At unit scattering rate, a tritium-free ball of radius 2.00 × 10⁹ m or greater cannot balance the reacting core under the stated launch conditions. The geometric constant for a ball is sharp among positive tensors with the prescribed trace cap. [Proof and scope](notes/theory/shaped-wall-fuel-buffer-geometry.md)

**How much pressure acceleration can a cold region supply? (11 December, N-384).** A buffer containing an interior ball of radius 10¹⁰ m cannot preserve scalar equilibrium through ignition in the stated cold or fuel-separated model. The estimate permits arbitrary angular structure and spatially varying relaxation with initial core rate at most twice per second. [Proof and scope](notes/theory/shaped-wall-fuel-buffer-curvature.md)

**Can separated fuels start with the same pressure and heating everywhere? (11 December, N-383).** A neutral loading on the shaped vessel matches initial pressure and its first time derivative everywhere. The hot core and a fuel-separated plateau then differ in pressure acceleration by over 676,000 Pa/s². In a prescribed field the gross electron incidence exceeds 632 W/m² by 2.5 ns. [Proof and scope](notes/theory/shaped-wall-staged-pressure-production.md)

**Can changing the scattering rate repair the reacting launch? (11 December, N-382).** Near equal mixing in the smooth fuel transition, fusion between hot deuterons and cold tritons alone raises pressure by more than 1.94 MPa/s. This excludes maintained scalar equilibrium at every nonnegative scalar relaxation rate with the stated interior launch traces. [Proof and scope](notes/theory/shaped-wall-mixed-fuel-ignition.md)

**How quickly do the core and the outer plasma separate in pressure? (11 December, N-381).** The repaired pulse begins with uniform pressure. At the specified unit relaxation rate the outer gas gains over 479,050 Pa/s and the hot core gains less than 315,102 Pa/s. An evolving Maxwell field with the stated initial data cannot maintain scalar force balance through ignition. [Proof and scope](notes/theory/shaped-wall-initial-pressure-split.md)

**Does the weak low-power pulse survive thermal relaxation and fusion? (11 December, N-380).** In the prescribed guide, restoring the specified complete thermal relaxation and D–T reaction channel to the repaired exterior takes the characteristic solution above 729 W/m² by 1 ns, against its 600 W/m² material cap, at sufficiently large shell momentum and dilation. [Proof and scope](notes/theory/shaped-wall-reacting-weak-wall-refill.md)

**What happens to wall heat if smoothness at grazing is relaxed? (11 December, N-379).** An exact weak collisionless history for the prescribed magnetic guide can start from the repaired two-beam family and keep wall power below 600 W/m² for any fixed finite gate at sufficient energy and dilation. The associated collar moments can approximate the prescribed pressure and temperatures. [Proof and scope](notes/theory/shaped-wall-weak-angular-pulse.md)

**Can retuning the beam axes and weights evade the launch test? (11 December, N-378).** For a compact family of repaired angular spectra with a uniformly positive average second pitch coefficient, retuning the weights and axes as the shaping changes cannot produce smooth launches on arbitrarily weak members. A nonzero helical mode detects the discrepancy. [Proof and scope](notes/theory/shaped-wall-phase-pair-obstruction.md)

**Can collisions rescue the repaired beams at ignition? (11 December, N-377).** The repaired two-beam loading also fails smooth Maxwell–BGK launch under the stated initial field and specular wall conditions. The argument admits a smooth positive common relaxation rate and unrestricted later angles. [Proof and scope](notes/theory/shaped-wall-bgk-grazing-launch.md)

**Can opposite gas drifts suppress returning electrons? (11 December, N-376).** Electron gains with the specified very cold proper temperature and bulk speeds of 92.5–93.5 km/s, in arbitrary directions, force mean gross wall incidence above 845 W/m² on sufficiently weak members. The gain measurement need extend only 1.5 nm into the gas. [Proof and scope](notes/theory/shaped-wall-emitted-wall-returns.md)

**Which fixed angular prescriptions admit a smooth launch? (11 December, N-375).** Every fixed nonisotropic analytic angular law depending on wall position through its normal and shared by one species over an open momentum band fails as a smooth collisionless launch on sufficiently weak members. This includes positive mixtures of repaired lobes. [Proof and scope](notes/theory/shaped-wall-grazing-launch-holonomy.md)

**How many localized coils can reproduce the repeated guide? (11 December, N-374).** Exact filament generation of the prescribed guide requires at least 1,013,916,310 linked current loops unless one conductor spans more than √3 times the major radius. At the four-metre scale, 70 kilometre-wide current packages matching the guide within 0.1 T require more than 1.38 × 10²⁹ A m. [Proof and scope](notes/theory/shaped-wall-repeated-coils.md)

**Can the repaired two-beam preparation start a pulse? (11 December, N-373).** The repaired beams cannot start a smooth collisionless pulse of any positive duration on the sufficiently weak shaped wall, for every degree and orientation. A zero in the launch spectrum would propagate along a straight line trapped on the compact material. [Proof and scope](notes/theory/shaped-wall-resonant-grazing-launch.md)

**Does the material admit a local continuous isometry? (11 December, N-372).** On sufficiently weak members of the actual shaped family, intrinsic curvature and its gradient exclude a nonzero local Killing field on any open part of the wall. A source-free grazing trace with the stated persistent symmetry therefore excludes nonconstant single tangent-axis profiles in the tested class. [Proof and scope](notes/theory/shaped-wall-intrinsic-killing-obstruction.md)

**How does angular convexity affect force at a curved wall? (11 December, N-371).** For a reversal-even gas, convexity of its pressure-weighted angular density as a function of tangential momentum direction forces either a scalar-force error on an elliptic wall patch or isotropic stress there. At the operating pressure the resulting whole-wall mean is at least 495 kW/m² on sufficiently weak members. [Proof and scope](notes/theory/shaped-wall-convex-angular-pressure.md)

**Does a low wall flux force the gas to have small drift? (11 December, N-370).** Two cold neutral layers with zero current and opposite bulk drifts leave less than 0.00007 W/m² in any common electron gain profile. A separate moving material population exceeds 100 m/s in momentum per rest-mass density with incident power below 597 W/m². [Proof and scope](notes/theory/shaped-wall-opposite-bulk-drifts.md)

**What can rotating two particle populations achieve? (11 December, N-369).** Two rotated populations give a smooth angular loading below 597 W/m². The first fails scalar force balance at the actual curved wall. A revised loading matches that force there and requires infinitely many angular harmonics at all but countably many times of a smooth collisionless pulse. A Chern-class argument gives the same degree obstruction for nonconstant finite-degree grazing laws that depend on position only through the wall normal. [Proof and scope](notes/theory/shaped-wall-rotation-orbits.md)

**Can the tuned magnetic collar keep scalar force balanced? (11 December, N-368).** Every fixed nonconstant common angular aperture in the tuned collisionless collar fails a finite scalar-pressure derivative on the actual curved wall at every size. For any chosen finite derivative order, a different positive aperture passes all tests up to that order. [Proof and scope](notes/theory/shaped-wall-fixed-size-collar-rigidity.md)

**How much angular detail does a low-power wall require? (11 December, N-367).** At the operating pressure and power cap, a positive aggregate angular polynomial of degree at most 1,313,269 cannot carry the measured wall trace. The shellwise exclusion reaches degree 1,412,945. Smooth collisionless grazing traces of uniformly finite degree are stationary geodesic integrals on the torus. [Proof and scope](notes/theory/shaped-wall-angular-degree.md)

**What can short grazing flights determine about angular wall spectra? (11 December, N-366).** On the sufficiently weak shaped guide, short collisionless flights force a continuous wall spectrum symmetric about the material normal to be constant on a band of grazing angles. Analyticity in pitch then forces isotropy and over 104 MW/m² at the operating pressure. [Proof and scope](notes/theory/shaped-wall-glancing-pitch-rigidity.md)

**Can slow electrons refill the wall flux in a submicrometre gas layer? (11 December, N-365).** On sufficiently weak original members, a 0.83 micrometre gas layer with the stated cold raw particle readings and slow total flow forces more than 610 W/m² over the full 1.5 s gate. Electrons below 0.32 eV suffice independently of the initial angular distribution. [Proof and scope](notes/theory/shaped-wall-magnetized-wall-refill.md)

**Which wall distributions can sustain constant pressure in a spherical billiard? (11 December, N-364).** In a stationary field-free ball, uniform volume pressure fixes the reversal-even angular trace and excludes the wall-power cap. An exactly self-consistent, low-power, isobaric open spherical collar shows why extending the pressure condition to the interior matters. [Proof and scope](notes/theory/shaped-wall-spherical-billiard-rigidity.md)

**Can particles at grazing cancel the material force error? (11 December, N-363).** An exact kinetic collar with nonzero grazing population has zero material force and zero current gradient. The first chosen distribution fails the next scalar force derivative at every size. A second can match it, but every fixed nonconstant angular profile of the stated family fails on sufficiently dilated copies. [Proof and scope](notes/theory/shaped-wall-grazing-pressure-collar.md)

**Can narrow particle beams stay confined at fixed minor radius? (11 December, N-362).** For every fixed finite pulse and minor length at least 1 mm, sufficiently weak original members retain the collisionless hot-core and cold-wall readouts in the prescribed guide. The excursion estimate permits arbitrarily many specular returns. [Proof and scope](notes/theory/shaped-wall-characteristic-aperture.md)

**Do averaged edge temperatures still rule out a thermal electron gas? (11 December, N-361).** Even with varying electron drift and only ratios of whole-gate pressure and density means, one electron rest frame with a radial distribution requires gross incidence above 920 W/m² at the operating pressure. Ion directions may vary freely under the stated temperature budgets. [Proof and scope](notes/theory/shaped-wall-thermal-wall-mixtures.md)

**Can the curved wall population produce its own magnetic field? (11 December, N-360).** A positive-width stationary Vlasov–Maxwell collar realizes the low-power material distributions with its own magnetic field. At a convex patch the scalar pressure derivative times the minor length exceeds 432587 Pa in magnitude while the wall current vanishes. [Proof and scope](notes/theory/shaped-wall-ampere-collar-continuation.md)

**How quickly do collisions refill the incoming wall directions? (11 December, N-359).** In the dense cold D/e preparation, energy-conserving relaxation at one inverse second forces wall incidence above 750 W/m² at 3 ns on sufficiently weak or dilated members under the specified clearance. A separate 0.63 m source measurement tests arbitrary pre-existing angles. [Proof and scope](notes/theory/shaped-wall-collisional-wall-refill.md)

**Can separately drifting thermal species support the cold wall? (11 December, N-358).** Wall-tangent species drifts allow less than 18.47 Pa of mean proper thermal pressure at 600 W/m² when each population is isotropic in its own rest frame and the electron gas has one such frame. With material-frame edge thermometry under the stated 100 eV cap, a single isotropic electron rest population also excludes D/T ions with arbitrary angular distributions. [Proof and scope](notes/theory/shaped-wall-drifting-thermal-wall.md)

**Can a distribution avoid grazing and carry the wall pressure? (11 December, N-357).** A neutral, smooth stationary test-particle collar on the actual curved wall can have low incident power and vanish near grazing. Its interior current has a nonzero normal derivative at the material, which rules out a self-consistent realization with the prescribed harmonic field. [Proof and scope](notes/theory/shaped-wall-transverse-wall-population.md)

**How much of the wall plasma can have isotropic thermal pressure? (11 December, N-356).** At the qualifying 600 W/m² readout, more than 99.93% of kinetic trace must lie within 3.59 degrees of the tangent plane. Even an isotropic angular subpopulation can supply less than 0.01789% of the total trace pressure. The bounds allow arbitrary angular distributions elsewhere. [Proof and scope](notes/theory/shaped-wall-angular-budget.md)

**Do local collisions change the curved-wall verdict? (11 December, N-355).** Independent of the local collision rate, gyrotropic material traces of all participating populations through an operating interval force isotropy on a certified patch. With the specified neutral semiclassical wall, its contribution alone places the whole-wall mean gross incidence above 1144 W/m². [Proof and scope](notes/theory/shaped-wall-paired-grazing.md)

**What can the distribution at a specular wall sustain? (11 December, N-354).** On the original harmonic guide, a smooth collisionless trace gyrotropic only at the wall throughout an interval must be isotropic there. The qualifying operating point exceeds 104 MW/m². An endpoint test also excludes certain pulses with gyrotropy only in the time-averaged even distribution. [Proof and scope](notes/theory/shaped-wall-grazing-gyrotropy.md)

**Where the reacting core loses force balance (11 December, N-353).** In the reacting N-346 pulse, peak radial stress divergence times minor length exceeds 62.8 kPa for thermal pressure alone. The force after time averaging over 1.5 s still exceeds 29.2 kPa on that scale. Both bounds are independent of the major radius. [Proof and scope](notes/theory/shaped-wall-minor-radius-force.md)

**How much departure from gyrotropy does the curved wall require? (11 December, N-352).** On a positive fraction of the original wall the 600 W/m² mean gross cap requires a quantitative departure from gyrotropy in the normal stress or in the kinetic transport derivative. The curvature scale enters explicitly, so a bound on distribution values alone cannot test this condition. [Proof and scope](notes/theory/shaped-wall-gyrotropic-wall-residual.md)

**Which distributions can reflect from the original curved wall? (11 December, N-351).** For the sufficiently weak fixed shaped-wall family, smooth specular evolution with a population gyrotropic in a wall collar at one time forces isotropy of its wall trace. With all charged populations of this form and the stated neutral semiclassical wall law, the original harmonic scalar-pressure branch exceeds the 600 W/m² gross wall limit. [Proof and scope](notes/theory/shaped-wall-gyrotropic-wall-compatibility.md)

**A cold kinetic wall at constant scalar pressure (11 December, N-350).** A neutral current-free collisionless slab has scalar pressure 480652.9902 Pa, hot core readings and two cold walls below 600 W/m². Rotating the reservoirs onto the actual marked guide gives the same initial readouts. Starting the selected reaction separates the hot and cold pressure derivatives and excludes maintained scalar equilibrium for that loading. [Proof and scope](notes/theory/shaped-wall-gyrotropic-isobaric-slab.md)

**How small can vertical stress be on the shaped wall? (11 December, N-349).** On sufficiently weak members of the actual shaped family there are positive divergence-free tensors with constant scalar pressure and arbitrarily low normal wall stress. At 480.65 kPa one example has vertical stress below 0.02 Pa throughout the inner 0.60 minor radii. [Proof and scope](notes/theory/shaped-wall-stationary-stress.md)

**Which flux can replace thermal fuel pressure at ignition? (11 December, N-348).** Any angular distribution on an undriven cut with vanishing trace flux and fixed boundary traction has an ignition obstruction under the selected reaction. At the nominal event count the thermal trace debit exceeds 1,550 J/m³ per hot volume. Ordinary signed kinetic-energy flux alone does not determine the trace flux. [Proof and scope](notes/theory/shaped-wall-kinetic-trace-ignition.md)

**Can particles carry the ideal surface current? (11 December, N-347).** The sharp N-330 field needs over 994,000 A/m of surface current. Full kinetic scalar pressure excludes massive singular carriers on any slice. A separate curvature test excludes a time-dependent carrier sheet when the actual bulk normal traction matches the prescribed jump. [Proof and scope](notes/theory/shaped-wall-kinetic-surface-stress.md)

**Closing the rotating thermal layer around a reacting core (11 December, N-346).** The closed shaped-wall pulse matches initial core and collar pressures, carries ordinary layer current and reaches an absorbed gain of at least 1.69 in 1.5 s. Loss of thermal fuel forces a negative normalized equilibrium virial after ignition, below −1470 Pa at the gate. Including fast charged products gives the opposite sign there. The launch derivative excludes uninterrupted static equilibrium at any finite size admitting this preparation and its smooth evolution. [Proof and scope](notes/theory/shaped-wall-reacting-trace-arc.md)

**A kinetic wall test with unrestricted wall pressure anisotropy (11 December, N-345).** On the fixed harmonic guide a 600 W/m² mean wall cap excludes a stationary state even with anisotropic wall stress if the specified hot core has vertical stress at least 0.3% of its scalar pressure. At the stated endpoint pressure and inventory bounds a 1.5 s pulse with an isotropic core requires a minor length above 135.5 km. [Proof and scope](notes/theory/shaped-wall-kinetic-wall-impulse.md)

**A thermal layer matching both tilted field vectors (11 December, N-344).** One finite planar D/T/e equilibrium realizes both prescribed field vectors at its cuts, exact scalar force balance and the hot core floors. Its outer cut stays below 0.002 keV and 0.02 W/m². Its ideal potential energy is minimal for the stated slab displacements. [Proof and scope](notes/theory/shaped-wall-thermal-trace-arc.md)

**A stationary current between two genuine thermal reservoirs (11 December, N-343).** A neutral D/T/e layer connects the full hot and cold relativistic spectra with measured scalar pressure in exact force balance. A finite outer cut has incidence below 1 W/m². The two magnetic end strengths are attained asymptotically with a fixed direction. [Proof and scope](notes/theory/shaped-wall-trace-thermal-equilibrium.md)

**How thin can a current layer be under scalar pressure balance? (11 December, N-342).** With the measured nominal hot and cold moments, a stationary planar scalar equilibrium needs more than 1.1 mm even if its particle stress is anisotropic. An exactly gyrotropic layer would have to supply over 32 Pa (T m)² of the wall fourth moment from particles above 2 TeV under the 600 W/m² gross bound. [Proof and scope](notes/theory/shaped-wall-thermal-moment-width.md)

**Which higher angular harmonics can carry a stationary current? (11 December, N-341).** In the original fixed vacuum guide, a source-free population with isotropic even angular distribution cannot sustain a hot core and cold edge on any open time interval with zero electric field and a specular wall. The proof allows arbitrary odd angular harmonics. [Proof and scope](notes/theory/shaped-wall-odd-angular-rigidity.md)

**How first exits certify finite thermal transport (11 December, N-340).** Certified first-exit probabilities can imply thermal-energy and inventory limits at every radius and time. For the stated fuel reserve, a conservative loss-only estimate leaves 0.5% uncompensated first-exit allowance. Returning particles and arrivals allow more first exits at the same net loss. [Proof and scope](notes/theory/shaped-wall-finite-first-passage.md)

**Can an angular dipole carry plasma current on the original wall? (11 December, N-339).** The original wall and each original magnetic mark have no nonzero tangent ambient conformal field. A neutral gas on the specular equipotential wall with electrostatic force and at most angular dipoles cannot sustain a dipolar plasma current on any positive interval under the specified source law. [Proof and scope](notes/theory/shaped-wall-conformal-current.md)

**A hot toroidal equilibrium and the current enclosed by its core (11 December, N-338).** A smooth axisymmetric solid torus has an isotropic hot core, below 0.035 keV at the material wall, less than 491 W/m² incident power and an all-time orbit bound. Every regular meridian encloses plasma current, exceeding 2.24 × 10¹⁴ A at the hot-core boundary. [Proof and scope](notes/theory/shaped-wall-affine-thermal-torus.md)

**An isotropic kinetic slab and an unstable round cylinder (11 December, N-337).** An exact finite slab meets the magnetic and thermal end conditions, has isotropic pressure and minimizes the ideal potential energy. A 600 W/m² cap forces its width above 46 million m. The filled cylindrical version has an ideal interchange instability. [Proof and scope](notes/theory/shaped-wall-affine-thermal-current.md)

**The trace pressure of the two-momentum front fails scalar equilibrium (11 December, N-336).** Two interior cuts of the exact planar D/T/e front differ by more than 100 Pa in scalar normal traction. A divergence-free scalar fit to a specified square prism must change its measured face tractions by more than 100/3 Pa somewhere. [Proof and scope](notes/theory/shaped-wall-thermal-scalar-stress.md)

**Why two planar momentum populations cannot follow the shaped interface (11 December, N-335).** The two cutoff populations cannot keep their prescribed form on any open patch of the actual curved interface through a collisionless pulse, even with variable weights, directions and offsets. Principal curvature gives a quantitative lower bound on the kinetic residual coefficient. [Proof and scope](notes/theory/shaped-wall-kinetic-momentum-symmetry.md)

**Which endpoints survive on a filled kinetic cylinder? (11 December, N-334).** A sufficiently broad cylinder realizes the 5 T axis and both prescribed wall-field components, with edge temperatures below 0.020 keV and gross incidence below 27 W/m². Exact zero enclosed current forces zero rotation on its circular marks. [Proof and scope](notes/theory/shaped-wall-cylindrical-thermal-pedestal.md)

**A reacting current layer on the actual curved vessel (11 December, N-333).** A sufficiently dilated curved pulse reaches absorbed gain 1.69 over 1.5 s. Its thermal current layer fails scalar force balance throughout that same interval, even after time averaging. Retained products independently give more than 34 kPa excess mean pressure at the gate. [Proof and scope](notes/theory/shaped-wall-evolving-thermal-pedestal.md)

**A thermal transition at the stable field orientation (11 December, N-332).** Two canonical momenta and a neutral cold population give an exact planar current layer at the stable branch's end fields. The same slab meets the nominal hot floors, keeps all three edge temperatures below 0.020 keV and limits gross wall incidence to less than 27 W/m². [Proof and scope](notes/theory/shaped-wall-reflected-thermal-pedestal.md)

**How much power reaches the stable liner? (11 December, N-331).** On the curved 15 keV sharp launch, 195–255 keV tritons exceed 800 W/m² of gross incidence within 9.1 ns across gaps up to 19.05 mm. Shorter pulses cannot repay startup under the stated reaction and inventory bounds. Every pulse duration fails the operating specification. [Proof and scope](notes/theory/shaped-wall-finite-gap-triton-dose.md)

**A stable positive clearance on the actual shaped vessel (11 December, N-330).** At the third tilt, one positive liner clearance independent of sufficiently weak shaping preserves the two marks, 5 T guide, 480.65 kPa pressure and full-device ideal stability. For a full thermal launch under the stated rate and density bounds, no pulse duration gives both literal vacuum and absorbed break-even. [Proof and scope](notes/theory/shaped-wall-uniform-tilted-collar.md)

**Which tilts stabilize the entire cylindrical spectrum? (11 December, N-329).** At the nominal pressure, a rotation of one over the square root of six admits a 19 mm cylindrical liner gap. A second rotation admits 5 mm. The ideal energy estimates cover all axial periods and meridional harmonics. [Proof and scope](notes/theory/shaped-wall-tilt-window.md)

**A cold populated edge on the smooth planar pedestal (11 December, N-328).** The bare thermal pedestal exceeds the 0.1 keV edge ceiling. Adding neutral 1 eV gas and adjusting the hot preparation meets the core density and temperature floors, an edge temperature below 0.0111 keV, and incident power below 15.0012 W/m² in one stationary planar slab. [Proof and scope](notes/theory/shaped-wall-pedestal-edge-temperature.md)

**An improved helical test rejects the second tilt (11 December, N-327).** A low-degree helical displacement excludes the second exterior rotation at every fixed minimum clearance in the weak-shaping limit. The trial changes sign at a third rotation while the nominal compression margin persists. [Proof and scope](notes/theory/shaped-wall-helical-trial-tilt.md)

**Can liner clearance stabilize the hot sheet and protect the wall? (11 December, N-326).** At sufficiently weak shaping every fixed positive minimum gap admits a full-device ideal kink on the nominal wide sheet. If the liner instead comes within 5 μm and its local slope is at most 0.004, the 15 keV launch violates the gross incident-power limit near that point. [Proof and scope](notes/theory/shaped-wall-tilted-liner-gap.md)

**How much plasma current fits in the liner gap? (11 December, N-325).** The fixed wide sheet requires over 8 MA. A 40 μm annular section with nominal charge inventory can carry less than 6.83 MA. At the same density a carrier-only repair needs more than 47 μm even at the causal speed limit. [Proof and scope](notes/theory/shaped-wall-liner-current-capacity.md)

**How quickly can a thermal tail reach the vacuum? (11 December, N-324).** An isotropic hot triton population on any positive-volume interior subset reaches the enclosing vacuum with positive mass within 14 ns in the prescribed 5.12 T magnetic experiment. The selected high-energy cohort has probability below three times exp(−120000) at 15 keV. [Proof and scope](notes/theory/shaped-wall-thermal-tail-access.md)

**A smooth thermal pressure transition with bounded wall power (11 December, N-323).** An exact neutral planar kinetic equilibrium matches the two field traces of the operating branch as asymptotes. A specular wall 41 cm beyond half pressure receives less than 15 W/m² from the full thermal spectra of deuterons, tritons and electrons. [Proof and scope](notes/theory/shaped-wall-juttner-pedestal.md)

**First triton arrivals at a close conducting liner (11 December, N-322).** A 15 keV hot triton trace cannot maintain an exact sharp vacuum edge under bounded collisionless forces, even with singular sheet carriers. On a stable close-liner selection, first triton arrivals in one nanosecond exclude a 190 MW/m² gross incidence ceiling. [Proof and scope](notes/theory/shaped-wall-thermal-sheet-first-contact.md)

**Pitch scattering in the 15 keV pressure core (11 December, N-321).** At one isotropic direction reset per second, fewer than 1.97% of tritons first exit the 5 T core in 1.5 s. Continuous angular diffusion at the same first-moment relaxation rate gives a 2.72% bound. These are prescribed-field elastic-scattering tests. [Proof and scope](notes/theory/shaped-wall-hot-core-scattering.md)

**Thermal orbits in the 15 keV pressure core (11 December, N-320).** At 5 T guide normalization and 480.65 kPa, fewer than 0.96% of tritons and 0.066% of electrons first exit the core in 16 s in the collisionless prescribed-field experiment, including the high-energy tails of their 15 keV spectra. [Proof and scope](notes/theory/shaped-wall-hot-core-thermal-retention.md)

**How well changes affect finite-time particle loss (11 December, N-319).** A finite pulse can tolerate radial drift and changes of magnetic well. Correcting the action by one offset per well gives a first-hit bound. Cycle sums determine the smallest uniform transition discrepancy in a finite table. [Proof and scope](notes/theory/finite-pulse-magnetic-well-transitions.md)

**A pressure sheet at the specified 5 T guide strength (11 December, N-318).** With a supported winding and a sufficiently close conducting liner, an ideal equilibrium preserves both original tori at 5 T guide normalization and 480.65 kPa. The field in the plasma and neighboring vacuum stays below 5.12 T. The standoff and allowable shaping are existential. [Proof and scope](notes/theory/shaped-wall-fixed-guide-tilted-sheet.md)

**A smooth current moves both original magnetic surfaces (11 December, N-317).** A small constant force-free factor yields a smooth, ideally stable, uniform-pressure state on the original rigid vessel with both rotations on nearby surfaces. A signed normal Fourier component forces both original geometric tori to move. [Proof and scope](notes/theory/shaped-wall-beltrami-marked-core.md)

**Two magnetic surfaces fix the vacuum traction (11 December, N-316).** If the annulus from the inner mark through the outer mark to the wall is current-free, both geometric marks fix the vacuum field up to strength, even with free winding. Bounded external strength excludes a fixed positive mean pressure excess inside, for arbitrary core currents and cut flux at sufficiently weak shaping. [Proof and scope](notes/theory/shaped-wall-marked-vacuum-stress.md)

**Four tangent planes test each original magnetic torus (11 December, N-315).** Four points on each original torus exclude every axisymmetric candidate field there, for any proposed current and winding. They bound the peak three-dimensional correction at the measured radius, inside the five-tesla pressure core. [Proof and scope](notes/theory/shaped-wall-marked-normal-crossings.md)

**What survives during a burn on both magnetic tori? (11 December, N-314).** The supported ideal equilibrium admits 480.65 kPa if the guide and liner can vary. A separate smooth modeled pulse preserves both marked rotations through 3% fuel burn before 10.75 s. Its core pressure rise exceeds 553 kPa and violates static equilibrium at the burn gate. [Proof and scope](notes/theory/shaped-wall-marked-pressure-scaling.md)

**A measured rotation determines a vacuum period (11 December, N-313).** One retained signed winding fixes the vacuum exterior up to field strength. Any single free pressure sheet below this mark has zero pressure jump when its core is also current-free. Adjusting a harmonic period realizes nearby rotations on the same marked torus. [Proof and scope](notes/theory/shaped-wall-helical-pressure-matching.md)

**How much current does a smooth mantle need? (11 December, N-312).** Outside the pressure core, closing the shaped wall with a normalized magnetic change of order ε requires a parallel-current factor bounded away from zero. The estimate allows smooth thin layers and fields that break cell symmetry. [Proof and scope](notes/theory/shaped-wall-mantle-onset.md)

**How long can the cold gas maintain the static helix? (11 December, N-311).** In the periodic cold 5 T benchmark, static field maintenance with zero electric field ends before 50.4 ps for arbitrary angular spectra at the measured energy. The pressure-isotropic launch gives 25.2 ps. A separate tensor test retains the current, geometry and boundary fluxes of a curved mantle. [Proof and scope](notes/theory/shaped-wall-cold-current-residence.md)

**Cold particles can cancel the initial collisional current loss (11 December, N-310).** In a flat periodic 5 T helix, a smooth deuteron and electron preparation cancels the initial current derivative while preserving its total pressure tensor. A signed component of the magnetic field departs at fourth order. [Proof and scope](notes/theory/shaped-wall-cold-quadrupole-carriers.md)

**Can the cold gas maintain a force-free current in the outer layer? (11 December, N-309).** For an initially neutral cold mantle with zero initial electric field and isotropic charge-weighted second velocity moment, the prescribed relaxation makes a nonzero force-free current incompatible with a magnetic field fixed on any positive interval, under the stated conducting boundary conditions. [Proof and scope](notes/theory/shaped-wall-cold-mantle-current.md)

**No static slice inside a causally protected cold collar (11 December, N-308).** In the protected pulse an interior cut still has its cold vacuum-reference traction. Throughout the 1.5-second gate a static fit to the measured hot pressure would require over 546 kPa of additional horizontal traction moment per unit enclosed volume. This permits arbitrary finite-energy fields and balanced internal sheets. [Proof and scope](notes/theory/shaped-wall-shielded-pulse-equilibrium.md)

**How many turns does the smooth finite-pressure core produce? (11 December, N-307).** For the specified smooth pedestal on the radius-0.90 bore, elliptic comparison and horizontal force balance bound the poloidal field from below. In the checked regular mark bands at the original repeat floor the lifted winding exceeds 130,000, outside both prescribed values. [Proof and scope](notes/theory/shaped-wall-finite-transform-ordering.md)

**A free sheet cannot join the axisymmetric core to the shaped vacuum wall (11 December, N-306).** On a smooth torus of revolution a smooth closed magnetic trace with axisymmetric strength inherits rotational symmetry. The original wall excludes its nonzero axisymmetric vacuum continuation under the stated packet tests. A positive free pressure jump cannot match a zero-pressure vacuum by this route. [Proof and scope](notes/theory/shaped-wall-axisymmetric-sheet-trace.md)

**A smooth hot core with a current-free cold collar (11 December, N-305).** A smooth equilibrium inside the circular bore realizes the actual hot and dilute pressure plateaus, 5 T on its axis and less than 5.12 T throughout, at sufficiently small curvature. Its cold collar is current free. The two prescribed transforms and the vessel boundary still need matching. [Proof and scope](notes/theory/shaped-wall-dirichlet-pressure-pedestal.md)

**The finite pulse cannot pay for a full constant-traction chamber (11 December, N-304).** At 4.999 T retained flux, filling the vessel with constant-total-pressure chambers costs more than 14.91 MJ per cubic metre. A 1.5-second closed pulse with 12 MJ/m³ available initially and the stated reaction ceiling supplies at most 14.529 MJ/m³. [Proof and scope](notes/theory/shaped-wall-chamber-flux-energy.md)

**A radial launch cannot stay in scalar equilibrium through ignition (11 December, N-303).** Variable initial pressure on a complete circular band rules out smooth equilibrium at ignition. If initial pressure is constant and its production varies radially, independently chosen smooth static fields at times approaching ignition require unbounded magnetic energy under the stated regularity. [Proof and scope](notes/theory/shaped-wall-isobaric-pressure-response.md)

**A weak pressure equilibrium preserving both original marks (11 December, N-302).** A bounded-domain construction yields a continuous weak pressure equilibrium on the entire vessel with both original magnetic traces, conditional on the described chamber extension. Constancy of total pressure on its boundaries forces equipartition of integrated magnetic energy. [Proof and scope](notes/theory/shaped-wall-marked-pressure-collar.md)

**Which pressures fit the explicit warped magnetic surfaces? (11 December, N-301).** On the polynomial warped tori, every regular scalar-pressure equilibrium has affine pressure in the flux label. At the dilute operating contrast a transition between the two prescribed levels would need more than 3.06 T poloidal field. [Proof and scope](notes/theory/shaped-wall-warped-pressure-profile.md)

**Can any magnetic field support the prescribed pressure transition? (11 December, N-300).** At ignition the prescribed pressure varies across concentric circular tori. Surface Hodge theory and three normal-force readings exclude every smooth scalar-MHD equilibrium on this preparation, including fields with arbitrary currents. A warped axisymmetric flux solves the local equilibrium equation. [Proof and scope](notes/theory/shaped-wall-concentric-pressure-band.md)

**Can the fixed launch be a scalar-pressure equilibrium? (11 December, N-299).** The fixed hot core and dilute edge exclude static scalar-pressure balance on the prescribed harmonic field at ignition. Every constant pressure has peak error of at least 240.326 kPa, independently of device size or wall physics. [Proof and scope](notes/theory/shaped-wall-dilute-launch-pressure.md)

**Does the burning plasma keep its harmonic field after launch? (11 December, N-298).** For the prescribed dilute launch, a smooth self-consistent evolution has a nonzero fourth time derivative in one whole-field measurement. The harmonic field departs on arbitrarily short intervals at every finite dilation. [Proof and scope](notes/theory/shaped-wall-harmonic-launch-response.md)

**Can a preloaded magnetic field change fast enough during the finite burn? (10 December, N-297).** The homogeneous hot model exceeds 637 kPa at 1.5 s. Fitting the pressure change requires over 7.4 mT of magnetic motion even when the field already carries current at ignition. Two endpoint fields with the specified spatial derivative limits require more than 172 kV/m of time-mean RMS electric field at the geometric scale. [Proof and scope](notes/theory/shaped-wall-reactive-field-slew.md)

**Can a finite-thickness kinetic current layer sustain the burn? (10 December, N-296).** The planar Vlasov moment equations bound the departure from gyrotropy needed to reach a vacuum edge. A sheared positive scalar-pressure solution uses a populated exterior. In a curved layer of buffered radius ratio at most 1.0081 with fixed endpoint tractions, the modeled burn needs over 372 kPa while the 5.2 T magnetic fields can supply less than 350.5 kPa. [Proof and scope](notes/theory/shaped-wall-gyrotropic-pressure-support.md)

**How much parallel current must a pressure gradient drive? (10 December, N-295).** On either irrational marked torus a pressure gradient forces parallel current. Its mean-zero profile approaches a cosine as shaping weakens. Rational surfaces impose a distinct orbit-average condition whose failure on a dense set is open. [Proof and scope](notes/theory/shaped-wall-resonant-pressure-current.md)

**Can an axisymmetric current core match the prescribed wall? (10 December, N-294).** The Fourier wall excludes a nonzero laboratory-axisymmetric vacuum exterior in the stated weak-shaping range. A localized smooth equilibrium attains arbitrary positive pressure contrast, but its field vanishes on the plateaus and its hot volume fails the operating pressure and wall tests. [Proof and scope](notes/theory/shaped-wall-axisymmetric-core-matching.md)

**How much field change does a low-incidence material wall require? (10 December, N-293).** A 600 W/m² gross incidence cap limits the weighted mean wall pressure to less than 18.5 Pa in the stated wall model. A static field supporting the operating core must change by more than 19.17 mT in the bore or increase the wall RMS strength by more than 19.17 mT, with no transition pressure measurement. [Proof and scope](notes/theory/shaped-wall-wall-pressure-field-budget.md)

**Can any pressure-matched history on the harmonic field meet the pulse target? (10 December, N-292).** The fixed harmonic field cannot supply both scalar-MHD equilibrium and the declared operating point in a filled vessel with the specified locally neutral, passive kinetic wall trace. The operating pressure forces at least 100.45 MW/m² of gross wall incidence against a 600 W/m² cap, even with anisotropic spectra. [Proof and scope](notes/theory/shaped-wall-harmonic-pulse-wall-exclusion.md)

**Can unresolved magnetic fluctuations support the mean pressure? (10 December, N-291).** The measured finite-pulse pressure contrast requires over 522 mT RMS magnetic fluctuations if the mean field stays within 1 mT of the guide and only magnetic stress supplies the balance. When both field variations stay below 1 mT, over 109 kPa of averaged work is missing from that balance. [Proof and scope](notes/theory/shaped-wall-mean-burn-stress.md)

**How little charged power can an anisotropic wall population carry? (10 December, N-290).** For a locally neutral, specular D/T/e/helium wall trace obeying semiclassical electron occupation, at least 430 kPa normal and at most 481 kPa scalar kinetic pressure require over 100 MW/m² gross charged incidence. The bound allows different ion and electron temperatures and arbitrary angular distributions. [Proof and scope](notes/theory/shaped-wall-fermion-wall-pressure.md)

**Can net plasma charge keep both thermal species off the wall? (10 December, N-289).** With persistent lab-frame isotropy for the mobile charges, momentum-even sources and a connected conducting wall, at least one hot charge sign reaches the wall with gross incidence above 28.6 GW/m² under the stated density and temperature floors. The test permits arbitrary net charge and finite momentum support. [Proof and scope](notes/theory/shaped-wall-charged-edge-incidence.md)

**Can a static field reproduce the burning pressure profile? (10 December, N-288).** Throughout the fixed 1.5-second pulse a static equilibrium fitting both pressure measurements within 10 kPa needs a field more than 27 mT RMS from the actual field, under the guide and response bounds. At the four-percent core crossing the gaps exceed 36 mT for the dense edge and 69 mT for the dilute edge. [Proof and scope](notes/theory/shaped-wall-burn-equilibrium-distance.md)

**How large can a horizon-free plasma collar be? (10 December, N-287).** In a horizon-free Einstein initial-data realization with an untrapped enclosing boundary, the dense cold collar has proper width below 4.0 × 10¹⁵ m and the common hot band below 4.4 × 10¹⁶ m. A separate flat-space guide calculation counts the stresses of an isolated installation. [Proof and scope](notes/theory/shaped-wall-isolated-guide-stress.md)

**Can cooling preserve the pressure-balanced ignition? (10 December, N-286).** Bounded cooling per existing alpha cannot regulate the initially ash-free ignition. An alternative fluid model maintains uniform pressure by transferring energy and momentum to a neutral receiver at each reaction. Its dense wall still exceeds the incidence limit. [Proof and scope](notes/theory/shaped-wall-isobaric-heat-control.md)

**A fixed operating time for the dilute-edge burn (10 December, N-285).** The dilute-edge kinetic construction meets a fixed 1.5-second operating point with absorbed gain at least 1.69 and gross charged wall incidence below 546 W/m². Lean proves the finite-pulse predicate from the physical moment inputs. Smooth kinetic continuation still requires an unevaluated large dilation. [Proof and scope](notes/theory/shaped-wall-protected-pulse-performance.md)

**Thermal particle and energy transport through the transition (10 December, N-284).** Under the large-dilation kinetic continuation estimate, signed D, T and electron number and kinetic-energy flux densities in the transition are bounded by a constant divided by minor length. Over the finite pulse the cumulative flux divided by an extensive reference stock decays as the inverse square of dilation for a bounded-area family of scaled surfaces. [Proof and scope](notes/theory/shaped-wall-slow-profile-transport.md)

**How much tritium can cross during a finite burn? (10 December, N-283).** In the hot-core model a sufficiently large admissible dilation with minor reference length at least 5.7 × 10¹¹ m bounds the cumulative net outward tritium at its initial support edge below 1% of the loaded stock at every prefix through the four-percent core burn. Tighter positive allowances can be achieved by dilation. [Proof and scope](notes/theory/shaped-wall-finite-fuel-leakage.md)

**Does any tritium have to cross the initial fuel edge? (10 December, N-282).** For every positive prefix of the model burn, some tritium crosses the initial outer edge of its support. The protected core still has zero signed flux. Sustained directional symmetry throughout the transition is incompatible with the hot tail and tritium-free cold gas under the stated source law. [Proof and scope](notes/theory/shaped-wall-even-fuel-transport.md)

**What can an electric potential do to a thermal spectrum? (10 December, N-281).** For a persistently isotropic species with an even source, finite electric work cannot turn the hot tritium tail into an empty edge. An explicitly charged stationary two-temperature mixture nevertheless has pressure temperatures of 11.2625 and 0.06495 keV at its two ends. [Proof and scope](notes/theory/shaped-wall-electric-work-spectrum.md)

**Does the pressure-balanced launch remain an equilibrium? (10 December, N-280).** The pressure-matched radial launch loses static scalar force balance immediately for every smooth initial electric drive. Its core pressure rises faster than 140,750 Pa/s. With fixed wall traction even a nonradial mixture of the same spectra fails if its pure hot region exceeds 37/317 of the vessel. [Proof and scope](notes/theory/shaped-wall-ignition-force-balance.md)

**A hot core and cold edge in one pressure-balanced launch (10 December, N-279).** The dense cold-edge model starts at 480.65 kPa in a stable ideal-MHD equilibrium and has whole-load absorbed gain above 3.249 over its four-percent core burn. The wall receives 817–818 GW/m² of one-way charged power and the gate violates static equilibrium even with arbitrary magnetic response in the transition. [Proof and scope](notes/theory/shaped-wall-isobaric-causal-burn.md)

**Can charge separation maintain the hot core? (10 December, N-278).** On a connected neutral filled conducting vessel, charged populations with laboratory-isotropic spectra and momentum-even sources throughout an interval must have spatially uniform spectra under the stated trace and regularity hypotheses. A strictly colder edge excludes finite-pulse performance at every size in this class. [Proof and scope](notes/theory/shaped-wall-isotropic-charge.md)

**How cold can the boundary of an exact thermal gas be? (10 December, N-277).** For a massive species that maintains an exact local drifting Jüttner law with a velocity-affine normalized source, a 10 keV point assigns at most 1% harmonic measure to gas-boundary temperatures at or below 100 eV. A four-momentum diagnostic measures departures from this closure. [Proof and scope](notes/theory/shaped-wall-juttner-temperature.md)

**When can locally released energy reach the wall? (10 December, N-276).** At the minimum causal scale of the dilute cold-edge example, the earliest signal from newly released fuel energy reaches the wall after 33.28 s, beyond the burn gate. Recovery at later times depends on energy transport, collection and the cumulative cost of waiting. [Proof and scope](notes/theory/shaped-wall-local-energy-escape.md)

**A finite burn with a dilute cold edge (10 December, N-275).** At sufficiently large dilation, a nonradiating kinetic model has a 15 keV hot core and a 0.1 keV dilute material edge over a four-percent local burn shorter than 6.2 s. Whole-load absorbed gain exceeds 5.59 and charged wall incidence is below 73 kW/m². The continuation scale remains unevaluated. [Proof and scope](notes/theory/shaped-wall-causal-burn.md)

**What pressure contrast costs in magnetic energy (10 December, N-274).** At fixed magnetic cut flux, total energy and integrated dilation work, the monatomic static state has the original harmonic field and constant pressure. A 320 kPa contrast on the specified bore regions requires more than 15.7 mT RMS field departure under the stated guide-strength bound. [Proof and scope](notes/theory/shaped-wall-pressure-energy-rigidity.md)

**Can the plasma create enough field energy to avoid fuel capture? (10 December, N-273).** On a passive, fixed-flux high-repeat wall, the startup plasma and the limited early reactions bound the Maxwell field energy available to steer fuel. At a reference minor length up to 0.2 nm, even 99% permanent capture excludes gain at every duration under the specified launch, interruption and conversion bounds. [Proof and scope](notes/theory/shaped-wall-passive-maxwell-burn.md)

**Can a self-generated Maxwell field prevent permanent fuel loss? (10 December, N-272).** For reference minor length up to 0.5 nm, the stated Maxwell energy, first-hit capture, interruption and efficiency bounds exclude positive electricity at every duration, even crediting all tritium decay. A 7 km member contains 273,000 to 274,000 nominal pairs at full density and misses break-even by over 63.74 keV per pair. [Proof and scope](notes/theory/shaped-wall-maxwell-fuel-exclusion.md)

**Can the nominal electron population fit inside the wall? (10 December, N-271).** At a 10 m major radius in the high-repeat branch, a hard nominal density cap excludes every closed-fuel reaction. A mean cap bounds the chance of even one below 0.081%. In the specified whole-space quantum model the nominal launch energy cannot localize 82.11% of the electron ensemble. [Proof and scope](notes/theory/shaped-wall-quantum-launch.md)

**How much wall heat can the specular burn afford? (10 December, N-270).** A wall fed by the homogeneous radiating electron trace sees over 5.62 TW/m² of incident electron power. At a 10 m major radius, the full-stock budget requires the product of hot-trace participation and net energy accommodation to be below three parts in 10¹⁴. [Proof and scope](notes/theory/shaped-wall-electron-accommodation.md)

**Finite-time stability of a pressure-changing reflecting plasma (10 December, N-269).** On the original rigid wall, the linear density-responsive fluid has perturbation-energy amplification below 11 through the first 4% burn at nominal radiation and below 17 through double radiation. The response law is specified independently of the kinetic base state. [Proof and scope](notes/theory/shaped-wall-reactive-wall-stability.md)

**First contacts from the energy of the Maxwell field (10 December, N-268).** On the at-most-10-nm minor scale, electromagnetic energy of at most 100 keV per initially loaded pair above the harmonic guide implies that over 90% of D and T and over 83% of electrons reach the wall on their first collisionless flights. Avoiding half the fuel contacts costs over 4.3 MeV per loaded pair. [Proof and scope](notes/theory/shaped-wall-maxwell-first-contact.md)

**Absorbing and reflecting walls give different burn outcomes (10 December, N-267).** At 10 m major radius, 99.5% permanent first-hit capture under the tested interruption and field bounds excludes all-duration net gain. On the same guide an ideal specular charged wall, neutron calorimeter and small net auxiliary draw permit positive continuum-model output with a hot edge. [Proof and scope](notes/theory/shaped-wall-compact-fuel-gain.md)

**Wall impulse from a finite stock of plasma (10 December, N-266).** At a major radius up to 100 km the specified pressure and flux history lasts less than 35 µs if the wall removes at least 1% of incident rest mass and 1% of incident kinetic energy, under the stated stock and source bounds. [Proof and scope](notes/theory/shaped-wall-compact-wall-load.md)

**Can a grounded sheath save the compact launch? (10 December, N-265).** In the explicit weak-shaping range and at major radii up to 350 km, a grounded electrostatic sheath stays below 0.40 MV/m for 2.4 ps. With field strength up to 5.2 T, over 97% of each nominal hot species reaches the wall. [Proof and scope](notes/theory/shaped-wall-electrostatic-sheath.md)

**Repaying the magnetic field over repeated pulses (10 December, N-264).** Even full energy recovery from the hot stock and primary products at the stated efficiencies requires at least 31 fresh four-percent burns on the original outer marked core to repay one completely unrecovered magnetic charge. An already energized persistent field has a separately measured cycle debit. [Proof and scope](notes/theory/shaped-wall-magnet-cycle-budget.md)

**Charge-separated edges over a finite burn (10 December, N-263).** A passive wall under 10 MW/m² carries less than 350 Pa of kinetic traction with the specified hot incident phase density. The final 10 ms of the closed four-percent burn force a peak above 5.05 T if at least 21% of the vessel follows the homogeneous history and the stated flux, force and endpoint budgets hold. [Proof and scope](notes/theory/shaped-wall-sheath-traction.md)

**Full-orbit wall losses and magnetic inventory (10 December, N-262).** At major radius up to 100 km, over half of each thermal fuel species reaches the wall within 4 ns under the stated Lorentz-field bounds. At a 10 m major radius, the entire nominal unreplenished fuel releases under 13 µJ even at full burn. At a four-metre minor scale, the required bore field stores over 3.44 EJ. [Proof and scope](notes/theory/shaped-wall-coil-scale.md)

**Radiation during the closed burn (10 December, N-261).** The homogeneous 15 keV mixture reaches four-percent burn before 6.2 seconds even at twice the specified electron–ion radiation rate. With nominal cooling the charged pressure exceeds 884 kPa at the crossing. The soft-photon first-scattering estimate requires a measured electron column. [Proof and scope](notes/theory/shaped-wall-radiative-pulse.md)

**Vessel flux and the outer vacuum gap (10 December, N-260).** At 320 kPa a 5.05 T cap fails on the weakly shaped vessel if the original whole-vessel flux and longitudinal drive are retained and the gap outside the outer mark is vacuum. A powered gap at the four-metre scale would have to carry over 3.9 × 10¹³ A through one full ribbon. [Proof and scope](notes/theory/shaped-wall-cross-section-flux.md)

**Intact-neutron energy at any burn duration or density (10 December, N-259).** At nominal density and at least 99.73% protected fuel, intact neutrons cannot repay full 15 keV startup for any burn duration or fraction. At 99.9% protection a density increase sufficient for break-even violates a 5.05 T ceiling in the stated unforced, flux-preserving static vessel. [Proof and scope](notes/theory/shaped-wall-any-horizon-neutron-budget.md)

**Fuel, electrons and fusion ash exchange energy in the same pulse (10 December, N-258).** A homogeneous closed four-species collision model at 15 keV initial temperature reaches four-percent burn before 6.2 seconds. With zero mean CM emission direction per incident pair, the gate exceeds 1.04 MPa even while the ash exchanges energy with the fuels and electrons. [Proof and scope](notes/theory/shaped-wall-coupled-collisional-burn.md)

**Four-percent burn with energy-conserving fuel collisions (10 December, N-257).** With no external fuel heat, independent self-collisions in D and T give a four-percent passage between 2.49 and 10.87 seconds. Both ion pressure temperatures stay above 10.06 keV through the crossing. [Proof and scope](notes/theory/shaped-wall-closed-collisional-burn.md)

**Four-percent burn with velocity-changing thermal scattering (10 December, N-256).** A homogeneous 15 keV thermal-bath model at the specified density burns 4% of each fuel before five seconds while both fuels stay above 10 keV. At 99% protected volume, an intact-neutron-only cycle through that crossing returns less than 83 keV against at least 90 keV of startup. [Proof and scope](notes/theory/shaped-wall-collisional-thermal-burn.md)

**Energy in neutron-decay daughters at the burn deadline (10 December, N-255).** In the collisionless narrow-fuel model, at least 0.495% of deep neutrons decay before the first 3% burn and each decay deposits over 11.84 MeV into charged daughters at birth. With at most 0.0064 other events per initial pair the specified prompt cycle misses startup. [Proof and scope](notes/theory/shaped-wall-neutron-daughter-pulse.md)

**Meridional circulation of exact pressure-equilibrium seeds (10 December, N-254).** Axisymmetric fields with dense torus orbits, the cited small-braid family, and the explicit sheared family each carry a nonzero meridional circulation on the relevant surfaces. They cannot reproduce the specified zero-current guide trace there. [Proof and scope](notes/theory/shaped-wall-axisymmetric-and-braided-seeds.md)

**Pressure and magnetic flux inside the outer marked torus (10 December, N-253).** At 320 kPa, retaining the original cut flux inside the outer marked torus forces the peak field above 5.057 T, allowing internal free sheets and arbitrary enclosed current. The nominal single free sheet separately requires over 5.079 T. [Proof and scope](notes/theory/shaped-wall-transverse-virial.md)

**Field ceiling for the pressure layer.** With a 5 T inner guide and the two original marked tori at sufficiently weak shaping, a 5.05 T ceiling excludes a smooth 320 kPa monotone pressure drop with zero enclosed toroidal current. This holds even if the outer circulation and magnetic flux can change. [Assumptions and proof](notes/theory/shaped-wall-warped-pressure-jet.md)

**The poloidal current required for a pressure drop (10 December, N-252).** A smooth regular toroidal pressure layer with zero meridional current and a monotone pressure drop must change its longitudinal magnetic circulation. At the specified shaped-wall size, 320 kPa of drop and a 5 T ceiling require over 1.60 quadrillion amperes of signed poloidal current across a full toroidal ribbon. [Proof and scope](notes/theory/shaped-wall-poloidal-current.md)

**A warped pressure layer through either marked torus (10 December, N-251).** Varying the normal spacing preserves the original field on either marked torus and solves scalar pressure balance to every transverse order there. Every nearby constructed leaf has zero meridional circulation and nonzero rotational transform. [Proof and scope](notes/theory/shaped-wall-warped-pressure-jet.md)

**Normal spacing of smooth pressure surfaces (10 December, N-250).** Smooth pressure depending only on signed distance near either marked torus requires a magnetic change exceeding four times the guide scale times the shaping amplitude. Warped pressure surfaces have a necessary angular spacing. [Proof and scope](notes/theory/shaped-wall-pressure-leaf-hodge.md)

**Entropy cost of carrying the plasma current (10 December, N-249).** The electron-ion relative velocity imposes an entropy-production floor proportional to squared conduction current under an explicit pair-moment bound. A finite pulse with prescribed current and entropy allowance requires a minimum carrier area. [Proof and scope](notes/theory/shaped-wall-collisional-current.md)

**Pressure steps on the original guide tori (10 December, N-248).** Any fixed finite stack of eligible original guide tori with limiting radii from 15/32 to 17/32 has zero free pressure jumps for sufficiently weak shaping in current-free bulk regions. [Proof and scope](notes/theory/shaped-wall-marked-shell-rigidity.md)

**Geometry of neutron escape (10 December, N-247).** At 95% participation the protected 16-second burn delivers less than 3.9 MeV of intact-neutron energy per deep birth, even to an ideal absorber at the hot boundary. At 98.5%, intact neutrons alone cannot repay full startup under the stated efficiencies. [Proof and scope](notes/theory/shaped-wall-neutron-escape-area.md)

**Finite-time wall load at measured magnetic flux (10 December, N-246).** A flux-matched harmonic vacuum field and the energy-momentum balances give a lower bound on the measured wall-force moment during a hot pulse. The transient correction falls with the inverse square of duration. [Proof and scope](notes/theory/shaped-wall-finite-pulse-virial.md)

**Intact-neutron energy at a distant blanket (10 December, N-245).** For the specified 16-second construction, free-neutron decay caps expected intact-neutron collection at 9.75 MeV per deep birth. The example cycle requires 11.4 MeV. More collection time cannot close the gap. [Proof and scope](notes/theory/shaped-wall-neutron-decay.md)

**Charged energy at 3% and 4% burn (10 December, N-244).** With a one-percent liner gap and 95% of the marked volume participating, both fuel preparations require energy export at their burn milestones to hold the initial mean pressure. The result allows arbitrarily energetic final particles. [Proof and scope](notes/theory/shaped-wall-burn-pressure.md)

**Charged heat exhaust for a confined reacting pulse (10 December, N-243).** With the stated retained energy per reaction and final energy distribution, a net-electric cycle needs over 45% pressure-volume headroom without export. Even expansion inside a liner at 20% of minor radius cannot absorb it at the starting mean pressure. [Proof and scope](notes/theory/shaped-wall-ash-exhaust.md)

**A reacting shaped-wall pulse and its ash-pressure exclusion (10 December, N-242).** A smooth dilated core at fixed density burns 3% of narrow-shell D–T fuel before 16 s or 4% of broad thermal fuel before 20,000 s. Retained ash raises charged pressure by over 372 kPa at 3% burn. The model quantifies delayed neutron collection and conditional cycle gain. [Proof and scope](notes/theory/shaped-wall-reacting-core.md)

**Prescribed pressure and current on a stable ideal sheet (10 December, N-241).** Adjustable guide drive permits a stable sharp sheet at any prescribed dimensional pressure and positive current allowance. Six quadratic frequencies give a full-clock divisor. Smooth warm carriers face a static vacuum-edge obstruction. [Proof and scope](notes/theory/shaped-wall-drive-and-edge.md)

**A pressure, current and size window for a finite pulse (10 December, N-240).** At a four-metre reference length the full-core 16 s startup exceeds 24.35 PJ for common species temperatures and 0.6125 PJ for the broader thermal model. A Diophantine trace yields an explicit sufficient liner-gap formula in terms of device constants. [Proof and scope](notes/theory/shaped-wall-pulse-window.md)

**A smooth finite-time edge and a minimum pulse pressure (10 December, N-239).** A smooth nonreacting edge can persist for a fixed pulse after dilation. A finite-conductivity liner has an all-time-within-pulse displacement bound. At 5 T and 16 s, full-startup thermal D–T net export requires more than 46.79265 kPa at the modeled efficiency product of 0.20. [Proof and scope](notes/theory/shaped-wall-finite-conductivity-pulse.md)

**A tilted sheet stabilized by a close conducting liner (10 December, N-238).** Every sufficiently small prescribed pressure on the outer marked surface admits a small toroidal current and a close passive perfect conductor giving nonnegative ideal energy. A same-field 16 s collisionless launch retains over 95.37% of initial thermal energy for each species in the stated four-metre reference experiment. [Proof and scope](notes/theory/shaped-wall-tilted-sheet.md)

**An unstable pressure sheet on both marked tori (10 December, N-237).** Every sufficiently small positive pressure jump on either marked torus with the original harmonic core and zero net toroidal current admits a negative ideal-energy displacement in the passive free-interface model. This rules out C3 for the N-236 sheet at weak shaping. [Proof and scope](notes/theory/shaped-wall-sheet-instability.md)

**A pressure sheet with the original wall drive (10 December, N-236).** A supported winding closes a zero-net-current pressure sheet on the original vessel for a positive-measure set of small pressures at fixed guide strength. A vacuum annulus extending directly to the wall has a certified pressure mismatch on either marked torus. [Proof and scope](notes/theory/shaped-wall-invariant-sheet.md)

**The shaped-wall collar fails local equilibrium (10 December, N-235).** The two-parameter pressure layer passes every affine test but fails static scalar equilibrium for all sufficiently small positive shaping amplitudes. Its guide crosses the inner parallel pressure surface. The Fourier response gives a different first-order shape for a magnetic matching surface. [Proof and scope](notes/theory/shaped-wall-pressure-levels.md)

**A current-neutral magnetic layer (10 December, N-234).** Smooth rescaling along the original vacuum guide cannot carry a pressure gradient. A direction-changing collar on the prescribed wall preserves the protected interior, supports a nominal pressure profile with a small local force residual, and exactly satisfies every affine force and torque test. [Proof and scope](notes/theory/shaped-wall-magnetic-layer.md)

**Pressure at the material edge (10 December, N-233).** A passive quasineutral D–T material trace carrying 320 kPa delivers at least 51.2 MW/m² of one-way kinetic power under the semiclassical electron occupation bound. A 10 MW/m² incident cap allows less than 34% of that normal particle stress. [Proof and scope](notes/theory/shaped-wall-material-edge.md)

**Hot and cold populations on the prescribed wall (10 December, N-232).** A reflecting collisionless weak solution retains regional inventories and thermal energies at nominal density to any prescribed bulk accuracy over a fixed pulse. The smooth launch has a 100-to-1 temperature contrast and over 5.25 TW/m² of incident hot-electron power at the wall. [Proof and scope](notes/theory/shaped-wall-hot-cold-pulse.md)

**Full charged-particle confinement (10 December, N-231).** A positive vacuum well excludes every full-particle affine momentum integral. At 5 T a suitable member of the prescribed wall family retains over 95% of thermal particles and initial kinetic energy for 16 s in a collisionless guide-field comparison. [Proof and scope](notes/theory/shaped-wall-orbit-momentum.md)

**Fixed-field thermal profiles (10 December, N-230).** A static equilibrium on the literal harmonic field has uniform pressure. A quasineutral D–T energy-only distribution has uniform species temperatures. The 10 keV / 100 eV profile needs at least 98% endpoint charge imbalance under common pressure in this closure. [Proofs and operating assumptions](notes/theory/fixed-field-thermal-profiles.md)

**Necessary wall size (10 December, N-229).** The N-456 wall requires at least 1,013,916,310 repeats for its radius to stay nonnegative. At one metre reference minor radius, a 1% hot fraction at the nominal density and temperature stores over 96.1 TJ. [Results and assumptions](notes/theory/shaped-wall-size-bound.md)

**Static pressure and wall force (10 December, N-228).** The smooth pulse's launch field admits no hot, static ideal-MHD equilibrium for any nonnegative scalar pressure profile. Matching the vacuum force on the wall also bounds the allowable mean pressure for arbitrary interior fields. [Results and assumptions](notes/theory/shaped-wall-stress-obstruction.md)

**Smooth finite-duration plasma (10 December, N-227).** A sufficiently dilute smooth plasma avoids the wall over a duration fixed in advance. A model with actual D–T reactions gives positive finite yield. Lean checks the necessary density-duration product for a prescribed absorbed gain. [Results and assumptions](notes/theory/smooth-kinetic-shaped-pulse.md)

**Winding and wall heat at 5 T (10 December, N-226).** The two prescribed transforms survive on the actual eccentric ideal state at 320.4 kPa. At the reference density and temperature, a globally isotropic energy-only distribution exposes every wall point to more than 65 GW/m² of incident kinetic power. [Results and assumptions](notes/theory/nominal-winding-and-wall-incidence.md)

**Finite-pulse test of the exact sheets (10 December, N-225).** At 5 T the ideal construction balances a 320.4 kPa core. Ordinary plasma currents cannot maintain its exact sheet field over any positive pulse, even on average. Lean checks the same-equilibrium exclusion under the localized Maxwell law. [Results and assumptions](notes/theory/sharp-sheets-finite-pulse.md)

**Opposing currents on the shaped wall (10 December, N-224).** The analytic ideal-wall model admits positive core pressure and two prescribed rotations with exactly zero net plasma current. A rational replay checks the limiting winding and pinning inequalities. At 5 T the reference pressure requires a layer thickness between 3.88% and 3.89% of the wall radius on this branch. Lean checks the thickness condition. [Model, hypotheses and pressure limits](notes/theory/current-neutral-shaped-wall.md)

**Finite-pulse exclusion (10 December, N-223).** A 10 keV, 1 m reference on the shaped wall retains both winding surfaces. With the specified passive conductor, a 1 μm growing-mode seed exhausts a 0.10 mm displacement budget in under 0.058 s. Absorbed gain ten needs more than 5.94 s at that pressure. The mode is an analytic result and Lean checks the pulse incompatibility. [Operating conditions and evidence](notes/theory/shaped-wall-operating-exclusion.md)

**Finite-pressure shaped wall (10 December, N-458).** An analytic construction gives a stepped-pressure core with both specified winding surfaces and positive ideal interface energy on the prescribed wall. The conducting boundary must lie close to the plasma, and the sheet current must fit the device limit. Lean checks the current required for a specified pressure and a kink exclusion for a competing branch. A finite D–T burn on this configuration remains open. [Analysis and evidence](notes/reasoning/2026-12-10-shaped-wall-equilibrium/README.md)

**Thermal wells between winding surfaces (9 December, N-456).** A finite Fourier wall produces one filled Euclidean vacuum field with two winding magnetic tori and an all-time trapped Maxwellian cohort between them. The guaranteed fraction is at least c ε² for the degree-five example. A separate fixed-size loss obstruction has a Lean-checked residence estimate. [Research note](notes/reasoning/2026-12-09-shaped-wall/README.md)

**Hodge and complex vacuum fields (9 December, N-455).** Moving the wall of a filled torus can prescribe interior magnetic wells. An explicit Hopf shell has irrational winding and controlled finite bounces. A quadratic boundary test excludes its continuation through the core. Lean checks a particle escape bound for a separate class of holomorphic fields. [Research brief](notes/reasoning/2026-12-09-chern-hodge-complex/05_research_brief.md)

**Helical mirrors and nested magnetic surfaces (9 December, N-218).** An informal construction gives a coil-generated Euclidean vacuum field with nested magnetic tori and a localized population of repeatedly bouncing guiding centres. Two helices give a whole-device Maxwellian lower bound c ε⁵, and a third improves the exponent to three. Effective thermal percentages, finite-pressure stability and engineering limits remain open. Standalone Lean proofs cover scalar field jets, clock estimates and auxiliary evolutionary examples. [Research brief](notes/reasoning/2026-12-09-conceptual-stellarator-design/05_research_brief.md)

**Guiding centres on a certified QA2R tube (26 to 28 November, N-214 to N-216).** The first-well sector certified earlier cannot carry a thermal band claim: a numerical screen (untrusted) shows a 10 keV guiding centre leaving its phase window in about 5·10⁻¹⁰ s. A wider tube around the label-0.474 field line is now certified in the on-demand library `QA2RWide`: 332 forward slabs with two-sided Jacobian bounds, and a Lipschitz field-line label on toroidal angles (−3.5, 3.5). On it Lean proves that a Littlejohn guiding centre born in the tube has an orbit on [0, T], stays over the tube and moves its field-line label at most κt, with κ ≥ about 3.3·H/|q| for top-band pitch (`DommaschkWideTubeRows000Orbit.exists_orbit_stays_in_tube`). At the illustrative scale of a 10 keV electron, 5 T and 10 m (not a project decision) the horizon is about 3.5·10⁻⁶ s, about a sixth of a half bounce. This is the first compiled confinement statement for guiding centres of this field with physical constants. It covers one tube and a short time, and gives no population statement beyond the formal band instance described below. [Wide-tube campaign](notes/theory/wide-tube-label-campaign.md) · [Progress report](progress/2026-11-23-annular-confinement.md)

**25 November.** [Current C1–C5 assessment and the physical drift bound needed for C2](notes/theory/stellarator-conditions-after-sector-closure.md).

**Band form of C2 with fixed inputs (25 November, N-213).** After the audit, the band form of C2 is `BandContract s B`. A specification `s` fixes the birth law (absolutely continuous), the support, the axis, the horizon, the excursion and the required fraction before any proof, all symbolic. The claim `MeetsBand s B` also requires a `C²` divergence-free field on a region containing every orbit. Point-mass populations, existential horizons and non-Maxwell fields no longer count. On 28 November 2026 `BandContract` was adopted as the band form of C2 (user decision), with an acceptance rule applied at review: the horizon is stated against the bounce time, the excursion against the orbit width, and the support is fixed independently of the reference population. One formal instance exists, on the QA2R tube (N-216); it does not meet the rule, so **C2 remains open**. [Patch note](notes/theory/band-form-fixed-inputs.md) · [Audit record](notes/audit/2026-11-25-refresh-audit.md)

**Evidence status (audit of 25 November 2026).** Below, "physical" and "actual" mean true solutions of the vacuum field-line ODE in dimensionless units, not particles or SI quantities. Many of the QA2R statements below (the full signed trace, the flight-time bounds, the full-period collar, the connected first-well actions) are stated by Lean modules that scripts in `scripts/dommaschk_kam/` generated. These modules are now in the repository as the on-demand library `QA2RGenerated` ([sources and replay](generated/qa2r/README.md)): 43,435 modules in the 25 November replay, built with `lake build` on the workstation and checked for standard axioms by `scripts/check_axioms_qa2r.lean`. They are not part of the default build. After the opposite-inner closeout of 26 November the library has 55,818 modules, replayed with standard axioms only (`python3 scripts/qa2r/replay.py`). The wide-tube results of 27 to 28 November are in a second on-demand library, `QA2RWide` (11,323 modules in `generated/qa2r_wide/`; `python3 scripts/qa2r_wide/replay.py`): its 332 slab proofs were rebuilt cold from the repository archive, later replays are incremental, and the axiom audit found standard axioms only. [Audit record](notes/audit/2026-11-25-refresh-audit.md) The opposite-inner campaign subsequently completed all 640 signed ODE rows and 15,360 action panels at radial label 0.470 near the quarter turn. [Campaign closeout and receipts](generated/qa2r/README.md#opposite-inner-campaign-closeout-26-november-2026)

**Physical first mirrors.** At the QA2R phase-zero launch with radial interpolation parameter 0.470, every admitted original birth lies on a signed physical field line across **782 slabs**. Its position stays within **3.327 × 10⁻⁶** of the indexed reference throughout [−391/64, 391/64] radians. In each outward direction the first lower-height mirror lies between 316/64 and 317/64 and the first upper-height mirror between 324/64 and 325/64. The first mirrors move Lipschitz-continuously over the closed height band. [Full signed trace](notes/theory/full-signed-pilot-birth.md) · [Continuous height band](notes/theory/dommaschk-mirror-height-band.md)

**Action and flight time.** On one physical line through each admitted pilot birth, the dimensionless one-way flight time satisfies **54.98668 < T < 264** throughout the closed band and **T > 57.80606** at the upper height. At that height the action satisfies **0.2765 < J ≤ 1146552112157123/844424930131968**, clearing the archived target by more than 0.00213. The upper bound uses all 31,200 original cells. The height derivative of action is the flight time, and action determines height uniquely on the whole band. [Action enclosure](notes/theory/dommaschk-native-first-well-action-enclosure.md) · [Joint action and time bounds](notes/theory/action-floor-for-first-mirror-flight-time.md) · [Action as a height coordinate](notes/theory/first-well-action-height-inverse.md) At the second radial birth, u=0.478, the upper-height action is at least 1.3618404, exceeding the same target by more than 0.0019182. [Second first-well action floor](notes/theory/second-first-well-polynomial-floors.md)

**Trapped births and C2.** A single positive position-height neighborhood radius works along the entire physical pilot arc through ±316/64 radians and across its closed height band. In five guiding-centre birth variables, each parallel velocity sign occurs on an open subset of the trapped reference whenever the support, energy and pitch cuts contain the lifted pilot birth in their interiors. For each positive displacement cap and compatible positive closed energy interval, one local Littlejohn time works on the union of both physical arcs, through ±316/64 at u=0.470 and ±317/64 at u=0.478, over all admitted phases, heights and both velocity signs. [Two-radius local control](notes/theory/joint-regular-launch-arcs.md) Compatible support and pitch cuts give an open controlled region containing their lifted births. For a measurable finite trapped reference, an open-positive birth law and a nonempty compact axis, these subsets satisfy the radial-band contract with positive covered fraction for some uncomputed local horizon. This holds near any regular vacuum mirror birth, so it is not evidence of confinement (audit AW-H3). In the nonvanishing vacuum region the effective parallel field equals |B| at every parallel velocity. The area certified explicitly in the two-dimensional birth-angle and height chart at the fixed radial and poloidal labels is **1.972 × 10⁻⁹**. Numerical lower bounds for the covered thermal fraction and physical survival time, and a bounce-averaged drift bound, remain open. At the section-centre birth the strength decreases and arclength density increases with the radial label. The fixed-height action derivative also needs these sensitivities along the rest of the field line. [One time for all launch phases](notes/theory/common-time-across-pilot-launches.md) · [Uniform local time along a whole arc](notes/theory/compact-littlejohn-arc.md) · [Compact arc of regular births](notes/theory/compact-regular-birth-arcs.md) · [Cartesian birth volume](notes/theory/cartesian-open-regular-pilot-births.md) · [Five-dimensional reference](notes/theory/qa2r-trapped-birth-coordinates.md) · [Common time and band contract](notes/theory/common-local-littlejohn-time.md) · [Angle-height area](notes/theory/open-mirror-wells-and-birth-area.md) · [Transverse action variation](notes/theory/first-variation-across-mirror-field-lines.md) · [Physical derivatives at birth](notes/theory/pilot-radial-birth-variation.md)

**Action variation and the other launches.** On one embedded torus pair, the physical lines at u=0.470 and 0.478 have an equal-height action difference greater than 2/625 and radial secant greater than 2/5 at every height of the closed band. The inner first well lies in the outer well. [Closed-band theorem](notes/theory/closed-height-band-action-secant.md) At the upper endpoint the action difference exceeds 1/250 and the secant is at least 0.50624. [Same-line upper-endpoint proof](notes/theory/upper-height-radial-action-secant.md) The second line now reaches 328 slabs each way, beyond both first mirrors. Each mirror moves outward by between 7/64 and 10/64 radians across the band. The common 2,590-slab checkpoint reaches 391, 328, 224 and 96 slabs each way at section zero, and 96, 64, 48 and 48 at section π/2. [Eight original launches](notes/theory/eight-launch-signed-continuation.md) At all four π/2 launches, the 2,586 signed tubes before the lower mirror brackets have strictly submirror strength. The other six long continuations are in progress. [Opposite-section field bounds](notes/theory/four-opposite-incoming-field-profiles.md) [Physical secant and replay](notes/theory/two-physical-first-well-actions.md) · [First-mirror branches](notes/theory/secondary-first-mirror-height-band.md) · [Six further continuations](notes/theory/signed-moving-frames-beyond-mirror-caps.md)

**Births over the full field period.** For every real launch phase and every radial interpolation label from 0.44 through 0.54, the field at the actual birth on one pair of nested embedded QA2R tori is below the lower mirror height. For ±1/256 radian about each such birth, the true signed field line stays at least 1/1000 below that height, with radial and vertical coordinate changes bounded by 1/1536. The first-well action bounds over a whole period remain open. [Full-period field-line collar](notes/theory/periodic-original-fieldline-collar.md)

**Connected first-well actions.** All 2,656 signed ODE steps on the four original radial tiles have passed Lean in script-generated modules of the on-demand library `QA2RGenerated`. Every phase within 2⁻¹⁹ of zero has a true birth-centered first well with exactly the target action on one compact connected set of interior radii. The result allows continuous height and action prescriptions in a certified rectangle. Every positive action tolerance also has a uniformly positive radial sampling width. [Completed theorem and receipts](notes/theory/completed-original-radial-sector.md)

**Geometry of a magnetic well.** Lean proves that a uniform discrepancy ε in the lengths below each field-strength threshold changes the single-passage bounce action by at most ε√(2(h−b₀)), where b₀ is a common lower field bound. It also bounds the action derivative when the lengths vary Lipschitz-continuously with the field-line label. [Theorem and application](notes/theory/bounce-action-sublevel-arclength.md) A finite speed grid gives a certified mesh correction. On the eight archived action endpoints an exact screen retained every target comparison with 253–433 adaptive speed intervals. [Finite-sample theorem and screen](notes/theory/finite-sublevel-action-comparison.md) For differentiable field profiles, the combined angular widths of the two mirror brackets bound the measure of heights with a shallow first contact. [First-contact topology and height measure](notes/theory/first-mirrors-regular-values.md) At u=0.478 this proves, from the physical caps and smoothness alone, that the two outward slopes exceed 1/1250 on at least 51.639% of uniformly weighted heights. [Physical height-measure theorem](notes/theory/physical-first-mirror-values.md) · [Normalized probability and sampling assumptions](notes/theory/height-sampling-first-mirrors.md) Across a connected family with strict caps, a bracketed target action is attained somewhere or one first mirror is a local maximum of the field. [Continuation theorem](notes/theory/prescribed-first-well-action-or-grazing.md)

**Trapped-particle theory (23 November 2026).** On a regular annulus of periodic orbits,
a common invariant volume and a nonvanishing averaged drift tangent to both edges give a
radial label. Lean proves that trajectories starting on any closed interior subband exist and
stay inside the annulus through time c/ε² for every sufficiently small nonzero perturbation.
Applying the result to a stellarator requires constructing its bounce annulus and bounding
the constants in physical units. [Theorem, examples and application](notes/theory/annulus-averaged-flux.md)

**Embedded C1 (23 November 2026).** The Dommaschk and rational stellarator vacuum fields both
satisfy C1 on their certified tori. For the Dommaschk field, the same nested pair carries the
quasi-axisymmetry bounds of Q-16. Thermal confinement, finite-pressure equilibrium and stability,
and operating temperature remain open for that candidate.

- **The lead candidate: an exact Dommaschk quasi-axisymmetric vacuum field.** It is a purely
  rational field with two field periods (`Design/DommaschkQA2R`; the two-period symmetry is used
  on the certified tori and is not stated as a theorem about the field). It was found by untrusted
  workstation numerics and then certified in Lean through on-demand modules, standard axioms only
  ([N-31](notes/theory/dommaschk-qa.md), [N-33](notes/theory/dommaschk-kam-certificate.md),
  [N-34](notes/theory/dommaschk-qs-defect.md)). The combined theorem is
  [dommaschk_Q16_embedded](PlasmaLean/Design/DommaschkKamEmbedded.lean).
  - **Exact field:** a vacuum field, `DommaschkQA2R.candidate_vacuum`, in the default build.
  - **Certified tori:** two exact invariant tori C and A, with ι_C = −(85+√5)/361 and
    ι_A = −(19+√5)/89, from an a posteriori KAM theorem applied to 96 × 80 Fourier tori. The tori
    are embedded and their sections are disjoint and ordered along each common polar ray.
  - **C1:** both tori have zero net toroidal current. The singleton transform bounds are
    |ι_C| ≥ 0.24 and |ι_A| ≥ 0.2386, giving |ι| ≥ 0.2386 on the pair.
  - **Quasi-axisymmetry:** on both tori the off-QA Boozer spectral defect is certified at
    ≤ 0.0063 |ι| (C) and ≤ 0.0090 |ι| (A), the strong tier. This meets the decided vacuum criterion
    of question Q-16 on a nested pair.
  - **Scope.** The two certified Boozer charts live on the individual surfaces. A flux-surface
    foliation or a Boozer chart throughout the intervening volume, field-line confinement
    inside the Dommaschk tori, and a thermal trapped-particle bound all require further work.
- **The geometric proof (Q-36).** For a field-line invariant torus with C² profiles, a locally
  C¹ field on the image, and a poloidal angle of winding one, an irrational transform implies
  embeddedness. A one-turn Grönwall estimate propagates coincident points and vanishing section
  tangents. Density and winding exclude repeated points modulo the period and stationary tangents.
  [Reusable theorem](PlasmaLean/Theory/Contract/IrrationalTorus.lean)
- **C1 elsewhere:** the rational stellarator has an embedded KAM torus with
  ι = (75+√5)/562 ≈ 0.137 and zero net toroidal current.
  [Rational stellarator theorem](PlasmaLean/Design/RationalStellaratorEmbedded.lean)
  Its separate field-line theorem gives all-time confinement for initial points inside its
  certified barrier. The C1 current is the Ampère circulation
  μ₀⁻¹∮B·dl around each torus's own poloidal loop; this is audit fix AR-H1, since an earlier
  section-based clause could be satisfied vacuously. Landreman family 2 fails C1
  (`family2_not_currentFreeTransform`, for any family containing a surface whose poloidal loop is
  the family-2 loop in its given parametrisation; invariant tori of family 2 in the contract's
  form are not constructed).
- **C2:**
  - **Contract.** The chart form uses a proved Boozer chart of the physical field
    (`Contract.BoozerModelOf`). Its only field-level instance is the vacuous ∇φ fixture. The
    approved band form is the Lean predicate `BandContract` (a specification fixed before the proof,
    and the claim `GuidingCentreBand` with those inputs), for one Littlejohn species.
    It specifies the trapped birth population, its covered fraction, radial excursion and physical time.
    A quadratic mirror realizes the earlier predicate `GuidingCentreBand` for a point-mass birth
    law; `BandContract` rejects that fixture. Establishing the clause for thermal populations on
    the candidate remains open. [Band test](notes/theory/hamiltonian-bounce-band-test.md)
    `BandContract` was adopted as the band form on 28 November 2026 with an acceptance rule applied
    at review (horizon against the bounce time, excursion against the orbit width, support fixed
    independently of the reference population). [N-213](notes/theory/band-form-fixed-inputs.md)
    A formal band instance now holds for the QA2R field on a certified tube around one field line,
    with a horizon of about a tenth of a half bounce, an envelope-size excursion and a support
    defined through the reference population; the instance does not meet the acceptance rule, and
    these caveats keep the clause open as a design
    claim. On the same tube an orbit theorem with explicit constants holds for single guiding
    centres (label motion at most κt for about 3.5·10⁻⁶ s at the illustrative electron scale).
    [Wide-tube campaign](notes/theory/wide-tube-label-campaign.md)
  - A numerical screen found a change of mirror well at mid-depth. A deeper family on the
    same Dommaschk field passed two grid resolutions, with two candidate winding curves at
    one scaled action. An outward-rounded continuum check encloses the whole launch strip and every field line for ±1/8 toroidal radian. A centred calculation reaches both simple mirrors on a smaller cell and brackets a unique mirror height at the target action. Full-circle drift and physical-time bounds remain open. [Full-strip enclosure](notes/theory/dommaschk-launch-collar.md) · [Local mirrors and action](notes/theory/dommaschk-regular-mirror-cell.md)
  - Directed-interval calculations now separate the target action from both radial faces on six positive-width launch sectors. Two continuous fixed-action curves lie more than 0.045 apart in launch radius throughout each of the tested sectors around 0 and π/2. Their continuation around a full period remains open. [Six phase sectors](notes/theory/dommaschk-phase-faces.md) · [Local action graphs](notes/theory/dommaschk-local-action-graphs.md)
  - On the entire small phase–radius rectangle, the true signed ODE holds through ±331/64, with a nonturning core through ±237/64 radians. The first physical mirrors on both sides, their action, and the connected target level are verified. [Full physical theorem](notes/theory/completed-original-radial-sector.md) · [Passing speed and time](notes/theory/radial-passing-240.md)
  - Lean proves that any path whose action drift is bounded (a hypothesis, not yet derived for guiding centres) and whose action values at two radial faces are separated stays between the faces. To obtain a winding graph, it suffices to check positive radial derivative at the crossings of the selected action. [Face and winding theorems](notes/theory/action-faces-and-winding.md)
  - **Audit of 23 November 2026** ([record](notes/audit/2026-11-23-refresh-audit.md)): no false or
    vacuous theorem was found in the work since 31 October. Two limits of the contract are now
    recorded and open: clause C2 has no non-vacuous instance for any field (AV-M7), and the
    rotational transform of its Boozer chart is defined only modulo integers and is not tied to
    the transform of C1 (AV-M8). For vacuum fields the current bound of C1 carries no information
    (AV-M1); its content is in the invariant tori and their transform.
  - **Audit of 25 November 2026** ([record](notes/audit/2026-11-25-refresh-audit.md)): no false or
    vacuous theorem and no unsound certificate checker in the repository. The headline QA2R C2
    results rested on workstation-generated Lean modules outside the repository (AW-H1, AW-H2);
    these are now the on-demand library `QA2RGenerated`, rebuilt and axiom-checked from the
    repository (`python3 scripts/qa2r/replay.py`). The band form of C2 can be met by a point-mass population and
    an existential horizon, so its current instances carry no confinement content (AW-H3).
    AW-H3 is partly resolved since 28 November 2026: `BandContract` is adopted with the acceptance
    rule above, the Lean definition is not strengthened yet, and no instance meets the rule.
  - **The bridge:** in the Boozer guiding-centre model, quasisymmetry implies omnigeneity, exactly
    and with a per-bounce defect bound (`omnigenousOn_of_exactQS`, `approxOmnigenousOn_of_defect_le`).
    The `exactQA`/`reactorQA` results are statements about a supplied Boozer model.
  - **Not in Lean:** ε_eff.
  - **Alphas:** the alpha results below concern 3.5 MeV alphas, mostly passing orbits, which is at
    most one part of C2.
- **C3 (test beds only):** Mercier stability on a band of Landreman family 2 (current-carrying),
  and Mercier and ballooning stability of a Solov'ev tokamak equilibrium. Nothing for a current-free
  equilibrium. The strict first-order stepped-pressure condition fails on the exact Dommaschk torus A. [Geometric obstruction](notes/theory/dommaschk-interface-obstruction.md) A close-wall cylinder has a period-uniform interface gap under explicit bounds on its plasma and vacuum multipliers. [Cylinder benchmark](notes/theory/cylinder-interface-stability.md)
- **C4:** the Dommaschk vacuum example has two nested invariant surfaces. Constructing an
  equilibrium with nested surfaces throughout a finite-pressure region remains open for a
  current-free stellarator. Existing finite-β examples are symmetric models and the
  current-carrying Landreman families.
- **C5 (tokamak model and 0-D only):** a burn-temperature band holds on a Solov'ev (tokamak) field
  for every *supplied* transport solution. On stellarator parameters there are only 0-D windows and
  proved obstructions at measured confinement factors.

The next priorities (choices for the maintainer):
- C2 for the actual field: a band instance meeting the acceptance rule (for QA2R a horizon of at
  least a bounce, which the direct drift bound cannot give), an approximate Boozer chart with a
  certified defect, or another route;
- ε_eff in Lean;
- a current-free finite-β equilibrium near the certified vacuum tori.

The earliest checked results (14 October 2026) are source-free Maxwell identities for closed
filament fields; the Suydam interchange criterion in both directions; Newcomb/Riccati
stability certificates discharged by an exact polynomial checker; and two exact
finite-pressure equilibria (toroidal Solov'ev, and a nonaxisymmetric helically symmetric
one at 5 T and 4% β) verified against the kernel force-balance law, with all-time
full-orbit confinement theorems via Noether's canonical momentum. These are idealized
symmetric models: no coil-produced stellarator, all-mode MHD stability or 3.5 MeV alpha
confinement is certified.

On 20 October an [implementation plan](notes/implementation-plan.md) was fixed. It cycles
between theory, certificate techniques and a ladder of successively realistic models, targeting
both confinement and keeping the plasma hot. Ten phases are complete, and Phases 11, 14, 15 and 16 are in progress. Since 30 October the work has
been organized by the stellarator contract and the research graph (below), which led to the Dommaschk
certification above. The earlier results by topic, with their role under the contract:

- **one field with a pressure-budget band (a tokamak model for C5, not a candidate):** one exact Solov'ev field satisfies force balance with
  the offset pressure p_eq + 40 kPa; every 3.5 MeV alpha orbit born in the core stays confined for all time
  (full Lorentz orbits; such orbits are proved to exist for all time from every admissible birth
  point, `reactor_alpha_born_confined`); and for *every* classical solution of the radial transport model that starts in a
  certified band, the core stays at or above 10 keV and the plasma pressure stays within the budget
  p ≤ p_eq + 40 kPa for all time. The existence of such a solution is assumed, not proved, and the
  thermal pressure is bounded by the budget, not equal to the force-balance pressure. This is proved on
  the equilibrium's own flux geometry (`solovev_one_plasma_actual`; with the coarea step derived,
  `solovev_one_plasma_actual_coarea`), at high Q (`solovev_one_plasma_highQ_actual`) and up to
  ignition with zero auxiliary heating and a 90 kPa offset (`solovev_one_plasma_ignited_actual`);
- **first stellarator field (C1 and C4 in vacuum; C2 unknown):** an exact non-axisymmetric vacuum field with two field periods and
  stellarator symmetry, whose magnetic axis is linearly elliptic and whose field lines near the
  axis are **confined for all time**: a verified explicit-constant KAM theorem produces an exact
  invariant torus around the axis, and every field line starting inside it stays inside forever
  (field lines proved to exist and be unique; vacuum model field); passing 3.5 MeV alpha guiding
  centres (μ = 0, Littlejohn model) are also confined for all time: with v∥ > 0 for every
  B₀R₀ ∈ [67.95, 69.99] T·m, with v∥ < 0 at the design B₀R₀, and with μ > 0 for every pitch parameter λ ∈ [0, 1/4] (the limit of the
  passing argument) at one energy and one B₀R₀;
  over the energy window |E − 3.5 MeV| ≤ 0.4 eV × λ ∈ [0, 1/16] the confined initial velocities
  form a set of positive measure in 3-D velocity space, but only in a narrow energy band and at one
  B₀R₀ (these heavy certificates are on-demand top modules, outside the default build);
- **coils:** a concrete set of closed polygonal coils produces a field whose lines near the axis
  are certified to stay confined for 52 toroidal transits (field-line existence assumed; the
  toroidal-field return conductor is idealized, placed at 10⁶ R₀);
- **finite β without axisymmetry (C3/C4 test beds; they carry net toroidal current, so not
  current-free):** explicit finite-pressure, non-axisymmetric toroidal
  equilibria (Landreman families 1 and 2, the latter with proved shear; idealized) satisfy the
  kernel force balance; family 1 satisfies in Lean the hypotheses of a Grad counterexample in the formulation of
  Cardona et al. (Conjecture 2.5): smooth MHS, toroidal level sets, non-constant pressure, no continuous
  Euclidean symmetry. All its field lines are closed (ι ≡ 2), so it is non-generic. This is mathematical
  infrastructure, not design progress. Neither family is weakly quasisymmetric on a region containing its
  magnetic axis; family 1 is Mercier-unstable, while family 2 at low β (λ = 200) has a
  certified Mercier-stable band of flux surfaces (flux labels derived from the field; the
  Landreman–Jorge Mercier formula is supplied); its ideal
  ballooning stability is reduced exactly to one pointwise certificate and is numerically stable
  (tail margin ×2.36–×9.39 in pressure), but **no certificate has been found**;
- **stability (tokamak model):** Mercier stability and ideal-ballooning stability of the Solov'ev equilibrium are certified
  on every flux surface (with the standard reductions supplied);
- **near-quasisymmetric alphas:** passing alphas are held for 0.19 s (orbits away from the magnetic axis);
- **burn windows** follow from the IPB98 and ISS04 scaling laws;
- **validation:** a slab Grad–Shafranov equilibrium with an exponential profile is validated;
- **screw pinch:** Newcomb stability is proved for every mode with m ≠ 0 (Newcomb's reduced
  form of δW is supplied).

Heavy certificates are offloaded through a workstation pipeline (Phase 15) and re-checked on the
laptop before merging; on-demand results are spot-checked rather than rebuilt in full, and compiled
modules can be copied between machines; see [Workstation.md](Workstation.md). The KAM certificate checks
peak at 4.3 GB per process; the one module that exceeded the 6 GB laptop target
(`LandremanFamily2MercierStable`, 6.17–6.74 GB) is now split into parts peaking at most 2.74 GB, so every
module with a recorded peak is within the target (the four `NearAxisQAAveraged` parts have no
recorded individual peaks). Large checks are being rewritten as explicit
proof-term certificates (Phase 16): `decide +kernel` is down from about 28,700 uses to 1,971
lines containing it (130 lines in the default build, after the Landreman outer arcs were converted).

The library uses standard axioms only (no project axioms). See the
[progress slideshow](docs/slides.html) and the [latest report](progress/2026-10-30-progress-15.md).

## Code structure

```text
PlasmaLean.lean             Public library imports
PlasmaLean/
  Kernel/                  Explicit model definitions and laws
  Sanity/                  Consistent examples and counterchecks
  Theory/                  Geometry, fields, equilibrium, stability, kinetic and engineering results
  Certificates/            Exact arithmetic and proved numerical checkers
  Bridge/                  Common-candidate and witness contracts
  Design/                  Vacuum fixture, exact equilibria and confinement/stability examples
notes/                     Plan, research notes and specifications (see "Notes and the research graph")
  implementation-plan.md   Plan of record: the contract, the research graph (goals, questions, notes),
                           audit status, work selection, dated logs
  theory/                  Research notes N-*, one file each, indexed in theory/README.md
  formalization/           Model contracts (00, normative) and topic specifications 01–09
  audit/                   Strict audit records with finding IDs
  goals/                   How to state goals (method.md); goal proposals N-22
  design/                  Design notes (vacuum demonstrator, N-23)
  note-template.md         Template every research note follows
progress/                  Dated evidence, task status and slideshow content
docs/                      Static website, slides, and GettingStarted.md (the workflow)
scripts/                   Setup, axiom audit, website generation, oracles and workstation pipeline
.agents/skills/            Agent skills (`.claude` is a symlink to `.agents`)
```

## Getting started

The workflow for users and agents (the [LeanTheory](https://github.com/siddhartha-gadgil/LeanTheory)
method, which was extracted from this project, with the stellarator domain filled in) is described in
[docs/GettingStarted.md](docs/GettingStarted.md): the project graph, the architecture, a work unit
from setup to the validity gate, the ways to interact, and copy-paste prompts for agents.

On Linux or macOS, the idempotent setup script installs `elan` if needed (the Lean version is the
one pinned in `lean-toolchain`), fetches the Mathlib cache and builds the default library:

```sh
scripts/setup.sh --check-axioms     # also run the axiom audit
scripts/setup.sh --no-build         # only elan and the Mathlib cache
scripts/setup.sh --python --no-build && source .venv-ws/bin/activate   # Python for oracle scripts
```

Request the Python environment only when a task needs it, and activate `.venv-ws` in every new shell
rather than installing project packages globally.

The default build is large (several hundred certificate modules); use at most 12 GB of Lean
memory at a time, build stale heavy modules alone and at most 3 light ones at once (see
[scripts/README.md](scripts/README.md) and [Workstation.md](Workstation.md)).

## Working with agents

PlasmaLean develops theory as well as formalizing it while designing stellarators. The agent
skills (`.agents/skills/`, entry point `plasmalean-develop-theory`) understand a few conventions:

- **`start`**: the first command in a new or unfamiliar checkout. The agent strictly audits the
  existing code, especially every kernel declaration, records the audited commit and findings, and
  then summarizes the status and offers ready choices. No new theory is built on an unaudited
  foundation.
- **`work status`** (or **`summarise work`** / **`summarize work`**): goals, questions, the verified frontier, active and blocked notes, ready choices.
- **`work on G-…`, `Q-…`, `N-…`** or a topic: one coherent work unit on that item (literature,
  discovery, counterexample search, numerics, proof or Lean formalization), followed by an update of
  the notes and the plan.
- **`try to prove <claim>`**: a structured proof attempt on a precise claim (skill
  `plasmalean-try-to-prove`, running `plasmalean-reasoning-loop`), ending in a proof, checked in
  Lean drafts where possible, or a failure report with the precise obstacle.
- **`explore <question>`**: an open-ended investigation (skill `plasmalean-explore-mathematics`):
  ranked questions, probes, examples and counterexamples, and stress-tested conjectures, ending
  in a research brief. Both keep their work in a task folder under `notes/reasoning/`, supported by
  `plasmalean-examples-counterexamples` and `plasmalean-proof-techniques`.
- **`evolve <problem>`** (or **`optimize … subject to …`**): an evolutionary search, in the
  AlphaEvolve pattern, for a Lean term (exact data such as coefficients or coil parameters) that
  satisfies constraints proved in Lean and maximizes or minimizes a measure (skill
  `plasmalean-evolve-optimize`). Candidates are checked and measured on the **task server**
  `theory_server` (`lake exe theory_server`, a local HTTP server with Mathlib and PlasmaLean
  loaded; `scripts/theory_server/ensure_server.sh`), which also serves quick `check` and `eval`
  requests and a web page for trying them. It holds about 9 GB while running, so it counts against
  the laptop budget.
- **`keep working`**: autonomous mode; the agent repeatedly picks the most valuable ready item and
  continues until a user decision is needed or nothing useful is ready.
- **`add a note`** (or **`make a note`**, **`record this`**): record the outcome of a discussion, result,
  failure, source assessment or design decision as a registered research note (skill
  `plasmalean-add-note`), or update an existing note to its current state.
- **`update notes`** (or **`modify notes`**, **`add notes`**): change what the notes say. The agent surveys the notes
  and their metadata, edits in place only notes with no Lean implementation, and records every
  other change as a new note: a *method note* for an additional approach, or a *patch note* for a
  change to a wholly or partially implemented note (skill `plasmalean-modify-notes`).
- **`update notes from <files>`**: the same, with the changes coming from given theory sources
  (papers, a colleague's brief, drafts, Lean files from elsewhere). The agent reads them in full,
  extracts each claim with its kind and locator, checks it against the compiled Lean code and the
  notes (re-deriving explicit formulas where cheap) and with the reasoning tools (source study,
  techniques, examples, stress tests), records a source-assessment note, and then updates the notes
  by the same rule (skill `plasmalean-update-notes-from`).
- **`update from workstation`**: review, re-check and merge workstation runs (skill
  `plasmalean-workstation-update`); the workstation can run an unattended poller that executes the
  commands the laptop queues in `scripts/workstation/next.sh`.

The **research graph** lives in [notes/implementation-plan.md](notes/implementation-plan.md): goals
(`G-*`), questions (`Q-*`) and research notes (`N-*`, written with
[notes/note-template.md](notes/note-template.md)) with their dependencies, status and barriers.
**Lean is the validity gate**: a result counts as established only when a named Lean declaration
compiles with the standard axioms; sketches, sourced theorems and numerics stay explicitly
conditional. The workflow guards against two failure modes: **research drift** (long runs that
lose the motivating question, repeat abandoned approaches or silently change definitions) and
**validity drift** (a plausible argument, sampled computation or cited result treated as if it
had been checked under the exact hypotheses needed downstream).

## Notes and the research graph

All planning and theory development is recorded in `notes/`, in a fixed structure.

- **The plan of record,** [notes/implementation-plan.md](notes/implementation-plan.md), holds:
  - the stellarator contract;
  - the research graph: a goal registry (RG.1, `G-*`), a question registry (RG.2, `Q-*`) and a note
    registry with dependency edges (RG.3, `N-*`);
  - the strict-audit status (RG.4), the work-selection rules (RG.5) and the definition of done
    with the evidence gates (RG.6);
  - dated progress logs (§9, §10, §13).
- **Research notes** live in [notes/theory/](notes/theory/README.md), one file per note. A few
  topic notes (N-18 to N-21, N-25), the goal proposals (`notes/goals/`, N-22) and the design note
  (`notes/design/`, N-23) sit elsewhere in `notes/`, indexed in [notes/README.md](notes/README.md).
  - Each note has a stable ID `N-k`, a row in RG.3 and a line in the index `notes/theory/README.md`.
  - Each note starts with the metadata table of [notes/note-template.md](notes/note-template.md):
    kind, what it addresses, dependencies, difficulty, status, Lean evidence, audit evidence, last
    update.
  - The body follows the template's sections: purpose and scope, dependencies, sources, theory
    development, claims and evidence, barriers and readiness, outputs.
  - Every claim carries exactly one status: conjecture, proof sketch, complete proof, numerical
    observation (untrusted), sourced theorem, or compiled Lean theorem with its declaration name.
- **Specifications** live in [notes/formalization/](notes/formalization/00-model-contracts.md).
  `00-model-contracts.md` is normative: model contracts, and C1–C5 in Lean form.
- **Goals.** [notes/goals/method.md](notes/goals/method.md) explains how to choose and state goals
  and questions: outputs before methods, kinds of uncertainty, checkable obligations, shared
  scenario records, activation rules.
- **Audit records** live in [notes/audit/](notes/audit/). Findings have IDs, such as AR-H1 and
  AC-1, with severity and resolution.
- **Implemented notes keep their content.** A note that is wholly or partially implemented in Lean
  is the specification its code was built against, so it is not rewritten.
  - It only gets bookkeeping: implementation progress in its Status and Lean evidence rows, and
    pointers to later notes.
  - A changed method, target, statement or plan becomes a new note that depends on it: a *method
    note* (an additional or alternative approach) or a *patch note* (with a `Patches` row naming
    the changed sections, and the effect on the existing declarations).
  - A note is read as the original plus its patches. Many patches are consolidated into a new
    note.
  - `scripts/notes/implementation_status.py` classifies notes from their metadata as `none`,
    `partial` or `whole`.
- **Workflow.** Notes are updated after every work unit, including failures. A note without
  implementation is rewritten to its current state rather than appended to indefinitely. No note
  file exists without registration. The agents follow this through the skills
  `plasmalean-develop-theory`, `plasmalean-add-note`, `plasmalean-modify-notes` and
  `plasmalean-update-notes-from`.

## Policies

- **No `decide` of any kind** (`decide`, `decide +kernel`, `decide_cbv`, `native_decide`) in new
  code. Use `norm_num` or `rfl` for a few closed facts, `kernel_fact`, `bool_cert` or `eval_cert`
  for medium checks, and explicit proof-term certificates (the SubsetSum pattern, Kronecker
  certificates) for large ones. The remaining `decide +kernel` lines are legacy, being removed
  under Phase 16.
- **Standard axioms only:** `scripts/check_axioms.lean` (default build) and
  `scripts/check_axioms_heavy.lean` (on-demand modules) report only `propext`, `Classical.choice`
  and `Quot.sound`. No `sorry`, `admit` or `axiom`; model laws are typeclass hypotheses.
- **Zero warnings** in `lake build`, including the 100-character line linter.
- **At most 12 GB of Lean memory at a time** (raised from 6 GB per process on 4 November 2026):
  split large certificates over several modules, build stale heavy modules alone and at most 3
  light ones at once. First builds of very heavy certificates go to the workstation.
- Every module, definition and theorem has a docstring. Every new law has the sanity triad
  (degenerate case, instance, counterexample) plus risk-specific checks. Every certificate format
  has accepted and rejected fixtures.
- **Strict audits include previous code:** on `start`, every kernel declaration is inventoried and
  red-teamed, the build and axiom audit run, and the audited commit is recorded. Every defect found
  gets a compiled regression check.
- **Lean is the validity gate,** and implemented notes keep their content (see "Notes and the
  research graph").

## Build and audit

Lean is pinned to v4.37.0. The only direct dependency is
[TauCeti](https://github.com/TauCetiProject/TauCeti) at tag `v4.37.0`; Mathlib comes in
transitively, at the commit pinned by TauCeti. From the repository root:

```sh
scripts/get_cache.sh   # download prebuilt Mathlib and TauCeti outputs
lake build
lake env lean scripts/check_axioms.lean
node scripts/generate_handbook.mjs
node scripts/check_site.mjs
```

For a targeted build, run `scripts/get_cache.sh --mappings-only` first.
This downloads the prebuilt Mathlib files and the index of TauCeti’s trusted cache.
Lake then fetches the TauCeti modules needed by the requested target.

Import `PlasmaLean` for the public library, or a specific module.
Model laws are hypotheses, not new axioms. The audit rejects
unexpected logical axioms in every declaration owned by a project module.

## Read the program

The [website](docs/index.html) retains the original motivations and interactive
graphics and links to the [slideshow](docs/slides.html),
[handbook](docs/handbook.html) and task progress. Source
plans live in [notes/domain-libraries.md](notes/domain-libraries.md) and
[notes/formalization/](notes/formalization/08-roadmap.md). They retain their original
planning context; the dated progress ledger identifies subsequent compiled work.

After each run, refresh [progress/slideshow.json](progress/slideshow.json) alongside
the report and task status, then regenerate and check the site with the commands
above. The slides support keyboard navigation, a read-all view and printing.

## Contributions

I, Siddhartha Gadgil, am the maintainer of this repository. I am on the faculty of the Indian Institute of Science (IISc), and also (currently) a chief scientist at [Emergence Research](https://east.emergence.ai/). The AI tokens used to build the code and notes on this site came from three sources, which can be told apart by the commit authors:

- **Emergence.** Commits by `sidd-gadgil` (author email at emergence.ai), 12 October – 3 November 2026, used tokens generously sponsored by Emergence.
- **IISc and Renaissance Philanthropy.** Commits by `siddhartha-gadgil` (author email at gmail.com) used my IISc subscription to Claude Code, or Codex tokens funded by my [Renaissance Philanthropy](https://www.renaissancephilanthropy.org/) grant.
- **Workstation runs.** Commits authored as `gadgil` come from a workstation at IISc bought with the Renaissance Philanthropy grant. Before 3 November 2026 these runs were computation only and used no AI tokens; later runs used the IISc and Renaissance Philanthropy sources above.
