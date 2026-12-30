# A ten-second kinetic–Maxwell pulse from a stepped stellarator equilibrium

[Read the printable draft](main.pdf) · [LaTeX source](main.tex) · [Companion article on finite coils and the ideal energy minimum](../finite-coils/)

AI-assisted working draft for review. OpenAI Codex (GPT-6) and ChatGPT assisted with research, mathematical development, Lean proof generation, writing and editing. Codex generated the figure code. This revision used Codex CLI 0.180.0 on 30 December 2026. Independent review is pending.

## What to check

The main result concerns a particular gated six-population model. Two pressure sheets of a coil-supported magnetic equilibrium are released into the kinetic–Maxwell equations. In the abrupt experiment the discharge starts with zero particle current. A second preparation assigns the current to the particles in smooth layers with zero total momentum density and exact stress balance at launch. Planar comparison in the first case and locally homogeneous comparison in the second give momentum bounds independent of the spatial enlargement. Causal separation protects the homogeneous reacting regions for ten seconds.

| Question | Reading |
|---|---|
| What is prescribed at launch and what moves? | [Theorem 1.1 and magnetic input](launch.tex) |
| Which collision rates, active windows and sources enter the weak equations? | [Model and energy identities](model.tex) |
| How is the burn certified beyond a rate at the initial temperature? | [Incident windows, depletion and stored fast-ion energy](calibration.tex) |
| What removes the auxiliary momentum stop? | [Compactness](compactness.tex), [planar solution](sheet.tex), [three-dimensional comparison](comparison.tex), [broad layers and fixed widths](matched.tex) |
| Which counts and fluxes are measured on the same solutions? | [Spatial estimates, cuts and energy](observations.tex) |
| Who reaches a torus and how often? | [First exits, repeated passages and the magnetic orbit estimate](matched.tex) |
| How does the initial electric energy depend on the preparation? | [Prescribed release and the cubic law](switch.tex), [smooth current matching and the quartic law](matched.tex) |
| What is testable, and what changes for a longer pulse? | [Fast helium, local heat extraction, radiation and dilution](physics.tex) |
| What does a formal statement about a common device give? | [Quantifiers, assumptions and Lean guide](proofs.tex) |

For either launch the manuscript bounds the consumed fraction between 9.32% and 11.54% at sufficiently large size. The sharper bounds in the paper weight the core and shell by their reference electron counts. A single smooth launch works for all six nonnegative angular coefficients, with no prescribed upper bound. The momentum cap, width and length precede the coefficients. Angular regularization accuracy depends on them, and a weak solution is selected separately for each setting. At this launch the energy in every electric field component starts at order four in time, even in an arbitrarily dilute band next to vacuum. At fixed launch the quartic coefficient of total electric energy grows like (1 + α_D + α_e)². This growth also holds in every fixed direction, with at most one exceptional axis in the dilute band. Set R = α_D + α_e. On a winding with the outer sheet current spanning three dimensions, at large R every component energy on any vessel region containing a fixed outer band is comparable to t² min(1, Rt)² on a common initial interval. For a fixed relative tolerance between zero and one, the exposures Rt at the end of initial quartic accuracy and at the last accurate time both approach the unique root computed from the readout and the proportions (α_D, α_e)/R. The errors are uniform over readings including that band, rate mixtures and all four other coefficients. When both exposures tend to infinity as t tends to zero, energy divided by t² reaches the limit for complete loss of the launch current. When one exposure diverges and the other has a finite limit, the limiting energy ratio is positive and strictly smaller.

At fixed α_D and α_e = 0, fast tritium scattering can still end quartic accuracy on the time scale 1/α_T. This example uses an oblique field component on a patch near vacuum together with a sufficiently thin band. The band and tolerance depend on α_D. It gives no such conclusion for total energy or the band alone.

Taking the short-time limit first and then enlarging the geometry at fixed layer width gives separate positive surface integrals for the longitudinal and transverse parts. Both limits scale inversely with layer thickness. The longitudinal coefficient is independent of angular scattering. The transverse coefficient increases with deuteron and electron scattering. The whole-vessel argument in [Section 10](physics.tex) bounds contamination of the intermediate band by the transition layers and extends the measured comparison to either launch at sufficiently large size.

Signed electron transport vanishes on both marked tori and on interior balls. If repeated passages in both directions are capped at 1% of the initial electron count inside even one such surface, the model requires an enclosing radius of at least 107,025,907,506 metres, an enclosed volume above 5.132 × 10³³ m³ and a prescribed launch input above 4.11 × 10³⁹ J. This optional test uses the isotropic core spectra. It gives no minimum loss or first-exit probability.

For each of the four thermal species, the number of distinct active histories reaching a given marked torus in the smooth pulse is between positive multiples of ℓ²/√max(1, α). The constants precede the width, length ℓ and six rates. Here α is the species coefficient in (keV/c)³ per second. Later births and arrivals from both sides count. Each active history counts once. A reset can create a new history. The enclosed initial electron stock is proportional to ℓ³ and provides a common denominator, including for thermal helium, absent at launch. The pressure interfaces in evolving fields have the upper bound only.

For all four thermal species, including helium, one-way kinetic flux counts every passage, including returns. The mean count per visitor grows like √max(1, α). Sample by passages in either one direction. At large angular coefficient α, the median delay until the next crossing in the opposite direction is of order 1/α. More generally, given any allowed exceptional fraction, one interval (a/α, B/α] covers all but this fraction of passages once α ≥ B and the device is sufficiently large. The denominator includes passages with no return before the record ends. The constants work for both tori and all four species. No independence of successive returns is assumed. Weighting each transversal encounter by its kinetic energy gives precisely the corresponding one-way energy flux. The identity accepts nonnegative Borel functions, including sharp time and momentum windows. The model also bounds the number of distinct histories exiting from inside and the kinetic energy they carry by half the corresponding two-way flux. With zero angular scattering for the species and a field of at least 1 T on the marks, almost every visitor starts within 18.3 cm for D, 22.5 cm for T or 1.27 mm for electrons, at sufficiently large size.

Protecting the background field by causal separation forces a ball of radius 6,895,226,534 m inside the inner pressure region. This excludes sub-metre, 10 m and kilometre enclosures for the smooth construction, independently of the gross cap. No inference about a laboratory device where waves reach the marked surfaces follows from this size test.

The gain counts accepted events at 17,589 keV each on an absorbed input of 50 keV per initial electron, including preparation loss. It excludes plant costs, field preparation, extraction power and electricity conversion. The model specifies the controller, free–free loss, angular diffusion, product directions and conversion clock. Net cyclotron escape is absent from the main law. The additional cooling and photon tests state their own assumptions. There is no effective laboratory size estimate, solution uniqueness theorem or engineering claim.

In the model the pressure controller withdraws more than 90% of the kinetic energy transferred by fast-helium conversion on every interval from launch. The two cumulative amounts cross once, between three and eight seconds. The controller acts on the electrons, so this comparison does not identify which particles supplied the heat. See Proposition 10.5 for the integrated energy balances.

## Revision ledger

Each article link points to the source file at its own immutable revision. Search that file for the printed declaration name or its final component in the enclosing namespace.

- The [reference monograph](https://github.com/siddhartha-gadgil/PlasmaLean/tree/99291fb00b251da79b59c5e0668d4c149f3139ad/paper) records progress through [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f279106ef49b34a0edcc6ef3f06da5cc5dd9f0).
- The article's [common-device theorem at eefdd08f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/eefdd08f926ffcb63e22e4bf40c4a4856291ea3d/PlasmaLean/Design/CircularMovingGraphRelSpatialCommonDevice.lean) shares the winding and stored wall. Each pulse property retains its own scale and solution quantifiers. The simultaneous witnesses carry additional hypotheses.
- At [fc2a9f7f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/fc2a9f7f153ad2885fd0ff7e1fb7feb87be60f16/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionNominal.lean) the physical reaction law, six weak equations and measured powers are tied to the same data. [The longer experiment](https://github.com/siddhartha-gadgil/PlasmaLean/blob/fc2a9f7f153ad2885fd0ff7e1fb7feb87be60f16/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionPulse.lean) changes size, clock, density and rates.
- At [c9486d1f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c9486d1f4248f5a2eea4643691e422d6e322dc18/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingMeasured.lean) the local cooling allowance and escape tests distinguish equality of all six source slots from an energy-only identity.
- At [5c73158c](https://github.com/siddhartha-gadgil/PlasmaLean/blob/5c73158cb8d769a21ccdb1006407fec3ecb55bf3/PlasmaLean/Design/CircularMovingGraphRelDiagnosticVolumes.lean) the measured fast-helium inventory and neutron birth rate obey the same diagnostic on any protected positive-volume region, including mixtures of both zones.
- At [172a88a8](https://github.com/siddhartha-gadgil/PlasmaLean/blob/172a88a8501c8f09ea262dc54e33d360da4bbccc/PlasmaLean/Design/CircularMovingGraphRelDiagnosticInstruments.lean) the same reading is available from the total helium spectrum with explicit energy thresholds and instrument errors.
- At [2cebb67b](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2cebb67b8d866fc327cfe85ed5bf6c4cdaf26be7/PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyObserved.lean) one reaction measure counts events through each observation time and records the active and converted helium on the same physical sample.
- At [ed69831b](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ed69831b4c6ae2a804c0b026622ff759c8d4e9bd/PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory.lean) the helium conversion law, fast and thermal motions, and the daughter inventory refer to the same reaction histories.
- At [d98f98e2](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d98f98e270c5a75b15102c75c25d3d805846c531/PlasmaLean/Design/CircularMovingGraphMaxwellPromptEnergy.lean) the fixed-scale Maxwell slopes are conditional on resolving detector tests. The first-wave profiles, inward energy transfer and localized quadratic remainder are independent paper results. The [earlier integral argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/406ef690eb3bde05a8b00fc5490ec7ad74f2fde3/paper/kinetic-pulse/comparison.tex) checks the energy coefficients separately.
- At [fa5ae297](https://github.com/siddhartha-gadgil/PlasmaLean/blob/fa5ae297b2deaefd19e50f6ecd2ff233adae02d9/PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragMixture.lean) the count comparison covers the protected conversion signal and abstract drag mixtures with independent detector errors.
- At [a636c6b5](https://github.com/siddhartha-gadgil/PlasmaLean/blob/a636c6b553d7c57210c354f45a1aa001921b120c/PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragPulse.lean) the drag survey uses the measured pulse's marked birth law. Its age marginals reproduce the production rate at the corresponding birth times. It compares two particle models with that source held fixed.
- At [d8afa726](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d8afa726afe566e630dbe71e88dcf1ffeebc6a3c/PlasmaLean/Design/CircularMovingGraphMaxwellPromptWinding.lean) the corrected reference equilibrium supplies the detector hypotheses for any continuous forcing with values in the space of square-integrable fields.
- At [474f7ecd](https://github.com/siddhartha-gadgil/PlasmaLean/blob/474f7ecd598c194f6bfc6e736d007ec7a42dd486/PlasmaLean/Design/CircularMovingGraphMaxwellPromptPulse.lean) each metered solution with the given wall and fixed dilation at least one has both whole-space slopes in normalized variables. The integral in time uses the actual nonlinear current.
- At [2ecb0a57](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2ecb0a57633df4e80ff7601af0c3c815637eca32/PlasmaLean/Design/CircularMovingGraphRelDiagnosticDragAbsolute.lean) the exact counts predicted by slowing have a lower bound in terms of the measured neutron birth rate and the time to cross the energy band.
- At [d4b775bc](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d4b775bc98fb80efa290ad949bf2c06c5fb35fe7/PlasmaLean/Design/CircularMovingGraphMaxwellPromptVessel.lean) both energy slopes are measured within the physical vessel in watts, at fixed winding and scale. They concern electric energy and the square of the magnetic field change.
- At [6fc33eec](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6fc33eec4abe7e74864dd7367da1635bf5e18d88/PlasmaLean/Design/CircularMovingGraphRelFirstFluxCoefficients.lean) the half-space charge and kinetic power coefficients obey the bounds for the same launch profiles. Their identification with limits of the fluxes is a separate argument in [Section 7](observations.tex).
- At [7ee7cb37](https://github.com/siddhartha-gadgil/PlasmaLean/blob/7ee7cb37876c720095f3aad2d0b02c87e6ed2ae5/PlasmaLean/Design/CircularMovingGraphMaxwellPromptMinimum.lean) one field cap on the lower-pressure side of each face yields a power bound. The scalar minimum is attained for aligned fields and the total coefficient is strictly positive even without a specified cap.
- At [9581e5e6](https://github.com/siddhartha-gadgil/PlasmaLean/blob/9581e5e6aa05d980b846efd3517203dc4f7dcc7a/PlasmaLean/Design/CircularMovingGraphMaxwellPromptTransfer.lean) the signed magnetic energy supplies the electric signal, and [the ballistic limits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/9581e5e6aa05d980b846efd3517203dc4f7dcc7a/PlasmaLean/Design/CircularMovingGraphRelFirstFluxReadings.lean) are proved by sweeping the initial law across each surface.
- At [70ba17e5](https://github.com/siddhartha-gadgil/PlasmaLean/blob/70ba17e5e8c33edb8b7820f0a12aac0a206d847b/PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandCompare.lean) the accepted helium count divided by the neutron birth rate is below 4 ms for conversion and above 7 ms for drag at nominal density, with the specified leakage, throughput and calibration. The additive error enters after calibration and scales with the true neutron birth rate. [A single hard band](https://github.com/siddhartha-gadgil/PlasmaLean/blob/70ba17e5e8c33edb8b7820f0a12aac0a206d847b/PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandHard.lean) also separates the predictions. The formal tests use full angular coverage and fixed times. The angular selection and shared exposure arguments in the paper assume isotropic laws and matching weights.
- At [5617d935](https://github.com/siddhartha-gadgil/PlasmaLean/blob/5617d9358b6a5192564f975b06d52955827cfee2/PlasmaLean/Design/CircularMovingGraphRelDiagnosticBandGaussianComparison.lean) the comparison is proved for a centred Gaussian response of standard deviation up to 100 keV in the 500–1300 keV band. This is a synthetic response specification.
- At [83c79f75](https://github.com/siddhartha-gadgil/PlasmaLean/blob/83c79f753b3ea56b8fdfe48a7c7ad25b2bb3053e/PlasmaLean/Design/CircularMovingGraphRelFirstFluxRadialDerivative.lean) the cumulative signed transfers acquire an exact right derivative for smooth radial momentum tests under the weak balance and a prescribed jump.
- At [6a72b9a2](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6a72b9a2f6c96930332d5568f427b29a36c71bf9/PlasmaLean/Design/CircularMovingGraphMaxwellPromptDelayedRelease.lean) the two prescribed squared-field asymptotics use the mean of the minimum of two release ages.
- At [ec8cb548](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ec8cb5489c4780f17d819a19d3b1fb26320298a4/PlasmaLean/Design/CircularMovingGraphRelFirstFluxSample.lean) the charge and kinetic transfer inequalities hold on a common short interval for both interfaces of a scaled pulse.
- At [462bff63](https://github.com/siddhartha-gadgil/PlasmaLean/blob/462bff63371893d3e661182d7e8b6081a900c491/PlasmaLean/Design/CircularMovingGraphRelFirstFluxFixedNormal.lean) interior smooth probes give the initial electric flux derivative on each fixed face at vacuum permittivity.
- At [63440ac8](https://github.com/siddhartha-gadgil/PlasmaLean/blob/63440ac8b7177a7397942fa22ae10c615ee31df3/PlasmaLean/Design/CircularMovingGraphMaxwellPromptLinearSwitch.lean) a prescribed linear switch gives the cubic coefficient for both field readings on the actual geometry. The kinetic response to the prescribed switch is a paper proof.
- At [07fc54a8](https://github.com/siddhartha-gadgil/PlasmaLean/blob/07fc54a84732580135a0356ef46b51743cd4f5be/PlasmaLean/Design/CircularMovingGraphRelMatchedTolerance.lean) the matched-launch moment calculation has a relative smallness criterion. See the later spatial result below for the assumptions needed to assemble these densities.
- At [6e03e866](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6e03e8662a3206f809a1d42368389f15e0d69e58/PlasmaLean/Design/CircularMovingGraphRelLayerPressure.lean) the scaled radial packet with dipole and traceless quadrupole corrections has exact directional stress, count, charge, momentum and velocity moments. Positivity requires the shape to be nonnegative on the radial support.
- At [928a413c](https://github.com/siddhartha-gadgil/PlasmaLean/blob/928a413ccdc829623a801cee04cd485549eb5461/PlasmaLean/Design/CircularMovingGraphRelMatchedUniform.lean) a single relative tolerance gives all three nonnegative densities, the exact charge, momentum, current and stress readings, and uniform support and phase bounds at every local momentum scale in (0,1]. The scalar pressure input precedes the symmetric stress correction.
- At [ba8037a6](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ba8037a68759c1182bfb08539b9e3c6c610f4be6/PlasmaLean/Design/CircularMovingGraphRelMatchedPreparation.lean) the calibrated data recover the original radial profile off a corrected region. [The charge and current identities](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ba8037a68759c1182bfb08539b9e3c6c610f4be6/PlasmaLean/Design/CircularMovingGraphRelMatchedObservable.lean) apply to a phase density agreeing with those data almost everywhere.
- At [b9f437e6](https://github.com/siddhartha-gadgil/PlasmaLean/blob/b9f437e680bc1e0da7d54e41b3c858fc314e1596/PlasmaLean/Design/CircularMovingGraphRelMatchedRealize.lean) the [reference conditions](https://github.com/siddhartha-gadgil/PlasmaLean/blob/b9f437e680bc1e0da7d54e41b3c858fc314e1596/PlasmaLean/Design/CircularMovingGraphRelMatchedInput.lean) suffice for the smooth six-species launch. They include two-sided rolling balls, a local sheet area estimate, bounded sheet and pressure data and a small symmetric stress. The actual device now supplies the geometric and current inputs as described below.
- At [ed4ca6fa](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ed4ca6fa7dea1cbcb8a94286937d4f8115f3a36f/PlasmaLean/Design/CircularMovingGraphRelMatchedSurface.lean) the two corrected interfaces have a common positive rolling radius. [Local area bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/ed4ca6fa7dea1cbcb8a94286937d4f8115f3a36f/PlasmaLean/Design/CircularMovingGraphRelMatchedSurfaceArea.lean) hold at every centre and every sufficiently small positive radius.
- At [d3d7a1e8](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d3d7a1e8a6e0e0da2b2d99b2fd6336692ffe1c81/PlasmaLean/Design/CircularMovingGraphRelWithdrawalSample.lean) the abrupt experiment realizes Proposition 10.5, including the unique crossing of the two cumulative energies. The [whole-vessel estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d3d7a1e8a6e0e0da2b2d99b2fd6336692ffe1c81/PlasmaLean/Design/CircularMovingGraphRelWithdrawalEnergy.lean) use the actual initial number of electrons. The [energy balance](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d3d7a1e8a6e0e0da2b2d99b2fd6336692ffe1c81/PlasmaLean/Design/CircularMovingGraphRelWithdrawalExact.lean) includes [electrical work](https://github.com/siddhartha-gadgil/PlasmaLean/blob/d3d7a1e8a6e0e0da2b2d99b2fd6336692ffe1c81/PlasmaLean/Design/CircularMovingGraphRelWithdrawalNegligible.lean) on electrons and slow helium.
- At [e91b8aef](https://github.com/siddhartha-gadgil/PlasmaLean/blob/e91b8aef7c18440f69cf4b64fcd283d5a6b87c44/PlasmaLean/Design/CircularMovingGraphRelMatchedDeviceRealize.lean) the corrected coil geometry supplies the smooth spatial launch for zero stress correction and for every admissible smooth symmetric correction. The current [equals the curl](https://github.com/siddhartha-gadgil/PlasmaLean/blob/e91b8aef7c18440f69cf4b64fcd283d5a6b87c44/PlasmaLean/Design/CircularMovingGraphRelMatchedDevicePhysical.lean) of the smoothed self-field. The [patch construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/e91b8aef7c18440f69cf4b64fcd283d5a6b87c44/PlasmaLean/Design/CircularMovingGraphRelMatchedRaySupport.lean) gives the symmetric divergence equation and support on joining segments for zero resultant and torque.
- At [38a129df](https://github.com/siddhartha-gadgil/PlasmaLean/blob/38a129df2ef21e85fcdc4d4b605a7fef70362639/PlasmaLean/Design/CircularMovingGraphRelSurvivorSample.lean) the abrupt experiment realizes Corollary 7.6 and Proposition 10.5 on the same pulse. The [variance identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/38a129df2ef21e85fcdc4d4b605a7fef70362639/PlasmaLean/Design/CircularMovingGraphRelSurvivorSelection.lean) and [strict selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/38a129df2ef21e85fcdc4d4b605a7fef70362639/PlasmaLean/Design/CircularMovingGraphRelSurvivorStrict.lean) give the [instantaneous bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/38a129df2ef21e85fcdc4d4b605a7fef70362639/PlasmaLean/Design/CircularMovingGraphRelSurvivorFrozen.lean). The [measured event and launch counts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/38a129df2ef21e85fcdc4d4b605a7fef70362639/PlasmaLean/Design/CircularMovingGraphRelSurvivorWindow.lean) give the two-density burn window, a gain strictly between 16.39 and 20.30 on the prescribed input and a source error of order inverse device size uniformly over the pulse.
- At [c12a901e](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c12a901e32e05696e1cd50b7b61b7fbd570c5945/PlasmaLean/Design/CircularMovingGraphRelMatchedImbalanceReady.lean) each layer of the actual device has zero resultant and torque. The estimates include the relative bound and first derivative of the residual force. The [symmetric divergence equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c12a901e32e05696e1cd50b7b61b7fbd570c5945/PlasmaLean/Design/CircularMovingGraphRelMatchedRayDomain.lean) has a compactly supported solution in a connected open neighbourhood of the load. The bounds on the correcting stress follow in the next stage.
- At [795474e2](https://github.com/siddhartha-gadgil/PlasmaLean/blob/795474e2509a3b6cc95e10e4948abc382ef162b0/PlasmaLean/Design/CircularMovingGraphRelResolvedShort.lean) the smooth launch gives weak solutions on a common positive interval for every admissible correction, including zero. The [limit equations and energy identities](https://github.com/siddhartha-gadgil/PlasmaLean/blob/795474e2509a3b6cc95e10e4948abc382ef162b0/PlasmaLean/Design/CircularMovingGraphRelResolvedSolution.lean) use the magnetic energy with and without the stationary winding field. The stopping argument below extends this interval to ten seconds.
- At [55e9a47e](https://github.com/siddhartha-gadgil/PlasmaLean/blob/55e9a47ede529fd6876277a44b33813e71c097ec/PlasmaLean/Design/CircularMovingGraphRelMatchedRayLaunch.lean) the [twelve transfers](https://github.com/siddhartha-gadgil/PlasmaLean/blob/55e9a47ede529fd6876277a44b33813e71c097ec/PlasmaLean/Design/CircularMovingGraphRelMatchedRayComponents.lean) and [weighted estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/55e9a47ede529fd6876277a44b33813e71c097ec/PlasmaLean/Design/CircularMovingGraphRelMatchedRayBalance.lean) give a smooth symmetric stress with both bounds in the stress lemma. [The launch identities](https://github.com/siddhartha-gadgil/PlasmaLean/blob/55e9a47ede529fd6876277a44b33813e71c097ec/PlasmaLean/Design/CircularMovingGraphRelMatchedLaunchStressInitial.lean) apply at every spatial point, with force balance on the closed vessel and the original marked magnetic tori.
- [Isotropic.reference](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelIsotropicCell.lean) produces the homogeneous comparison at intermediate densities, including vacuum. [Translated limits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedCells.lean), [shrinking cones](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedBulk.lean) and the [high-momentum estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedScan.lean) give [continuation for every admissible correction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedTen.lean).
- At [6eb1a457](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedBalancedTen.lean) the ten-second weak solution starts from the [same smooth force-balanced launch](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelResolvedBalancedPulse.lean). The geometric correction precedes the spectra and charge scale. The nonnegative scattering coefficients precede the auxiliary momentum radii, then come sufficiently large widths and finally sufficiently large lengths for each width. [The six equations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/6eb1a45729e46427930a1ceb275204d20ac1a5a9/PlasmaLean/Design/CircularMovingGraphRelRetardedWhole.lean) use the original gate and fast-helium window, with the outer aperture inactive on the momentum support.
- At [47971b8c](https://github.com/siddhartha-gadgil/PlasmaLean/blob/47971b8ca555ab84f062181dcfc06c61ce75421d/PlasmaLean/Design/CircularMovingGraphRelResolvedDevice.lean) a single winding and wall serve the two experiments with separate data and solutions. For the smooth experiment [the time representative](https://github.com/siddhartha-gadgil/PlasmaLean/blob/47971b8ca555ab84f062181dcfc06c61ce75421d/PlasmaLean/Design/CircularMovingGraphRelResolvedTraces.lean) gives [the kinetic identity at every endpoint](https://github.com/siddhartha-gadgil/PlasmaLean/blob/47971b8ca555ab84f062181dcfc06c61ce75421d/PlasmaLean/Design/CircularMovingGraphRelEveryData.lean), including 0 and 10 seconds.
- At [69467bcb](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedMeasuredTen.lean) the same smooth ten-second pulse has [bounded SI field representatives](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedMeasuredFields.lean), [six physical equations and powers](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedSix.lean), [Gauss and both energy balances](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedConservation.lean) and [pointwise fields and charged stress](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedPreserved.lean) in the protected regions. At each fixed time the [field lines](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedLines.lean) starting inside either marked torus exist for all parameters and stay inside. The statement concerns magnetic lines at frozen time.
- On the same data the [local comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelMatchedMeasureClosed.lean) gives [global bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelMatchedMeasureJoint.lean) on the phase error in L¹ and the field error in L¹ plus squared L² at every time, with a constant fixed before layer width and length. The [actual six-species preparation budget](https://github.com/siddhartha-gadgil/PlasmaLean/blob/69467bcb6432bef1302f57bbe1fc875d973d7d2e/PlasmaLean/Design/CircularMovingGraphRelResolvedSetupPaid.lean) charges the difference between 50 keV per initial electron and the kinetic stock as loss.
- At [c3cc6cff](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedPerformanceTen.lean) one smooth pulse has SI bounds for squared field and charged stress changes, the weak force residual and an absorbed gain above 16.398 counting even just the [events inside the original pressure region](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelMatchedMeasureAbsorbed.lean). The [all-space power measurements](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelMatchedMeasureProduction.lean) include a deposition reserve on every prefix. The [controller and conversion bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatTen.lean) include their unique crossing.
- The [directional counts on both tori and interior balls](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedGrossTen.lean) scale with [area](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedGrossArea.lean) and give [unbounded fractions on shrinking balls](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedGrossSmall.lean). The [electron speed bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedSizeSpeed.lean) gives the [one-percent radius constraint](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedSizeSphere.lean).
- The [frontier inequality](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatIsoperimetric.lean) and [gross-passage bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatVolume.lean) yield a shape-independent lower volume. [A single ten-second pulse](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatEnclosure.lean) realizes both tests on the marked tori, with the [vessel energy balance](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatChamberSI.lean) and [storage requirement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c3cc6cffb25a32769d9732e7dfba759cb8e57e04/PlasmaLean/Design/CircularMovingGraphRelResolvedHeatCapacity.lean). The controller alone removes more than 1.21 × 10⁴⁰ J on this pulse.
- [Thermal exit measurements](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedExitHeatTen.lean) use a single stochastic law per species for the two marked cells and all protected balls in a fixed band. [Outward variation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedExitHeatTotal.lean) bounds the total energy carried out when each path contributes at most once. The [occupation estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedContactLayer.lean) and [contact argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedContactAgreement.lean) include paths reaching the boundary from inside.
- On a species with zero angular scattering the [corrected orbit coordinate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitIdentity.lean) and [backwards estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitContact.lean) restrict the possible starting positions. Both [magnetic collars](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitBothMarks.lean) precede the [choice of scales](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitPairFit.lean). The [initial visitor fraction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/2c1d0164d003effed584b0a3948efd0e2e5af469/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitVisitors.lean) includes arrivals from either side, compared with the initial population in the corresponding enclosed cell. The [same four laws](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedContactTen.lean) also give carried energy at first contact from inside. A [small-ball test](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedDeparturePrompt.lean) bounds the initial fast population failing to escape promptly.
- The [physical orbit estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitGyro.lean) uses [momentum bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitSpectra.lean) and [normal coordinates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitUnit.lean). A common [positive field floor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitFloor.lean) exists. Its value need not be 1 T. The [transit estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitExposure.lean) counts later births using [time spent in the strip](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitRecent.lean). The [geometric lower bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitShieldBall.lean) applies regardless of angular rates.
- The [first-contact bound with scattering](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitMagneticMeasured.lean) uses a [localized detector](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedMaximalLocalized.lean) and the [inverse momentum moments](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOccupationInverse.lean). The [population fraction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitMagneticRelative.lean) uses the initial stock in the protected region. A [moving-field estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedVariableCalibrate.lean) controls the additional drift with measured field budgets.
- The [phase expansion and fourth-order energy law](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularQuartic.lean) use time representatives for phase and current. Field and energy limits hold without exceptional times. The [directional response](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularSimultaneous.lean) uses the [stress gap](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedVacuumStressSign.lean) and [supporting plane](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOnsetPlaneExclude.lean). Lean proves a common [directional floor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularSkewPrice.lean) over all rates and [two-sided growth of the total coefficient](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularPrice.lean) on the whole quadrant.
- The [shortened rays](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltLapShiftLaw.lean) and [angular heat approximation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltApproximation.lean) give a [field estimate uniform in the rates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltSupply.lean). The [common launch](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedFleetRealized.lean) admits [arbitrarily large widths, then all sufficiently large lengths](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedFleetAll.lean). For each setting the [joint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedFleetData.lean) includes the [physical directional energy limits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularMeterLaw.lean), [rapid scattering estimates at the tori](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOrbitMagneticRapidSurvey.lean) and [contact bounds for both pressure interfaces](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedVariableRapidFaces.lean). The large-size surface limits, signed estimates on nested cuts and centred temperatures for this launch are manuscript arguments.

- The [zero-rate reference](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceFleet.lean) fixes the launch across all six rates. For the [relative error bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceWindow.lean), the [quadratic energy estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedOnsetLinearAreaField.lean) depends on area and width. The same [possible exceptional axis](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceAxis.lean) works across all bands. For a sufficiently thin relative layer it is determined in every band of height below one by the [original outer sheet current](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceExact.lean). For [a separated pair](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceClock.lean) at least one qualifying direction can be chosen before specifying rates.

- The [uniform energy comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationUniformEnergy.lean) gives the [unique threshold](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationThreshold.lean) and [both exposure limits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationHorizons.lean). For the [tritium example](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltTritiumRealized.lean), the [projected current limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltTritiumLoss.lean) leads to [strict excess](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltTritiumExcess.lean) and [reciprocal timing](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltTritiumReciprocal.lean).

- The [oscillating test](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageSignal.lean) gives a [matching lower bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageMassAllPatch.lean) at both marks. The [common family](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageDevice.lean) uses [one set of laws](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageResolved.lean) for these counts, pressure contacts and the measured flux tests. It also includes the [area bound on electric energy](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageArea.lean). The [two-sided counts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageBoth.lean) cover all four thermal species. For each fuel and the electrons, the [one-way flux comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRatioTorus.lean) uses the same surface and pulse.

- The [return window](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceLateFinal.lean) combines a [short-delay bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceShortPaired.lean) with a [long-delay bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceLatePaired.lean). This is a ratio of integrated counts of crossings. The [joint realization](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceLateDevice.lean) preserves the all-direction electric estimates and uses the [same histories](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceLateRecorded.lean) for magnetic contacts and return times.

- The [Rice identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceTorus.lean) uses [ordered side changes](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceAlternations.lean) and [bounded phase tests](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceLower.lean). Its [conditional mean](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceMean.lean) and the first-contact bounds use [one family of laws](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceResolved.lean).

- For the [duration of quartic agreement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedBoundaryLayerSharp.lean), the [current estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedBoundaryLayerCurrent.lean) keeps only the two dipole transients at leading order. The [uniform electric estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedBoundaryLayerElectric.lean) applies to [all component measurements with a common coefficient floor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedBoundaryLayerTiming.lean).

- [Weighted crossings](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceEulerDevice.lean) include [carried kinetic energy at every return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceEulerHeat.lean). The [same four history laws](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceStatistics.lean) give the [mean per visitor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceThermal.lean) and [the fraction of passages from frequent visitors](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceReturn.lean).

- [The enclosing torus](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceNearby.lean) gives [one finite winding](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceDevice.lean) with no exceptional direction. The [common launch theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceRealized.lean) includes [a common duration estimate across all polarizations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltPriceTiming.lean).

- [Transversal hits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceEulerCrossings.lean) give the finite pathwise sum and accept [nonnegative Borel marks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceEulerBorel.lean). Every actual passage almost surely has [positive phase density](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedPassageRiceEulerDirection.lean) and the correct velocity sign.

- The [profile uniform over rates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationProfile.lean) uses [finite exposures](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationFinite.lean) and has a [positive saturated energy coefficient](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationEnergy.lean). The [simultaneous accuracy interval](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltClockAll.lean) includes the case where other rates dominate the two dipole rates.

- [Partial saturation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationMixed.lean) follows from the [strict increase of the limiting profile](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationIncrease.lean). The [two-sided energy estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/dc5d6df86ed44d52d0a6628d466eed684ec48ea2/PlasmaLean/Design/CircularMovingGraphRelResolvedRelaxationCrossover.lean) is uniform over all six coefficients on a fixed time interval once α_D + α_e is large.

## Reproducibility

For the printable paper run the following in this directory with a recent TeX Live installation. The build needs no network access or Lean installation.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/tmp/kinetic-pulse-build main.tex
pdfinfo -url /tmp/kinetic-pulse-build/main.pdf
~~~

For a local proof replay use a separate checkout at the desired revision, with the repository toolchain Lean 4.37.0 and its pinned Tau Ceti dependency. Fetch the package cache with the repository setup procedure. From the root of the checkout, the following commands check the entry points. Use the matching revision above for each later module.

~~~sh
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCommonDevice
lake build PlasmaLean.Design.CircularMovingGraphAuditPrescribed PlasmaLean.Design.CircularMovingGraphAuditSeed PlasmaLean.Design.CircularMovingGraphSolidAll
lake env lean scripts/circular/check_articles.lean
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionNominal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionPulse
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingMeasured
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticSample
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticInstruments
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyObserved
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyInventory
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptEnergy
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragMixture
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragConversion
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragPulse
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptWinding
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptPulse
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAbsolute
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptVessel
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxProjection
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptMinimum
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptCross
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxReadings
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandCompare
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandHard
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandGaussianComparison
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxRadialDerivative
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptDelayedRelease
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxSample
lake build PlasmaLean.Design.CircularMovingGraphRelFirstFluxFixedNormal
lake build PlasmaLean.Design.CircularMovingGraphMaxwellPromptLinearSwitch
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedTolerance
lake build PlasmaLean.Design.CircularMovingGraphRelLayerDipole
lake build PlasmaLean.Design.CircularMovingGraphRelLayerPressure
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedUniform
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedObservable
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedRealize
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedSurfaceArea
lake build PlasmaLean.Design.CircularMovingGraphRelWithdrawalSample
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceRealize
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedRaySupport
lake build PlasmaLean.Design.CircularMovingGraphRelSurvivorSample
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceReady
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedRayDomain
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedShort
lake build PlasmaLean.Design.CircularMovingGraphRelMatchedRayLaunch
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedDevice PlasmaLean.Design.CircularMovingGraphRelResolvedTraces
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPreservedTen PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTen
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedSetupPaid PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureJoint
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPerformanceTen PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureProduction PlasmaLean.Design.CircularMovingGraphRelResolvedHeatTen
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedGrossTen PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSmall
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedHeatEnclosure
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatTen PlasmaLean.Design.CircularMovingGraphRelResolvedContactAgreement PlasmaLean.Design.CircularMovingGraphRelResolvedContactLayer
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedContactTorus PlasmaLean.Design.CircularMovingGraphRelResolvedContactBall
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedContactTen PlasmaLean.Design.CircularMovingGraphRelResolvedDeparturePrompt
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitExposureFinite PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitGyro PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitShieldBall
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticPair PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRelative
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCalibrate
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCeiling PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDenominator
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewLaw PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticTen
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedFleetRealized
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceFleet PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceClock
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearAreaField PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceExact
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPassageDevice PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioTorus
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMean PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerSharp
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceStatistics PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceRealized
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDirection PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockAll
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationEnergy PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationFinite
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCrossover PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationMixed
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidTen PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceMoving
lake build PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLaw PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRealized
~~~

The [article audit script](https://github.com/siddhartha-gadgil/PlasmaLean/blob/4d44466f1adff87cf001785068a08aee4bd4d888/scripts/circular/check_articles.lean) checks selected earlier theorems. The more recent launch, controller and burn theorems have separate build commands above. The more extensive local audit uses the imports in [scripts/check_circular.lean](../../scripts/check_circular.lean). It is a large computation. Link checks compare cited declaration names against the imported Lean modules at the respective revisions and the actual URLs emitted into the PDF. They cannot establish the correctness of the prose or validate a constitutive law. The paper proves a quadratic remainder for cumulative particle transfer at each pressure interface by averaging rotations in an adjoint test. This part has no Lean pin. The comparison with a continuously slowing population applies the mixture result to the same neutron-source history. The Maxwellian reactivity is a separate scale check.

### Numerical checks at release

The pressure jumps and the initial time averages in [the wave calculation](comparison.tex) and [the particle flux expansion](observations.tex) can be checked as follows in Python 3. The estimates use the physical preparation in [Section 3](calibration.tex), including the 34 keV electron cutoff and the mean second moment of the two fuels. The calculation verifies the constants in the estimates. It does not certify their analytical hypotheses.

~~~python
from fractions import Fraction as Q
c, e, density = 299792458, Q('1.602176634e-19'), 10**20
scale = e * 1000 * density
# The physical estimates use a one-tesla field floor and 0.1% slack.
for m, k, p, h in [('3343.5837768',200,27400,'.183'),
                   ('5007.3567512',200,33600,'.225'),
                   ('.91093837139',34,190,'.00127')]:
    rest = Q(m)*c**2 / (10**30*e*1000)
    assert k*(2*rest+k) < p**2
    assert 2*Q('1.001')*p*1000/Q(c) < Q(h)
assert 23*c == 6895226534
# One-percent gross electron passage cap on a single protected cell.
f = Q('3.74')/18
assert Q(26,121)*(1-f) + Q(62,190)*f > Q('.238')
d = c * Q('.238') * 10 / 2
assert 3*d / Q('.01') == 107025907506
volume = 36 * Q('3.14') * (d / Q('.01'))**3
assert volume > Q('5.132e33')
launch = Q('5.132e33') * scale * 50
assert launch > Q('4.11e39')
assert Q('2.95') * launch > Q('1.21e40')
assert Q('16.398') * launch > Q('6.73e40')
assert 32 * scale == Q('512696.52288')
assert 32 * scale * Q('.9') == Q('461426.870592')
assert (Q(51)**2 / (34*(2*512+34))) > Q('.268')**2
assert Q(45,1875000) < Q('.005')**2
for step, p, j in [(Q('.1'), '7.685e12', '3.1e7'), (Q('.9'), '6.917e13', '2.8e8')]:
    field = 16 * scale * c * step
    assert abs(field / Q(p) - 1) < Q('0.00006')
    assert Q('.26') * e * density * c * step / 4 > Q(j)
eps = Q('8.8541878188e-12')
for step,dE in [(Q('.1'),'3.5e18'),(Q('.9'),'3.16e19')]:
    assert (Q('.268')-Q('.005'))*e*density*c*step/(4*eps) > Q(dE)
mu = 1 / (eps * c**2)
assert (Q('.268')-Q('.1'))**2/(4*Q('.268'))-Q('.005')/4 > Q('.025')
for step, dE in [(Q('.1'), '1.35e18'), (Q('.9'),'1.22e19')]:
    assert e * density * c * step * Q('.025') / eps > Q(dE)
for step, jump, floor in [(Q('.1'), Q('.03247'), '6.28e10'),
                          (Q('.9'), Q('.3146'), '5.90e12')]:
    # Hypothetical 2 T cap. The scalar jump lower bound exceeds jump.
    assert jump * (4-jump) < 2 * mu * 32 * step * scale <= 4
    assert c * jump**2 / (4*mu) > Q(floor)
assert 1-Q(510,544)**2 < Q('.35')**2
assert Q(400,1875000) < Q('.015')**2
assert Q('25.51') * (1 + Q(34,1054)) < Q('26.34')
assert Q('22.5') + Q('26.34') == Q('48.84')
# On the matched transition, cold electron resets dominate the ion reaction current.
mD = Q('3343.5837768e-30') * c**2 / Q('1.602176634e-16')
me = Q('0.91093837139e-30') * c**2 / Q('1.602176634e-16')
assert 510 < me < 512 and 1875000 < mD < 1876000
# At any depth where the reaction gate is open, 14 < mean K_e < 26.34.
assert 34*(1 + 34/(2*me)) < 36 and Q('.6')**2 * 36 < 14
assert Q('53.5')**2 * Q(28,3) > (Q('.075')*Q('160.2176634')*Q('13.34'))**2
assert 15*mD/(2*(me+34)) > 25500
assert (Q('0.01')*Q('16.9')*Q('2.1')/4)**2 * 45*mD < 830**2
assert Q('.6') * Q('.075') * 25500 > 1140
assert 15*mD*(1/mD+1/me)/2 < 28000
assert 1140 - 830 > Q('.01') * 28000
assert Q(2,3) * Q('26.34') * (1 + 34/(2*me)) < Q('18.2')
# Lower margin of the directional tensor in the dilute gas.
assert me < 511
assert (1-Q('18.2')/32)/511 - Q(1,1875000) > Q('.00083')
assert Q('.00083')-Q(2,5)*Q('.002') == Q('.00003')
assert Q('.00003')*Q('14.4') == Q('.000432')
assert (Q('.35')*Q('26.34')+Q('.015')*Q('22.5'))/4 < Q('2.44') < 16/Q('6.5')
print('Launch pressure, field flux, charge, kinetic and matched-current bounds passed.')
~~~

<details>
<summary>Check the helium threshold comparison in Python 3 using exact rational enclosures</summary>

The following calculation checks the drag comparison for the same birth history. Each inequality below compares a ratio of sums of energies raised to the power 3/2 with an exponential. The two counts may have independent relative errors after background subtraction. The calculation makes no estimate of achievable instrument resolution.

~~~python
from fractions import Fraction as Q
from math import isqrt,factorial
def e(x):
    x=Q(x)
    lo=sum((x**j/factorial(j) for j in range(17)), Q(0))
    return lo,lo+(x**17/factorial(17))/(1-x/18)
def v(y):
    c=10**5
    x=isqrt(y*c*c)
    return y*Q(x,c),y*Q(x+1,c)
def r(c,a,b):
    num,den,crit=v(a),v(b),v(c)
    return ((num[0]+crit[0])/(den[1]+crit[1]),(num[1]+crit[1])/(den[0]+crit[0]))
for c,a,b,u,cond in [
    (500,6100,350,'1.105','less'),
    (500,1500,350,'.454','greater'),
    (700,1300,550,'.244','greater'),
    (700,6100,1300,'.675','less'),
    (300,6100,550,'1.10','less'),
    (300,6100,700,'1.01','less'),
    (700,1100,700,'.13','greater')
]:
    x,y=r(c,a,b)
    p,q=e(Q(u)*3)
    assert y<p if cond=='less' else x>q
assert Q('1.07')/Q('.93') <Q('1.151')<Q('1.180')<(1+Q('.244')/Q('.675'))*Q('.93')/Q('1.07')
# Bounds for the 500–1300 keV band. sqrt(2*pi)>2.5.
assert Q(1)/(10*e(8)[0]) < Q('.00004')
assert Q(1)/(Q('2.5')*e(2)[0]) < Q('.10')
assert (e('.43')[1]-1)/Q('.043') < Q('12.5')
assert 1000*Q('.00004')*Q('12.5') == Q('.5')
assert 1000*Q('.9')*Q('.13')*Q('.1') == Q('11.7')
assert (Q('1.07')*Q('.5')+3)/Q('.9') < 4
assert (Q('.93')*Q('11.7')-3)/Q('1.1') > 7
for eta,lower,upper in [(1,'.1035','.1154'),(Q('.9'),'.0932','.1050')]:
    zeta=Q('.01')*eta
    x=5*zeta*Q('2.607')
    assert x < 1 and x/(1+x) < Q(upper)
    lo=zeta*Q('2.549')*(1-1/e('.43')[0])/(2*Q('.043'))
    assert lo > Q(lower) and Q('175.89')*lo > Q('16.398')
assert Q('16.39') < Q('175.89')*Q('.0932') < Q('175.89')*Q('.1154') < Q('20.30')
# Thermal helium at one second in the core, per initial electron.
assert Q('.01')*Q('2.549')*2/(4*3*e('.043')[1]) > Q('.003')
# Prefix heat withdrawals per initial electron in a uniform region.
avg=Q('.01')*Q('2.549')*(1-1/e('.43')[0])/(4*Q('.43'))
rmin=Q('.01')*Q('2.549')/(4*e('.43')[1])
assert avg > Q('.005179')
assert 3556*rmin*(1-1/e(1)[0]**30)/30 > Q('.491')
assert Q('.491')-Q('.4525')-Q('.003')*Q('.00652') > Q('.038')
assert (Q('53.5')*Q('1.1154')/Q('160.2176634'))**2*Q('26.34')*2/3 < Q('1.562')**2
for target,margin in [(0,'16.40'),(3150,'.088')]:
    assert (Q('3555.997')-target)*Q('.005179')-Q('.4525')-Q('1.562') > Q(margin)
assert Q('.9')*Q('16.40') > Q('14.75') and Q('.9')*Q('.088') > Q('.07')
assert (Q('53.5')/Q('160.2176634'))**2*Q('16.74')*2/3 > Q('1.11')**2
r3=Q('.01')*Q('2.549')/(4*e('.129')[1])
assert 3556*r3*(1-1/e(1)[0]**9)/9 > Q('2.21')
assert Q('2.21')-Q('.4525')-Q('.003')*Q('.00652')-Q('1.562') > 0
loss=Q('2.025')*Q('.00652')-Q('1.11')
assert Q('1.09')*Q('7.81')+8*loss < -Q('.26')
assert Q('1.09')*Q('23.43')/e(1)[0]**9+loss < -1
print('Threshold, response, background, fuel and heat checks passed.')
~~~
</details>
