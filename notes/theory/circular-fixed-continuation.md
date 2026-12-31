# Fixed-launch continuation and exponential thermal arrivals

| Field | Value |
| --- | --- |
| ID | `N-543` |
| Title | Fixed-launch continuation and exponential thermal arrivals |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-542](circular-first-contact-energy.md), N-circular-formal |
| Dependency requirement | Fixed-width field estimates, angular dissipation, stopped path laws, and the six-rate expansion |
| Produces | A ten-second continuation at a given prepared geometry, an exponential estimate on thermal arrivals and a relative electric measurement law |
| Difficulty | Research. Control the field before the stopping time and the angular layers at launch. |
| Status | Compiled Lean theorems. The burn estimate at fixed scale remains open. |
| Lean evidence | [fixed_laws](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFreeLaws.lean), [exp_visits and exp_joules](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalExp.lean), [realized_channels](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalChannels.lean), default imports |
| Audit evidence | Local strict rebuild and [circular](../../scripts/check_circular.lean) and [project](../../scripts/check_axioms.lean) audits |
| Last updated | 31 December 2026 |

## Purpose and scope

Can thermal particles stay away from a surface over ten seconds when the gas starts a positive distance from it but light has time to cross the gap? In the angular scattering model one can make the expected number of arrivals and the kinetic energy they carry exponentially small. A prepared device can run for ten seconds at sufficiently rapid scattering. The earlier large device also supports the full burn and measurement clauses, with the new bounds on the same solution. The gap can be specified after the launch and after the path laws.

Lean names are relative to `PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved`.

## Claims and evidence

### Fixed geometry during continuation

**Compiled Lean theorems.** Choose a positive width and a sufficiently large momentum cap. Given [Loaded](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFreeLaunch.lean) data at a fixed scale, [WallPhysical.fixed_ten](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFreeTen.lean) gives a threshold on the five charged coefficients (D, T, electrons and both ash slots). The neutron coefficient may be any nonnegative number. The observation ceiling and threshold precede the rates. [FixedCommon.rapid_span](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallFiniteSpan.lean) rules out an early stop by applying the field estimate to a hypothetical sequence of such stops. [Run.free](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFree.lean) passes to the limit, and [WallPhysical.fixed_laws](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFreeLaws.lean) adds the SI fields, all-time representatives and thermal Brownian laws.

No light travel restriction to the coils enters this continuation argument. The dynamic Maxwell field, particles and cooling enter the energy accounting. Including the imposed field introduces the change in its cross term with the dynamic field. [Free.complete](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFree.lean) needs the separate full coil-energy identity. Existence of `Loaded` data by [load](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFreeLaunch.lean) still uses sufficiently large width and then sufficiently large scale. There is no estimate here for the smallest supported device.

### A quantitative contact test

**Compiled Lean theorems.** Let \(d>0\) be in metres. Write \(G=G_1/d,\ B=G_2/d^2\) for the derivative bounds of the [spatial cutoff](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallBirthGap.lean) \(\chi\). It vanishes on the launch gas and equals one at the target. Put \(V=\exp(\lambda\chi)\), \(W=\exp(-\lambda/2-\lambda t/20)V\). The weight is at least one on the target throughout the pulse. Let \(P\) bound momentum, \(M_i\) bound the SI Lorentz force and \(c\) be the speed of light.

For the [birth coefficient](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallBirthBound.lean) \(K\) take \(\lambda\ge\max(1,240K)\). With \(m_i\) the rest-energy parameter, a [sufficient condition](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallExpPrice.lean) in each thermal slot is

\[
 \alpha_i\ \ge\
 c\left[1+\lambda(2P)^3G+
 40\left(\frac{cG}{m_i}+P^3 c(B+\lambda G^2)+5P^2GM_i\right)\right].
\]

The [regularized corrector](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallExpBound.lean) applied to \(V\) has value between \(V/2\) and \(3V/2\), with occupied drift at most \(\lambda V/80\). Multiply by twice the discount. [The resulting test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallExpTest.lean) lies between \(W\) and \(3W\) and has drift at most \(-\lambda W/40\). [Optional stopping and integration](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDampWeight.lean) bound both the mass of visiting histories and \(\lambda/40\) times weighted occupation by three times weighted incoming mass. This gives enough margin to [absorb births](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDampGate.lean) through electron occupation, including births in the electron slot itself.

[The SI estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallExpContact.lean) costs at most \(3(N_i+N_e)e^{-\lambda/2}\) histories for slot \(i\) with initial number \(N_i\). The four shares are \(1/2,1/2,1,0\). Thus [exp_visits and exp_joules](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalExp.lean) give \(18e^{-\lambda/2}\) visits per launch electron, counting each history once, and at a closed target \(18\,\mathrm{keV}\,L e^{-\lambda/2}\) for first-contact energy per electron. The cap is \(P=L\) in the model units. These are upper bounds on free paths including tangencies. Material deposition requires a wall law.

### Electric measurements on the same trajectories

**Compiled Lean theorems.** On any fixed positive rim the [separating functional](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSeparate.lean) excludes cancellation of the limiting signal when averaged over the independent angular exposures. [Spectrum.law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLaw.lean) upgrades the absolute expansion of N-542 to relative precision, uniformly over the six rates, in total energy and every unit polarization on every measurable vessel window containing that rim. The launch must satisfy `Polarized`. With \(a=1+\alpha_D+\alpha_e\), the measured energy lies between two positive constants times

\[
   [t\min(at,1)]^2
\]

on one short interval for all rates. [Spectrum.Timing.clocks](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumClocks.lean) records the bounds. [Timing.Envelope.activation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumActivation.lean) localizes both first and last crossings of a sufficiently small positive level of energy divided by \(t^2\), even without monotonicity.

[WallPhysical.realized_channels](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalChannels.lean) and [Extension](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalPresent.lean) retain the exact evolution and the density cells of the large measured burn. The extended fields agree spatially almost everywhere in the vessel at every physical time. These hypotheses are stronger than `Loaded`.

## Difficulty, barriers and readiness

The remaining fixed-geometry question concerns burn, energy transport and the range of physically meaningful rates. [RadialTrial.electric_bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastDriveBound.lean) controls the transport error of a smooth isotropic comparator independently of the magnetic field. Its [dipole identity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastRadialDrive.lean) and [regularized stability estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastEstimate.lean) are steps toward a comparison with local reaction histories. They do not provide a finite-size gain certificate, losses of energetic products, or net electric output.
