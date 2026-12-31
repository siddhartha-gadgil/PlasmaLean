# Yield and field escape at a fixed launch

| Field | Value |
| --- | --- |
| ID | `N-544` |
| Title | Yield and field escape at a fixed launch |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-543](circular-fixed-continuation.md), N-circular-formal |
| Dependency requirement | Continuation, angular dissipation, homogeneous cells, Huygens propagation and electrical response |
| Produces | A static sufficient condition for gain, wave escape and thermal arrivals for one pulse, and sharp electric timing on the measured family |
| Difficulty | Research. Control the initial layer and quantify what happens to the current supporting the launch. |
| Status | Compiled Lean theorems. Neither attainable rates nor an upper bound on the necessary size is supplied. |
| Lean evidence | [fixed_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnJoint.lean), [profitable](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnFamily.lean), [fixed_charged](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw.lean), [Timing.readings](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumInterval.lean), default imports |
| Audit evidence | Local strict rebuild and [circular](../../scripts/check_circular.lean) and [project](../../scripts/check_axioms.lean) audits |
| Last updated | 31 December 2026 |

## Purpose and scope

At a given stationary matched preparation can sufficiently strong scattering produce gain even if a signal can cross the device? What field is left when this happens? The two questions have different answers. Energy release can be certified by a test on the launch. The current can become too small to maintain the original magnetic field.

**Compiled Lean theorem.** [Fast.fixed_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnJoint.lean) chooses a momentum cap threshold at a fixed positive width and calibration. For each permitted cap, sensor window and loaded launch satisfying [Surplus](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnTest.lean), prescribe a positive target separation and an admissible decay exponent. The field bound is then fixed. For every positive wave error, all six sufficiently large inverse-cube scattering coefficients give one ten-second weak solution with the following properties.

- The accepted gated fusion energy in the two pressure regions exceeds 16.398 times the actual absorbed allocation. The [launch budget](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnCalibration.lean) includes kinetic energy and preparation loss at 50 keV per initial electron.
- The [thermal path laws](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnContact.lean) have at most \(18\exp(-l/2)\) visits per initial electron to any set at the prescribed separation. For closed sets multiply that bound by \(L\) keV in joules to bound the kinetic energy at first contact. The target can be chosen after the solution.
- The time integral of the current norm is small. Subtract the stationary winding field. Both dynamic fields are close in spatial \(L^2\) to the free Maxwell solution at **all** times, including launch.

There is no light travel condition in this implication. The problem of fitting the initial data at a specified size remains.

## The comparison

**Compiled Lean theorems.** In [Fast.fixed_relaxation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastPulse.lean) the phase densities converge strongly in \(L^2\), uniformly on every \([s,10]\) with \(s>0\), when all six rates tend to infinity. [Fast.fixed_charged](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw.lean) already gives convergence of the five charged slots with the neutron coefficient arbitrary and nonnegative. The latter statement uses [independence of the source from neutrons](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronSource.lean). It makes no prediction about convergence of the neutron distribution.

1. Separate the [initial angular layer](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastEarly.lean). The [pure angular evolution](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCollapse.lean) leaves the scalar component after any fixed positive delay. A nonzero launch current precludes strong convergence to this component at time zero.
2. The [angular projection](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastRadialSeed.lean) still has the original number densities and neutrality. Select a finite set of [homogeneous solutions](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastRadialReference.lean) at representative positions, then use disjoint smooth cutoffs. The [trial](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastRadialApprox.lean) has arbitrarily small initial and local reaction errors. This construction needs no continuous selection of reference cells.
3. For radial trials the magnetic force drops out. The spatial and electric drifts form a dipole, so the angular dissipation [absorbs the error](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFixed.lean) at large rates after the trial is chosen. [Weak passage](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalTransfer.lean) on closed intervals uses a phase representative and identifies the six cell traces individually.
4. The [limiting ODE](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastUncut.lean) retains the physical gates. The auxiliary clipping is inactive. Restrict its Lipschitz estimate to any measurable set. [Uniqueness there](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastLocalize.lean) transfers a matching initial angular mean to agreement with that cell throughout the pulse without shrinking the spatial set. Thus [Chamber.cuts](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnPatches.lean) controls cumulative events on all unchanged cuts and all prefixes. A bounded event rate suffices in the initial interval.

## A sufficient geometric test

**Compiled Lean theorems.** Let \(W\) contain the two reference faces and the launch correction. Write \(V\) for the inner volume plus 0.9 times the shell volume, and \(m\) for the smaller of \(17589 b_n(10)-16.398\cdot50\) in the two homogeneous burns. Here \(m>0\). Fix the extensions of the jumps first. [NumberCap](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnStock.lean) gives a uniform initial electron density bound \(C\) independent of the correction window, width and dilation, under \(M w/\Lambda\le1/2\) for the relative stress correction. It uses the pressure and local momentum scale together near the vacuum edge.

The [sufficient inequality](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnMargin.lean) is

\[
  16.398\cdot 50\, C |W| < m(V-|W|).
\]

The unchanged volume supplies the right side in excess of the required energy. The left side pays for the entire modified stock, giving it zero credit for reactions. [Fast.profitable](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnFamily.lean) takes any sufficiently thin reference collar, fits its stress, then gives loaded preparations passing this test at all sufficiently large dilations for each allowed width. Only this last construction of examples requires a large dilation.

## Field escape and the electric clocks

**Compiled Lean theorems.** The radial current is zero. The initial layer has a bounded current and contributes arbitrarily little to Duhamel's formula. [Wave.fixed_wave](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveLimit.lean) gives the global free comparison. On any detector lying strictly past the wave front from every point of the initial curl support the [free dynamic field vanishes](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveHuygens.lean). The magnetic component follows by eliminating a possible stationary remainder by time averaging. The [uniform SI conclusion](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveClearing.lean) applies on every subset of this region at each observation time. The imposed coil field remains. Whether the whole vessel ever lies in that region within ten seconds depends on its diameter.

On the separate measured family of N-543, put \(R=\alpha_D+\alpha_e\). Under the spanning and rim hypotheses [Timing.sharp](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSharp.lean) bounds the first and last early crossings of the absolute and normalized readings to arbitrarily tight multiplicative accuracy. A [sharp threshold](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCutoff.lean) for a common normalized level attainable within bounded exposure \(Rt\) excludes equality. Even without the rim hypothesis the possible responses as the active split varies have a limiting range, uniform over the remaining four rates and independent choices of the measured pulses. See the [finite exposure](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFinite.lean) and [saturated](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumInterval.lean) results.

## Difficulty, barriers and readiness

The scattering coefficients are independent parameters in this model. The theorem gives no prediction that Coulomb collisions supply the required strengths. The gain is a plasma energy ratio under a specified control and gating law. No coil power, material heat capture or net electrical output is established. The wave result limits any interpretation as magnetic confinement. Immediate next steps are to separate neutron transport from charged-particle yield and test whether the deposited-energy allowance holds even during the initial layer.
