# Separate finite tests for supporting current, gain and alpha heating

| Field | Value |
| --- | --- |
| ID | `N-555` |
| Title | Separate finite tests for supporting current, gain and alpha heating |
| Kind | Proof and design test |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-554](circular-smoothing-costs.md), [N-551](circular-minimum-width.md), N-circular-formal |
| Dependency requirement | The full matched launch, fixed interval of radii, cold profile and kinetic comparison |
| Produces | Explicit sufficient geometric and volume conditions and their field implications |
| Difficulty | Research. The available relative width, shape of the collar and required rate have to work together. |
| Status | Lean verified. Simultaneous feasibility at a particular device size remains open. |
| Lean evidence | [Cap.TwoMM.loaded](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapTwenty.lean), [Cap.TwoMM.required](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapTesla.lean), [Charged.fixed_ratio](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioTheorem.lean), [Charged.two_mm](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioSize.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## What 2 mm would require

Here 2 mm means the smoothing radius of the layer and 20 m means the length assigned to one reference unit. The ratio is \(r=10^{-4}\). The [current test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapTwenty.lean) uses the chord inequality on each sheet
\[
  |\langle n(x),y-x\rangle|\le (K/2)|y-x|^2
\]
with the unit normal supplied by the defining function. Take \(K=700\) on the inner sheet and \(K=10\) on the outer. The closed \(2r\) neighbourhood of the inner region must be contained in the outer. The surface jumps, in normalized magnetic units, must be at most 4.93 and 0.366 respectively.

The [warm estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapWarm.lean) is \(r|\nabla\theta|\le1.289\). At the [outer front](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapEffective.lean), the chord bound gives
\(r\lambda|\nabla\Theta|\le17.53\Theta\). To retain the factor of \(\Theta\) near vacuum one uses a lower bound on the gas fraction in a cap and an integration by parts adapted to its depth. With the [normal comparison](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapPrice.lean) these bounds give the current test at 0.223 in N-554.

This test is demanding. The outer traces \(X,Y\), with \(Y\) on the vacuum side, have \(|Y|^2-|X|^2=57.6\). A bound \(B\) on \(|Y-X|\) forces \(|Y|\ge28.8/B+B/2\) for \(0<B\le\sqrt{57.6}\). Thus the 0.366 criterion requires [more than 11.19129 T](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapTesla.lean) everywhere on the outside of the outer face. For a ceiling of 15 T it also requires the distance between the two unit directions to be [less than 0.00231127](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCapNecessary.lean). Conversely a direction distance at most 0.001568 suffices for this jump bound throughout 12 to 15 T. The calculation uses
\[
 |Y-X|^2=(|Y|-|X|)^2+|Y||X|\,|\widehat Y-\widehat X|^2.
\]
These are implications of one particular sufficient test. They do not give a field floor for stellarators in general.

## Charging the correction volume

Let \(C=|W\cap O|\), \(D=|W\setminus O|\) for the bounded measurable correction region \(W\), and put \(U=129C/128+0.6D\). Write \(A_0,A_1\) for the core and annular volumes outside \(W\), and \(P=A_0+0.9A_1\). The face and pressure assumptions of N-554 give the upper inventory bound \(P+U\).

The [homogeneous yield bounds](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioYield.lean) give lower reference gains 18.287 and 16.786 for the core and ring. The [two tests](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioData.lean) for a nonnegative target \(Q\) are
\[
 QU < (16.786-Q)P+1.501A_0,\qquad
 0.00004 U + 3.449(129/128)^2 C < 0.01106P .
\]
The first pays the launch cost of **all** electrons. The second keeps a margin between 3500 keV per event inside the outer region and all modelled alpha deposition, at every time from zero to ten seconds. The [deposition bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeStoreLaw.lean) charges a cohort born at \(u\le t\) only the fraction \(1-\exp(3(u-t))\) by time \(t\), plus an error bounded in total by \(\eta t\) under the stated rapid scattering hypothesis. The [heating estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeStorePaid.lean) also uses the incoming fuel energy bound. This argument compares integrals. Recovering and redistributing the energy at each point is a separate issue.

[Conservative tests](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioNumbers.lean) using only total volume are as follows. Each entry is a strict upper bound on \(|W|/P\) sufficient for that row.

| Requirement | Bound |
| --- | ---: |
| Gain above 16.398 | 0.02347 |
| Gain above 15 | 0.11814 |
| Gain above 10 | 0.67333 |
| Gain above 16.398 and the heating margin | 0.003157 |

For the combined test one can also use \(0.003147V\) as an upper bound on \(|W|\) in terms of the [full nominal volume](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioBand.lean). The split test is preferable when much of the correction is exterior.

## Simultaneous application

[Charged.two_mm](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioSize.lean) requires the launch family at the indicated relative radius, its calibrated reference profiles, the current and chord tests, a stress constant at most 78.125 and tangent ball radius at least 0.02. It needs the volume tests as well as the N-554 bounds on the squared jump extensions on whole neighbourhoods. In particular the inner 4.93 test alone is inadequate for the density estimate.

Under these hypotheses the [pulse result](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioTheorem.lean) provides a sufficiently high momentum cutoff and then a finite lower threshold on every charged angular coefficient. For all such rates a realization exists and every covered realization has the target gain and heating margin. There is no calibration of those coefficients to plasma collisions in this result.

Given instead the strict jump hypotheses on the sheets and a bounded open correction region covering both, the two volume inequalities suffice for [a family of launches](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioPulse.lean) at all sufficiently small relative radii with the earlier sufficient length. The interval of radii in this version remains unquantified.
