# The thermal displacement scale and neutron escape

| Field | Value |
| --- | --- |
| ID | `N-549` |
| Title | The thermal displacement scale and neutron escape |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-548](circular-thermal-displacement.md), N-circular-formal |
| Dependency requirement | Thermal path covariance, angular relaxation, radial inventory and free neutron flight |
| Produces | A positive coefficient for the mean square and a conditional lower bound on outward neutron energy |
| Difficulty | Research. Entry and death can occur during the pulse. The angular coefficient diverges near momentum zero. |
| Status | Compiled Lean theorems under the stated hypotheses |
| Lean evidence | [Shift.sharp_variance](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSharp.lean), [Diffusive.normalized](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftMeanSquare.lean), [Passage.escape](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeak.lean), [Release.transition_law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTransition.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## How far do the thermal particles really move?

**Compiled Lean theorem.** Take the prepared ten-second evolution of [N-548](circular-thermal-displacement.md) with the same volume, weighted heating and cover hypotheses. Increase the lower momentum cap as necessary. For \(0<\eta\le1\) impose \(\alpha_j\ge H/\eta^2\) on the five charged species. All constants may depend on the preparation. Let \(Q_i\) be a thermal path measure, counting complete histories including births during the pulse. Write \(X_b,X_d\) for a history's two endpoint positions in metres. For each of the four thermal species, on the same pulse as the gain, heat reserve and contact estimates,
\[
 \left|\alpha_i \int |X_d-X_b|^2\,dQ_i-\mathcal D_i\right|\le C\eta,
 \qquad
 \mathcal D_i=\int |p|^3\,|v_i(p)|^2\,d\mathcal O_i^{\rm rad}>0.
\]
Here \(v_i\) is the SI velocity and \(\mathcal O_i^{\rm rad}\) is occupation in the full observation domain under the radial reaction evolution. In [the exact normalization](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffData.lean) its time and phase integral uses \(10^{20}c^3\,dt\,dx\,dp\), with \(x\) in light-seconds. The neutron rate is arbitrary and nonnegative. The [variance estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftEstimate.lean) uses the compensated covariance identity, which holds in particular for every weak SDE realization.

[Strict positivity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffPositive.lean) includes thermal helium. The surplus leaves a positive volume of at least one of the two homogeneous regions. All four stocks there are positive on seconds one through ten, and the integrand vanishes only at zero momentum. Once \(C\eta\le\mathcal D_i/2\) and \(\alpha_i\ge1\), dividing by the [mass of histories](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftMeanSquare.lean) shows that the root mean square displacement per entrant lies between two strictly positive constants times \(\alpha_i^{-1/2}\). This identifies the order of motion from entry to termination. An upper bound of the same order on the number of visits to a prescribed surface need not be sharp merely because this displacement estimate is sharp.

### Why the coefficient is independent of the force

Fix one species. For \(\alpha>0\), put \(r=\alpha^{-1}\) in the regularization of [N-541](circular-thermal-arrivals.md). Up to a cutoff above the momentum cap, [correct each coordinate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftMoment.lean) by
\[
 \frac{c}{2\alpha}\,\frac{|p|^4}{\sqrt{r^2+|p|^2}\sqrt{m_i^2+|p|^2}}\,p_j .
\]
Angular diffusion cancels the streaming term up to an error bounded by a constant times \(r\). Both the coordinate correction and the remaining force drift cost \(O(1/\alpha)\) uniformly on the physical support. Over a history of length at most ten the [difference from the compensated martingale increment](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftTranslate.lean) has this same bound.

For the three martingales the [trace of the covariance rate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftRate.lean) multiplied by \(\alpha\) is exactly
\[
 \frac{|p|^2}{r^2+|p|^2}\,|p|^3|v_i(p)|^2.
\]
The factor two in the correction comes from the angular eigenvalue of the coordinate functions. [Integrating the covariance](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftVariance.lean) over lived time and using the occupation law gives the actual population moment up to the cutoff error \(O(r)\). [Young's inequality](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftYoung.lean) controls the difference of the two squares. This proves an [estimate with explicit constants](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftTrace.lean) before using any limiting distribution. The [radial comparison](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffRate.lean) then gives \(\mathcal D_i\). The argument uses a bound on the force. The leading coefficient also uses the chosen launch and reaction law.

For comparison, [Angst, Bailleul and Tardif, Proposition 2.2.1](https://arxiv.org/pdf/1501.03679#page=8) consider the accelerated position of the unit-speed kinetic Brownian motion. Our conclusion is a fixed-duration second moment with entries, removals, variable speed and electromagnetic forces. Convergence of the path laws to a diffusion would require further arguments.

## What leaves a convex volume?

Set the neutron rate to zero. [The six-slot comparison](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronAll.lean) now uses the radial charged population plus the explicit angular transient and the neutron cloud transported from radial births. Its phase norm error is bounded by \(C\min(t,\eta)\) throughout the pulse. [Exits and retained inflow](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronDetected.lean) can also be predicted, with error at most \(C\eta\sqrt{|A|\int_{\rm band}q^2}\) for finite-volume measurable \(A\) and continuous momentum weight \(q\). Outgoing counts particles born inside and now outside. Retained inflow counts those born outside and now inside.

For convex \(A\) the [outgoing count is a first exit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronConvex.lean). Let \(G_A\) count births inside, \(D\) bound the diameter in metres and \(\Delta=21.53\,10^{-9}D\) seconds. [The speed bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronSpeed.lean) and [prompt release](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronPrompt.lean) give
\[
 G_A(t-\Delta)\le N_{\rm out}(t)\le G_A(t),\qquad
 N_{\rm out}(t)-N_{\rm in}(t)=G_A(t)-N_A(t).
\]
The first term is zero for negative time. The [energy version](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronHeat.lean) weights by neutron kinetic energy. These flight bounds require the physical solution, zero neutron scattering, nonnegative rates and the cap ordering. They hold independently of the high-rate approximation.

For sufficiently rapid charged scattering there is a [conditional comparison with the entire burn](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeak.lean). Let \(S>0\) be the reference stock outside the preparation collar and \(V\) its collar volume in the same model coordinates. Suppose the convex receiver contains the scaled outer plasma volume and the expanded collar. For \(0<t\le10\) assume
\[
  \Delta(0.00652S+0.676V)\le 0.0095\,(0.00466) S t .
\]
Then more than **99 percent** of the all-space event count has already been matched by first exits of neutrons born inside. The energy those neutrons carried out exceeds **77 percent** of the total fusion mass release. The [proof](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakBound.lean) subtracts the most recent births, using separate estimates on the reference region and collar, then uses the energy of the emitted spectrum.

At ten seconds, \(V\le S\) and \(D\le 30{,}000\) metres suffice. These are conditions on a receiver around the actual preparation. We have not proved that the prepared devices fit inside such a receiver. Escape from a volume alone specifies neither energy absorption by a blanket nor the cost of recovering energy.

## Which rates enter the initial electric signal?

For a measured solution on the fixed launch set \(R=1+\alpha_D+\alpha_e\). Remove the initial dipole response as in [N-546](circular-quantitative-relaxation.md). As \(Rt\to0\) the remaining field divided by \(t^2\) is uniformly approximated by a [function of two exposures](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTransition.lean), \(\alpha_Tt\) and \(\alpha_Ft\), where \(F\) is fast helium. The [limits at zero or infinite exposure](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPairSpectrum.lean) can be taken independently. When the two dipole rates have finite limits this determines the [limiting electric energy divided by \(t^4\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPredictionMeasured.lean) on any fixed measurable detector for each polarization and for the total energy.

For detectors lying in a sufficiently thin outer band and containing a prescribed smaller one, [the interval for a relative quartic fit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetColdClock.lean) extends to \(c/\max(R,\alpha_T)\), whatever the fast helium rate. For the total energy at [large \(R\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightTotal.lean), or a direction with [sufficiently large measured coefficient](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightClock.lean), the duration has order \(1/R\), including an upper bound even if the fitted coefficient is changed. The lower time constant can be uniform over measurable windows containing a fixed positive rim. The detector statements apply to realized solutions. They do not assert that every rate choice admits continuation on an arbitrary fixed device.

## Open question

Can one prove a matching lower bound for first visits to a fixed interior magnetic surface? The displacement computation averages over all histories. To resolve contact on a specific torus one needs a local argument near its zero level.
