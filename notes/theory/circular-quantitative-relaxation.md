# Quantitative relaxation and the electric signal at fixed geometry

| Field | Value |
| --- | --- |
| ID | `N-546` |
| Title | Quantitative relaxation and the electric signal at fixed geometry |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-545](circular-charged-pulse.md), N-circular-formal |
| Dependency requirement | Free fixed launches, local radial flow and the exact opening angular dynamics |
| Produces | An inverse square root error estimate and an intrinsic, strictly detectable quadratic electric field |
| Difficulty | Research. Compare radial cells without imposing uniform spatial smoothness on the actual weak solution. |
| Status | Compiled Lean theorems. Constants depend on the preparation. |
| Lean evidence | [Charged.Controlled.composite_rate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual.lean), [inventory_rate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryRate.lean), [Release.clock](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTiming.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed with the standard three axioms. |
| Last updated | 31 December 2026 |

## A rate through the initial layer

**Compiled Lean theorems.** Fix a loaded launch, the cap and gate in the range of [fixed_charged](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedPulseLaw.lean). Use the radial flow \(Y\) and angular evolution \(g_\alpha\) of [N-545](circular-charged-pulse.md). Write \(P\) for angular averaging and \(\Pi_c\) for projection to the five charged species. There are \(H,B>0\) such that, for \(0<\eta\le1\), the condition \(\alpha_i\ge H/\eta^2\) for each charged species gives
\[
 \|\Pi_c(f(t)-Y(t)-g_\alpha(t)+P f(0))\|_2
       \le B\min(t,\eta)\qquad(0\le t\le10).
\]
One may also drop the angular correction on \([\eta,10]\) at cost \(B'\eta\). These are [composite_rate and strong_rate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual.lean) for every measured evolution obtained by the specified approximation. The neutron rate can be zero. With \(A\) the smallest charged coefficient one can take \(\eta=\sqrt{H/A}\) once \(A\ge H\).

[The exact angular cancellation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryCancel.lean) gives a sharper use of this estimate. [Radial tests](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryRate.lean) on the charged slots, including density and kinetic energy, have spatial \(L^2\) error bounded by \(B\min(t,\eta)\) times the momentum \(L^2\) norm of the test on the cap. A single threshold precedes all such tests. This works even in the launch layers.


### Why the constant need not diverge on refining the cells

The useful estimate on a local radial solution is Lipschitz continuity in **position**, in the momentum \(L^2\) norm. Put two cells on a ball, compare their evolution by the reaction estimate and cancel the square root of its volume. [This gives the same bound for time derivatives](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSpacePrice.lean). [The momentum derivative bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastLipSeed.lean) uses the scalar loss integrating factor and the uniform bounds on the initial profiles. Neither step differentiates the weak solution.

Build [a partition](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastMeshExistence.lean) by making a finite cover disjoint and smoothing at scale \(h\). Its weights sum to one locally and the sum of the norms of their gradients is \(O(1/h)\), independently of the number of balls. In the spatial derivative of the trial sum subtract the solution at the evaluation point from every sample. The constant term vanishes. Lipschitz continuity now supplies the factor \(h\), leaving [a uniform bound on the transport cost](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastMixUniform.lean). The [trial errors](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSpaceError.lean) are \(O(h)\) in phase norm. In the [angular energy inequality](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastDiffusive.lean), completing the square pays for the dipole transport term with inverse frequency. [The comparison](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedFrequency.lean) therefore gives the inverse square root in norm. [Matching the initial layer](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCompositeShift.lean) recovers the bound even at the instant of release.

## The response at a fixed geometry

Fix the prepared launch and consider any of its measured solutions. In the Maxwell energy space [the first nonzero term](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetLimit.lean) is
\[
 U(t)-U(0)=-\tfrac12 t^2 (D+\alpha_D S_D+\alpha_e S_e)+o(t^2).
\]
Here \(D\) is the current of the reaction and streaming derivative at release. The \(S_i\) are determined by angular damping of the two initial dipoles. [This coefficient](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveCoefficient.lean) is independent of the chosen solution. [In the physical fields](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMeasured.lean) the limit is purely electric. For varying rates, subtract the full angular profile instead of its quadratic truncation. The remaining quadratic coefficient is \(-D/2\) whenever [time times the full rate scale tends to zero](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRemainder.lean).

The [directional lower bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFloor.lean) uses a spatial virial test on a prescribed outer band. It prevents even the zero-scattering coefficient from disappearing in any unit direction. On **every measurable detector containing this band**, [the directional electric energy divided by \(t^4\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTiming.lean) thus tends to a strictly positive limit. The same holds for total electric energy. These are conditional statements about any realized pulse. They give no existence theorem for small scattering on an arbitrary fixed launch.

For prescribed relative accuracy the total quartic law holds up to \(c/\max(1+\alpha_D+\alpha_e,\|\alpha\|_\infty)\). The directional version here allows a bounded sum of the two active rates. [The converse](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRefit.lean) bounds the possible duration of **any** relative quartic fit of total energy by \(C/(1+\alpha_D+\alpha_e)\), even if its coefficient is fitted afresh. For a direction one weights the active rate by the size of its reading in the outer band.

## Limits

All constants can depend on the launch, cap and collision data. The estimates do not bound the physical dimensions or the required scattering rates numerically. Even the [production estimates](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryPrice.lean) for the fast product at birth do not determine how much of its energy is subsequently deposited. The neutron flux to a physical wall and the costs of implementing the controller are separate issues.
