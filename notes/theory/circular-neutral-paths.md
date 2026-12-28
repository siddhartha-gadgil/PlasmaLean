# Neutral changes of the launch and paths for the measured currents

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-479` |
| Title | Neutral changes of the launch and paths for the measured currents |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-475](circular-ten-second-device.md), [N-476](circular-measured-transport.md) |
| Dependency requirement | The common ten-second family, the measured channels and the homogeneous comparison in each pressure region |
| Produces | An event-yield theorem for nonlinear perturbations, a counterexample to the initial ledger and a representation of vector currents by paths |
| Difficulty | Research. Uniform estimates at the interfaces, time traces and simultaneous transport constraints |
| Status | Verified in Lean for the laws and quantifiers below. Physical interpretations and extensions are identified separately. |
| Lean evidence | Default library, [ten_second_neutral_gain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRobust.lean), [Robust.obstruction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObstruction.lean), [Record.current_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentRecord.lean) |
| Audit evidence | Circular and full declaration checks at [d7f0a0c6](https://github.com/siddhartha-gadgil/PlasmaLean/tree/d7f0a0c6), covering 50,693 and 115,274 project declarations respectively. |
| Last updated | 2026-12-29 |

## Which pulses are covered

There are two questions. If the launch densities change throughout the plasma, how much fusion remains? If a measured run is given, do its particle currents and heat fluxes admit the same spatial histories as its stocks? The first theorem uses a larger set of initial states. The second uses the full measurement hypotheses of [N-475](circular-ten-second-device.md). [N-482](circular-drift-transport.md) gives the expanded measurement and operating statements now available for the neutral class.

## Stability of the yield

Let $w$ include all six initial species and fix the initial electromagnetic field. An [admissible perturbation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityNeutral.lean) satisfies $|w'-w|\leq\delta |w|$ almost everywhere in phase space and has zero local charge density almost everywhere in position. It may vary with position, momentum and species. Initially empty cells stay empty.

**Compiled theorem.** Fix the comparison zones, charge parameter, inverse-cube scattering coefficients and sufficiently large cutoffs in the order in [Stability.Robust](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRobust.lean). Given any positive error tolerance for cumulative reaction counts per reference volume there is a single $\sigma>0$ that works for all sufficiently large dilations $\Lambda$ and all $0\leq\delta\leq\sigma$. The proof gives a nonlinear solution. Every admissible time trace of that solution satisfies both energy balances and the estimates below. No uniqueness of the solution is used.

Write $D_1$ for the inner region and $D_2$ for the shell in reference coordinates. The activated count $Y(t)$ integrates the actual reaction rate on the two dilated regions through time $t$ and divides by $\Lambda^3$. It receives no credit for reactions outside them. For each $0\leq t\leq10$, it is within the prescribed tolerance of the [reference](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityNormalized.lean)
$$
 |D_1|\,b_1(t)+0.9 |D_2|\,b_2(t),
$$
where $b_j$ is the burn per initial electron on the corresponding homogeneous trajectory. Use the same normalization for the total measured initial electron count $N_e$ and thermal kinetic stock $H$ in keV. The [startup and yield bounds](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityAbsorbed.lean) give
$$
 0<H<50N_e,\qquad
 \frac{17589\,Y(10)}{50N_e}>16.398,\qquad
 \frac{17589\,Y(10)}{H}>16.398 .
$$
The factor 17589 is the calibrated keV per event. The theorem proves existence of a positive radius with $\sigma\leq 10^{-3}$. It supplies no lower numerical estimate on that radius.

### Why the interfaces are allowed

Outside the thirteen-light-second neighborhoods of the two sheets, a [local comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPair.lean) controls the squared error by a constant times $\delta^2$ on unit balls. The neighborhoods have volume of order $\Lambda^2$. Summation and the bounds within them yield a squared error integral of at most $K\Lambda^3\delta^2+M\Lambda^2$ for the fields. The [closed-time comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityResolved.lean) controls the squared $L^1$ momentum errors of all six species integrated in space by a fixed multiple of the same expression, separately on each region. The time-trace argument includes both endpoints. Applying Cauchy–Schwarz to the [activated event measurement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityYield.lean) gives a normalized count error bounded by a constant times $t\sqrt{K\delta^2+M/\Lambda}$. The strict homogeneous margin absorbs both errors. This estimate averages over large volumes and loses strength on very small cuts.

### A constraint that fails at launch

[Robust.obstruction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObstruction.lean) gives a counterexample for every requested positive relative radius, even when the yield error tolerance is prescribed. Multiply the deuterium distribution by $1+\delta$ and the tritium distribution by $1-\delta$ for a sufficiently small positive $\delta$. Their initial number densities are equal, and they have equal charges. The electron distribution and total charge can stay fixed. On each measured cut the isotope shares become $(1+\delta)/2$ and $(1-\delta)/2$. The [initial ledger](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityLedger.lean) requires two equal halves of a common count. Even changing that count cannot satisfy the two equations on a positive full cut.

The example retains both gain inequalities. It rules out the specified equality of initial inventories for this class. [The repaired observation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRecord.lean) uses separate measured stocks under its hypotheses on the initial data, sources, support and plant. With a relative launch error at most $0.021$, [the original operating target](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityObserved.lean) follows **if** the prescribed spatial error bounds hold. Verifying those bounds at all radii for the larger class remains open.

## Spatial histories with the prescribed vector current

A scalar conservation law alone cannot identify circulation. One may add a divergence-free field tangent to the boundary without changing that law. The question is whether one family of paths can reproduce the specified current as well as the stocks.

**Compiled theorem.** For each number or energy channel of a [record](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentRecord.lean), denote the measurement region by $D$, density by $\rho$, source by $S$ and vector flux by $J$. There is a finite measure $\mu$ on spatial paths $X_y$ with birth and end times $B_y,E_y$. The [endpoint distributions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockLaw.lean) are the initial stock plus the positive part of $S$, and the terminal stock plus its negative part. The paths are stationary outside their lifetimes, have [speed bounded by light speed](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentVelocity.lean), and have [positive duration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockDuration.lean) almost surely. At each time the positions of active paths have the prescribed stock. Hits of the complement of an open set are [measurable](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockMeas.lean), including exits followed by returns.

For the same measure, every Lipschitz spatial vector field $F$ and every time interval $[s,t]\subseteq[0,10]$ satisfy [the identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentMatch.lean)
$$
 \int_s^t\!\!\int \langle F(X_y(u)),X_y'(u)\rangle\,d\mu(y)\,du
 =\int_s^t\!\!\int_D\langle F(z),J(u,z)\rangle\,dz\,du .
$$
[The vector-measure identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentAlive.lean) also holds on every Borel spacetime set $C$. Integrate $X_y'(u)$ over active pairs $(u,y)$ satisfying $(u,X_y(u))\in C$. This gives $\int_C J(u,z)\,du\,dz$ on the measurement window. It is a spacetime integral, so no surface trace is inferred.

The quantifier over $F$ is inside the choice of a single measure. Different channels may have different path measures.

### The quadratic term in the construction

For a causal leg $(a,x)\to(b,y)$ of duration $\Delta$, subtract $L(c_{\rm light}\Delta)^2$ from $\langle F(x),y-x\rangle$, where $L$ is a Lipschitz constant for $F$. If the leg is split into two, the possible first-order pairing error is at most $Lc_{\rm light}^2\Delta_1\Delta_2$. The reduction in the subtracted term is twice as large. Hence [the corrected value](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentCost.lean) of the whole leg is at most the sum of the two corrected values. This permits refinement at all the finitely many requested observation times. [The dual inequalities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentDual.lean) and [smoothing of the tests](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentMollify.lean) lead to [one measure satisfying all the compensated constraints](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentPriced.lean). The formal proof uses the Tau Ceti measure representation and absolute-continuity results.

Replacing finite increments by velocity integrals introduces another quadratic error. The discrepancy is additive in adjacent time intervals, and its absolute value on any interval of length $\Delta$ is at most $2\mu(Y)L c_{\rm light}^2\Delta^2$. [Bisection](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossCurrentDyadic.lean) forces it to vanish.

This statement fixes the average current, including its circulating part. [N-482](circular-drift-transport.md) adds a sharp action estimate that forces the velocity of almost every live path to agree with $J/\rho$ almost everywhere in time. We have no identification of the momentum process, the scattering noise, or the joint genealogy of particles from one reaction. The heat histories represent positive measures of energy and can start or stop when work is done.
