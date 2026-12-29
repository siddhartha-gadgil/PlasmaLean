# A common reaction measure for two fuel histories

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-507` |
| Title | A common reaction measure for two fuel histories |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-505](circular-stochastic-integral.md), [N-506](circular-observation-uniform.md) |
| Dependency requirement | Physical kinetic histories, the angular integral representation, and the common calibrated collision law |
| Produces | Weak Brownian representation of each thermal species and matched incoming paths at each gated fusion event |
| Difficulty | Research. The fuel histories live on different path spaces. Their end measures include terminal survivors, and the collision law sees only incident states. |
| Status | Verified for the four thermal species and for the two incoming fuel histories under the reaction measure. Daughter trajectories and uniqueness of the stochastic evolution remain open. |
| Lean evidence | [kinetic_sde](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord.lean), [kinetic_reactions](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRecord.lean), [Participants.contact](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointContact.lean), [Participants.conserved](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointConservation.lean), [event_count](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointCount.lean) |
| Audit evidence | Circular and full checks at [3f5141d4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3f5141d4) covering 62,861 circular and 127,442 total project declarations. |
| Last updated | 2026-12-29 |

## Completing the noise

Fix a measured kinetic record on the physical time interval $[0,10]$ of [N-494](circular-unified-pulse.md). Each thermal species with nonnegative scattering amplitude has a [weak stochastic equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyRecord.lean) on an extension of its path measure. This applies also at zero amplitude. The velocity and momentum equations use the recorded fields and only run during the life of the particle.

The angular martingale $T$ of [N-505](circular-stochastic-integral.md) drives only the tangent directions in momentum space. Write $\Pi$ for its instantaneous covariance, the tangent projection where scattering is active and zero elsewhere. On the product with an independent three-dimensional Wiener process $W$ set

$$
 D_t=T_t+\int_0^t (I-\Pi_s)\,dW_s.
$$

The [projection approximation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProductRegularize.lean) at left endpoints suppresses readings where the momentum norm is within one mesh interval of a possible zero. The previously proved Lipschitz bound on that norm justifies the suppression. The complementary noise has zero cross variation with $T$, and $\Pi+(I-\Pi)^2=I$. The [momentum coefficient](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProductIntegral.lean) kills the complement. Consequently $D$ recovers exactly the original momentum martingale and the original measured trajectory law.

To verify the increment distribution, take a scalar projection $X=\theta\cdot D$. On a uniform partition of $[v,w]$ the sums $S=\sum_j X_{t_j}\Delta X_j$ are bounded in $L^2$ by orthogonality and the conditional second moment identity. The absolute sum of the Taylor errors for $\exp(i\Delta X_j)$ is bounded by

$$
 4\min(1,\max_j|\Delta X_j|)\bigl(X_w^2-X_v^2-2S\bigr).
$$

Path continuity, dominated convergence and Cauchy–Schwarz give [vanishing integrated error](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyRemainder.lean). With the indicator of any past event at $v$, the one-step multiplier on the characteristic function is $1-|\theta|^2\Delta t/2$ up to that error. Iteration gives the Gaussian exponential $\exp(-|\theta|^2(w-v)/2)$ times the mass of the event. The [vector law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLevyVector.lean) identifies independent Gaussian increments relative to the extended past. This proves weak realization separately for each species. Uniqueness remains open.

## Joining the histories

The deuterium and tritium sink measures come from a single law of marked reactions. Its marks record time, position, two incident momenta and the draw determining the products. Its [spacetime marginal](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointCount.lean) on a measurable set $A$ is

$$
 \int_0^{10}\int_E \mathbf1_A(t,x)\,10^{20}\mathcal R(f(t,x,\cdot))\,dx\,dt,
$$

where $E$ is the recorded region and $\mathcal R$ uses the calibrated gate. Each fuel slot has only removal. Thus the [projection to that incident phase](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointIncident.lean) is exactly the terminal law of fuel histories ending strictly before time ten. Histories still alive at the terminal time are excluded.

[Disintegrate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointPair.lean) these restricted histories, including the extra Wiener coordinates, over their terminal phases. Attach each conditional law in turn to the same reaction mark. Both endpoint relations then hold almost everywhere for the resulting measure. [The clocks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointContact.lean) put the two incoming particles at the same time and position with the specified momenta. The reaction projection is unchanged, so [four-momentum is conserved](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointConservation.lean) almost everywhere and the kinetic energy increment is the mass defect.

The two product projections recover the [neutron and gross fast helium births](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointProducts.lean). The fast helium birth term is separated from the loss by slowing. The common law accounts for reaction events and birth states. [N-511](circular-four-trajectories.md) supplies subsequent product histories and conditional laws on launched segments. The Brownian assertions concern the original extended species measures. Selecting histories by their future reactions can bias the drivers.

## How many reactions?

The joint measure $J$ gives a count, with weights coming from the measured path law. Its [time prefixes](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointReadings.lean) agree with the pulse readings. If $N_0$ denotes the nominal initial electron count for the occupied volume used in the calibration, then

$$
 0<\frac{816.98}{17589}N_0\ \le\ J(\mathrm{all}).
$$

[The proof](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointLower.lean) divides the lower bound on fusion energy by the release per reaction in the same units. This is a bound on the mass of the event measure. It gives no lower bound for an individual sample of a finite particle simulation.
