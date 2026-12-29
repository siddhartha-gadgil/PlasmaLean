# Helium flight through conversion and the conditional clock

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-515` |
| Title | Helium flight through conversion and the conditional clock |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-511](circular-four-trajectories.md) |
| Dependency requirement | A measured pulse with six nonnegative angular coefficients |
| Produces | A single helium trajectory accounting for the observed populations and energy change, and a separate law for excursions with a conditional conversion rate |
| Difficulty | Research. A family of observed death measures does not specify the death intensity after the past has been revealed. |
| Status | Lean verifies the joint trajectory and the single-excursion law. A renewal argument is required to combine them. |
| Lean evidence | [Helium path](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointHeliumRecord.lean), [timeline](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord.lean), [work](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelinePhysical.lean), [restart](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartReaction.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## The order of conditioning

At a measured fusion the reactants arrive together and the neutron and fast helium ion leave with the marked outgoing momenta. To follow helium past conversion we glue a thermal path at the same location and instant. The momentum is redrawn independently from the prescribed distribution. On the paths that convert before the pulse ends, the kinetic energy lost at that instant lies strictly between $900$ and $7000$ keV. Handling recoil and thermal energy in the medium still depends on the transfer model.

In the [outgoing law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralFlight.lean) the neutron tests may reveal both complete incoming paths and the reaction mark. The fast helium tests may reveal all three other paths. For the [thermal equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointCausal.lean) one can also reveal the earlier helium stage and the conversion mark. Disintegration preserves the appropriate increment identities because the newly attached law depends only on its launch data. The ordering matters. Conditioning the neutron law on the subsequent helium path would need another argument.

Along the combined helium flight, position is continuous, absolutely continuous after launch and travels at most a light second per second. Every launched subinterval has the energy identity
$$
 K(t)-K(s)=\int_s^t q E(u,X(u))\cdot V(u)\,du
      -\mathbf 1_{\{s<\tau\le t\}}\Delta K_\tau .
$$
The magnetic and angular scattering terms do no work. The [timeline](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTimelineRecord.lean) includes the actual jump as well as the identities for the conditional mark distribution.

## What the observed conversion rate determines

Let $f$ be the fast distribution, $b$ its birth measure and $\lambda\in[0,3]$ the removal rate. A marginal loss $\lambda f$ is weaker than a predictable compensator on complete histories. We can recover the latter within individual excursions by a positive representation.

1. Multiply the equation by $e^{3t}$. With the same transport and diffusion operators the source becomes
   $$
     e^{3t}b+(3-\lambda)e^{3t}f .
   $$
   Both terms are nonnegative. [The auxiliary path law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartRecord.lean) has no removal before pulse end.
2. Discount entries by $e^{-3s}$ at their start time $s$, and apply an independent exponential clock of rate three. Survival to $t$ contributes $e^{-3(t-s)}$, cancelling the remaining factor $e^{3t}$.
3. At a ring, convert with probability $\lambda/3$ and otherwise restart. The two exit measures have rates $\lambda f$ and $(3-\lambda)f$. The clock gives the conditional identities for tests of the observed past up to that exit.

The second exit measure equals the auxiliary entry measure. Gluing successive excursions must preserve the filtration, remove artificial restarts from the observed path, and exclude infinitely many rings before the end of the pulse.

[The completed history](circular-helium-martingales.md) joins all excursions and gives the kinetic and conversion martingales in the same filtration.
