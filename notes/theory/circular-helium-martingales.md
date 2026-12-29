# One fast-helium path for the generator and the conversion clock

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-522` |
| Title | One fast-helium path for the generator and the conversion clock |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-515](circular-helium-completion.md) |
| Dependency requirement | A measured record and the stopped kinetic law with bounded conversion intensity on the ten-second clock |
| Produces | Two martingale laws in the same filtration on a completed history |
| Difficulty | Research. The auxiliary process restarts on artificial marks. These must disappear from both the generator and the observations. |
| Status | Both laws hold with the stated terminal convention. Further work concerns the longer physical clock and the treatment of interactions. |
| Lean evidence | [Joint law](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartReadingLaw.lean), [work](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartWork.lean), [telescoping](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTelescope.lean), [common filtration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartShared.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## The observed particle

The clock of [N-515](circular-helium-completion.md) rings at a rate of three per second during fast flight. A ring either marks thermal conversion with probability $\lambda/3$ or restarts the auxiliary kinetic path. The restart rate $3-\lambda$ is an artifact of the construction. An observer should be able to test the kinetic equation without identifying those restarts.

Let $s$ be the birth time, $\tau$ the end of fast flight capped at ten seconds, and $Z_t$ the phase of the joined particle, held at its endpoints outside $[s,\tau]$. For any integrand $g$ put
$$
 A_t(g)=\int_{(s,\min(t,\tau)]} g(Z_w)\,dw .
$$
The interval is empty before birth. For the conversion rate and any admissible kinetic test with value $f$ and generator $Lf$, the [two processes](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartShared.lean)
$$
 \mathbf{1}_{\{\tau<t\}}-A_t(\lambda),\qquad f(Z_t)-A_t(Lf)
$$
are martingales for **one filtration**. The second has continuous paths almost surely. The strict inequality in the first counts conversions observed before the test time and never counts a survivor at the terminal time. The kinetic tests lie in the stipulated span of tensor tests. The filtration includes the initial observation, past phases and prior conversion, with measurable null modifications.

## Where the restarts went

A restart has the same exit and new entry state. The joining construction uses this equality to continue the history with the conditional law of the next excursion. The finite expected number of visits rules out an infinite sequence on a set of positive measure. The pathwise [work identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartWork.lean) also survives the joining.

For a bounded past event, condition each excursion increment with respect to the information already available. Absolute integrability of the sum permits integration over the joined law. Then [telescope](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRestartTelescope.lean) the endpoint values and add the occupation integrals over consecutive time intervals. The resulting identity holds almost surely for all time pairs. The debit $A_t$ depends solely on the physical occupation after birth. Verifying adaptedness and the set integral identity gives the two conditional expectations.

The conclusion is a stopped martingale problem for the specified kinetic model. It does not identify the removal law with a measured microscopic slowing-down kernel and does not establish uniqueness in law.

**Follow-up, 29 December 2026.** [N-530](circular-dilute-helium.md).
