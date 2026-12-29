# Four particle histories at one fusion event

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-511` |
| Title | Four particle histories at one fusion event |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-507](circular-reaction-histories.md) |
| Dependency requirement | A ten-second measured record and nonnegative angular coefficients for all six species |
| Produces | A common measure on reactions with two incident paths and two product paths |
| Difficulty | Research. The kinetic equation gives only the signed difference of the fast helium source and sink. Joining a path at every reaction requires the full birth measure. |
| Status | Verified for the measured transport equations. Conditioning on future particle endpoints can affect the driving noise. |
| Lean evidence | [kinetic_tracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTrackRecord.lean), [FourTracks](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointTracks.lean), [alpha_histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointPieces.lean), [fresh](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRevealed.lean) |
| Audit evidence | Circular and full checks at [52f4d638](https://github.com/siddhartha-gadgil/PlasmaLean/tree/52f4d638) covering 64,281 circular and 128,862 total project declarations. |
| Last updated | 2026-12-29 |

## The missing population

A joint reaction mark specifies the incident deuteron and triton and the two product momenta. [N-507](circular-reaction-histories.md) gave the incoming paths. Attaching the [neutron](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutralRecord.lean) uses a change of momentum coordinates $q=(m_\alpha/m_n)p$. The [observer](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointNeutral.lean) has the original velocity and angular rate in these coordinates, with zero Lorentz force. Converting back gives the physical birth momentum.

The [charged product](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointAlpha.lean) experiences the measured electromagnetic fields. Write $f$ for its fast density, $g$ for its gross birth density and $c$ for its rate of conversion to thermal helium. The signed source is $s=g-cf$. Trajectories built from the positive and negative parts of $s$ miss an equal amount of each process,

$$
  x=g-s_+=cf-s_-=\min(g,cf).
$$

For example, when births balance slowing pointwise, the signed source vanishes and every fusion birth would be lost. The [extra intensity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointExcess.lean) is absolutely continuous with respect to occupied states, with [rate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointHazard.lean) $r=x/f$ on $f>0$ and harmless values elsewhere. The measured bound $c\le 3$ per second gives $0\le r\le 3$.

## Splitting a trajectory

A cut strictly inside a live trajectory produces one end and one start at the same state. The two parts still account for the original occupation. In one round propose a uniform time in the ten-second interval and keep a cut on a living segment with probability $r/3$. The added intensity is $rf/30$ for each endpoint. The [iteration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRounds.lean) takes thirty rounds. Its success uses the fact that the occupation remains unchanged at every stage. The resulting [endpoint identities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointSplitEnd.lean) recover all fast births and all losses to thermalization separately, with the initial and surviving populations handled at times zero and ten.

There is a filtration issue. For a segment already launched, the observer may know its start, its phase and noise history through time $s$, and its end censored at $s$. [The Gaussian increment identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointRevealed.lean) still holds on this information. [The conditional identities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointConditionalRecord.lean) also give zero conditional mean for the stopped generator tests, momentum after subtracting the drift and the stopped driving noise. This holds for the segment population and the charged daughter marginal of the joint law. Giving the true future end in advance would change the question.

## The joint law

[Disintegrate the fast birth measure](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointJoinAlpha.lean) over the prescribed birth state and attach the resulting segment to the other three paths. [Almost surely](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeJointFour.lean), all four trajectories meet at the mark with the prescribed physical momenta. Both outgoing segments have positive lifetime. The mark law is unchanged, so four-momentum is conserved and the measured total reaction count is the mass of the law. In particular, for the nominal electron count $N_0$ of N-507,

$$
  J_4(\mathrm{all})\ge (816.98/17589)N_0>0.
$$

This is a statement about a measure of histories. The stochastic equations on the individual path populations apply before conditioning on the joint reaction. Extending the charged path past its loss requires a further matching step at conversion to thermal helium.

[N-515](circular-helium-completion.md) gives a joint law through thermal conversion, the energy balance and a conditional intensity on individual excursions.
