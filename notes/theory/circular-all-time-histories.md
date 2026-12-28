# A momentum history at every time and conditional balance on one interval

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-489` |
| Title | A momentum history at every time and conditional balance on one interval |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-486](circular-microscopic-paths.md) |
| Dependency requirement | The measured occupation law and bounds on oscillations of the velocity |
| Produces | Càdlàg momenta realizing each prescribed time slice, the expected kinetic balance and an abstract one-interval conditioning theorem |
| Difficulty | Research. Time marginals do not specify conditional increments. |
| Status | The all-time and expectation conclusions are verified for the measured system. The conditional theorem is verified for a test algebra satisfying the diffusion rule. |
| Lean evidence | [cadlag_histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCadlagHistories.lean), [kinetic_balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeGeneratorExpected.lean), [Forward.slab](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSlab.lean) |
| Audit evidence | Circular and full declaration checks at [8c93374f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8c93374f), covering 56,772 and 121,353 project declarations respectively. |
| Last updated | 2026-12-29 |

## One law, including both ends of the pulse

For each observed species and smooth nonnegative momentum weight, [N-486](circular-microscopic-paths.md) constructed a single law of particle paths with the correct phase distribution at almost every time. Exceptional times matter if a diagnostic is set to take a reading at a prescribed instant.

Count disjoint open intervals in which the path has a prescribed velocity oscillation. Lower semicontinuity lets the estimate survive the limit of the approximating path laws. The [transfer proof](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeTransferCount.lean) uses the lower semicontinuous integral theorem from Tau Ceti. Finite counts at each positive threshold give [one-sided velocities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeRegularPaths.lean). The physical velocity map is invertible on the allowed momentum ball. Taking outgoing values, and the incoming value at death, gives a [right-continuous momentum with left limits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeContinuousSides.lean) in the same ball.

A fixed observation time is almost surely a continuity point of momentum. The exceptional set of paths may depend on the time. The one-sided limits now determine the [remaining phase slices](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeFullSlice.lean) from the measured laws on a full-measure set of times. This gives a single law realizing every slice, including launch and shutdown. Choosing another weight can change the law.

## What the kinetic identity says

Take weight one. For a smooth product $u(x,p)=\varphi(x)\psi(p)$, write $m_t(u)$ for the expected reward on paths present at time $t$. The [generator](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeGeneratorOperator.lean) is
$$
 Lu=\psi\,v\cdot\nabla_x\varphi+
 \varphi\bigl(F\cdot\nabla_p\psi+\nu(|p|)\Delta_{\rm ang}\psi\bigr).
$$
Here $F$ is the Lorentz force of the measured fields. With the signed phase source $S_t$ kept separate, the [balance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeGeneratorExpected.lean) on any ordered pair of pulse times is
$$
 m_s(u)-m_r(u)=\int_r^s\left(m_t(Lu)+\int u\,S_t\,dx\,dp\right)dt .
$$
This identity averages over all histories. Restricting to particles selected by their past requires a further argument.

## Conditioning a single interval

On a compact second-countable Hausdorff state space let $A,B,M$ be finite input, terminal and occupation measures. Suppose the test algebra includes constants and satisfies a diffusion product rule
$$
 L(uv)=uLv+vLu+2a\sum_j R_ju\,R_jv,\qquad a\ge0,
$$
with the test regularity, closure and integrability in [Forward](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingForward.lean) and [Closed](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingJet.lean). Assume $\int u\,dB-\int u\,dA=\int Lu\,dM$.

There is a coupling $P$ of $A,B$ and a finite measure $Q$ with second marginal $M$ such that, for every test and bounded Borel $w$,
$$
 \int w(x)u(y)\,dP(x,y)-\int w(x)u(x)\,dA(x)
   =\int w(x)Lu(y)\,dQ(x,y).
$$
The proof uses a convex polynomial approximation to absolute value to compare finite maxima. Curvature enters with a favorable sign. A [positive extension](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingExtension.lean) then gives a joint law with two possible output labels. Splitting it into terminal and occupation parts proves [the displayed identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSlab.lean). Testing the constant one recovers the first marginal of $P$.

The input can include births and the output can include removals when forming the measures. The measured generator now has the [angular product rule](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingProducts.lean) and [smooth time weights](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingTime.lean). [N-493](circular-conditional-kernels.md) applies the construction to the measured system on each subinterval. Consistency under subdivision is a further step towards a martingale law conditional on the entire past.
