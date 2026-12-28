# Conditional kinetic laws and the occupation clock on a pulse interval

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-493` |
| Title | Conditional kinetic laws and the occupation clock on a pulse interval |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-489](circular-all-time-histories.md) |
| Dependency requirement | The measured generator, signed phase source, one-interval positive extension and compact momentum support |
| Produces | Conditional endpoint and occupation kernels, their support in the future light cone and an exact conditional time marginal |
| Difficulty | Research. The conditional occupation law has variable mass. A bound on the speed must constrain the entire law after conditioning on the input. |
| Status | Verified for every individual subinterval. A joint conditional law consistent across intervals remains open. |
| Lean evidence | [Record.kinetic_slab](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingRecord.lean), [Record.kinetic_kernels](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingIndexed.lean), [Conditional.time_windows](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingClockExact.lean) |
| Audit evidence | Circular and full checks at [531c0da9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/531c0da9) covering 57,243 circular and 121,824 total project declarations. |
| Last updated | 2026-12-29 |

## Inputs, endpoints and visits

Fix a recorded ten-second pulse, one of the four observed species, and an interval $[r,s]$. The state $x=(t_x,q_x,p_x)$ includes the physical time. Add positive phase production during the interval to the initial stock to get the input measure $A$. Add the magnitude of negative phase production to the final stock to get $B$. Write $M$ for the measured phase occupation in the interval. Production and removal are the positive and negative parts of the signed source on phase space. Cancelling velocities before taking those parts could erase a removal and a birth.

The [conditional theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingIndexed.lean) supplies a probability kernel $K_x$ for the end state and a finite kernel $L_x$ for occupied states. Their [marginals](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingFibre.lean) are
$$
 \int K_x\,A(dx)=B,\qquad \int L_x\,A(dx)=M.
$$
For every test $u$ in the finite span of smooth tensors in time, position and momentum, [the conditional equation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingConditional.lean) is
$$
 \int u(y)\,K_x(dy)-u(x)=\int (\partial_t+\mathcal L)u(y)\,L_x(dy)
 \quad\text{for }A\text{-almost every }x.
$$
Here $\mathcal L$ includes streaming, Lorentz acceleration and angular diffusion with the measured coefficient. The exceptional input set may depend on $u$. The proof first [applies the abstract construction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingMeasured.lean) to the measured coefficients. Multiplying by bounded Borel functions of the input makes the identity hold on every measurable input subset. The occupation law has a bounded input marginal by the slab length and the integrated equation for the time coordinate. This justifies [disintegration](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingDisintegrate.lean) over the same input law as the endpoint kernel.

## Finite speed in the conditional law

For any spatial vector $v$, consider the score
$$
 h_v(t,q,p)=\langle v,q\rangle-(c\|v\|+1)t.
$$
The [exponential test](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingTilt.lean) $e^{\lambda h_v}$ has generator at most $-e^{\lambda h_v}$ for $\lambda\ge1$, because the particle speed is at most $c$. Localize the input to a lower score region and let $\lambda$ increase. The exponential growth excludes any positive conditional endpoint or occupation mass strictly above the starting score. A countable dense family of $v$ and continuity [give all score inequalities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCausal.lean) at once. Taking $v=0$ gives $t_y\ge t_x$. Large multiples of the displacement direction then give
$$
 \|q_y-q_x\|\le c(t_y-t_x).
$$

## An identity simultaneous in the time window

For $A$-almost every input $x$ and **every Borel time set** $U$,
$$
 L_x\{y:t_y\in U\} =
 \int |U\cap(t_x,t_y]|\,K_x(dy).
$$
Testing the time coordinate proves that the total occupation is the mean remaining lifetime. For the stronger formula, use the [antiderivatives of powers](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingClockMoments.lean) in the conditional identity. This gives all moments of the two time measures on the compact interval. Countably many null sets can be discarded at once. The compact moment determinacy theorem in Tau Ceti then [identifies the measures](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingClockExact.lean), so no further exceptional inputs are needed for the choice of $U$.

## What remains

[N-489](circular-all-time-histories.md) already realizes the prescribed phase distributions on a path space. The argument here fixes one interval and constructs kernels for that interval. Identifying those kernels with conditional laws of a single process requires a further consistency argument, including particles born or removed within the pulse. In particular the general generator identity conditional on all past observations has not yet been deduced.
