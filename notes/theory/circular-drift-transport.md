# Neutral transport and the velocity of a measured path

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-482` |
| Title | Neutral transport and the velocity of a measured path |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-475](circular-ten-second-device.md), [N-476](circular-measured-transport.md), [N-479](circular-neutral-paths.md) |
| Dependency requirement | Spatial current constraints, conditional gain comparison and the relative neutral launch class |
| Produces | Measured rates and energy reserve, signed transport with a protected launch region, individual drift and a kinetic obstruction |
| Difficulty | Research. Simultaneous time and volume estimates and a sharp action bound for active paths |
| Status | Verified in Lean with the two classes of runs specified below |
| Lean evidence | Default library, [ten_second_neutral_transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityControlled.lean), [Record.drift_paths](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionSuperposition.lean), [Record.phase_observations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossMarksRecord.lean) |
| Audit evidence | Circular and full declaration checks at [ce0accbe](https://github.com/siddhartha-gadgil/PlasmaLean/tree/ce0accbe), covering 51,804 and 116,385 project declarations respectively. |
| Last updated | 2026-12-29 |

## What is stable under a neutral change of launch

Choose a small positive fraction $\theta$ of the nested survey before fixing the preparation, the perturbation size or the dilation. It may be chosen below any prescribed positive number. For sufficiently small relative neutral changes of launch in [N-479](circular-neutral-paths.md), every time trace of the constructed solution gives a [physical measurement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMetered.lean). One survey works for every admissible perturbation at the chosen scale. The perturbation radius is positive and independent of further increases of scale. It can depend on the fraction, kinetic parameters and chosen tolerance.

Use the actual initial isotope inventories. A [recorded gain](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityGainSI.lean) greater than $16.398$ compares the fusion yield to startup absorption plus the recorded auxiliary contribution, without first assuming the transport inequalities. The signed balances, Gauss probes and centered heat are measured from the solution. Safe plant data are separate inputs.

Let $N_*$ denote the design electron count of the occupied region. The [power bounds](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityControlled.lean) compare fusion power from below and deposited alpha power from above with the two-zone references at each time, allowing $0.0003\,N_*\,{\rm keV/s}$ on the respective sides. In particular the [reserve](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityBudgeted.lean) satisfies
$$
 \frac{E_\alpha}{E_{\rm fusion}}Y(t)-D_\alpha(t)
 \ \ge\ 0.00038\,N_*\,t\ {\rm keV},
$$
where $Y$ is accumulated fusion energy, $D_\alpha$ is accumulated alpha deposition and $t$ is in seconds. This rules out an overdraft at any positive time in the model.

On each cut of fraction $z\ge\theta$, centered heat is bounded below by its reference less $0.9$ keV per design electron on the cut. Each measured particle inventory is bounded below by its reference less $0.002$ times that design count. Protecting the launch on the [twelve-light-second neighborhood](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityGuard.lean) of the entire innermost chosen region suffices to reach every smaller positive cut and the signed transport contract. The [diagnostic reduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityMargins.lean) additionally requires control of the annuli used for the core and edge temperature and density tests. This condition is stronger than the cumulative bounds on single cuts. Subtracting two nearly equal cumulative estimates can give a poor relative error on their difference.

[N-484](circular-neutral-survey.md) supplies these annular estimates and the complete performance statement. The choice of the finest regions depends on the class of perturbations.

## The velocity of each history

Return to the original measured family. The velocity statement is about a channel with density $\rho$, spatial current $J$ and signed source $S$. Let $X$ be the position of a random history, extended constantly before birth and after removal, and $\mu$ its finite measure. We previously realized all one-time stocks and the vector current, including its circulating part. A new constraint on the same path ensemble gives
$$
 \int \frac{|X(t)-X(s)|^2}{t-s}\,d\mu
 \ \le\ \int_s^t\int_D\frac{|J|^2}{\rho}\,dx\,du
 \qquad(0\le s<t\le 10).
$$
The integrand on the right is defined as zero in vacuum. This [sharp inequality](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionRecord.lean) holds simultaneously over all intervals. In the construction the cost is centered by subtracting the squared speed cap times the active lifetime. This changes it to a nonpositive cost, allowing a one-sided bound in the separating-functional argument. The same amount is restored by the occupation identity.

Passing to derivatives gives the action bound. The mixed term with $J/\rho$ is fixed by the current measure, and its squared norm is fixed by the occupation measure. Thus the integral of $|\dot X-J/\rho|^2$ over active times vanishes. [Almost every history](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossActionIndividual.lean) has a positive lifetime, encounters positive density almost everywhere during it, and satisfies
$$
 X(t)-X(s)=\int_s^t(J/\rho)(u,X(u))\,du
$$
on **every** live interval. The integrated actions agree. No uniqueness of the characteristic through an individual spacetime point is needed.

## A microscopic obstruction

Sample the conditional species and physical momentum distribution at the current position. Use the appropriate number or energy weight of the channel. The [marked histories](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossMarksLift.lean) recover every Borel test of position and the mark at each specified time. The conditional mean of the transport velocity is the path derivative for almost every live time.

At positive density the conditional velocity variance is strictly positive. For each species the momentum density gives zero mass to any one momentum, and the velocity map is injective. In particular a conditional sample has probability zero of giving the mean velocity. The action identity forces the path derivative to equal that mean. The [incompatibility](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossMarksObstruction.lean) holds at almost every time with positive stock, for **any** ensemble satisfying the spatial law, vector-current constraints and sharp action bound.

A time-correlated momentum process with true particle velocities would have to permit extra kinetic action. Independent sampling at each time supplies no collision dynamics. Neither the obstruction nor the measured drift proves nonexistence of a microscopic realization.

[N-485](circular-velocity-windows.md) constructs different complete paths with velocity error tending to zero and exact one-time marks.
