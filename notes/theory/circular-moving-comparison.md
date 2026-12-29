# Comparing ideal motion and a reacting pulse at the same physical points

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-514` |
| Title | Comparing ideal motion and a reacting pulse at the same physical points |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-512](circular-expanding-core.md), [N-513](circular-spatial-duration.md) |
| Dependency requirement | The protected kinetic core and the ideal radial solutions on dilations of one device |
| Produces | A ten-second magnetic estimate and a two-sided stress discrepancy on a volume containing both marked tori |
| Difficulty | Research. Material labels move while the measurements refer to fixed points. |
| Status | Verified for an open interior region. Exact agreement fails there for every nonzero radial rate. |
| Lean evidence | [ten_second_comparison](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonDevice.lean), [Available](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonAvailable.lean), [magnetic and stress](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonMeasured.lean), [defect and excludes_matching](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonDefect.lean) |
| Audit evidence | Circular and full checks at [52f4d638](https://github.com/siddhartha-gadgil/PlasmaLean/tree/52f4d638) covering 64,281 circular and 128,862 total project declarations. |
| Last updated | 2026-12-29 |

## What stays fixed?

Choose one device with [ten-second witnesses](circular-unified-pulse.md). A [reference window](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonWindow.lean) $D$ is open, contains both marked tori and the closed volume enclosed by the outer marked torus, and has compact closure in the inner plasma. At physical length $L=c_{\rm light}\Lambda$, compare the solutions at each fixed position $z\in LD$. This region has positive volume $L^3\mathrm{vol}(D)$.

Choose positive reference mass densities and positive energy and displacement allowances $E,A$. There is an interval of speeds $0<|k|\le v$ chosen before the size. At every sufficiently large size, the [ideal family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonFamily.lean) has energy below $L^3 E$ and deformation allowance $(1+L)A$. It exists throughout the measured pulse. Its radial factor and displacement are

$$
  a=1+kt/L,\qquad P_t(Lx)-Lx=kt\,x\quad(x\in\overline D).
$$

Thus a point at a nonzero reference radius moves a fixed physical distance when $k$ and $t$ are held fixed.

## Field and stress

At the fixed point $z=Lx$ the original label is $Lx/a$. Compact containment keeps this label inside the initial core throughout the pulse. In reference magnetic units the ideal field is $a^{-2}F(x/a)$ while the protected kinetic field is $F(x)$. A [uniform derivative estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonBounds.lean) and the SI magnetic conversion factor $b_0$ give

$$
 L\|B_{\rm ideal}(t,z)-B_{\rm measured}(t,z)\|
       \le |b_0| C |k| t
$$

for $0\le t\le10$. The constant $C$ is independent of length and speed.

For each such time and almost every point in the window the measured material stress on a unit vector $X$ is $p=512696.52288$ Pa. Its ideal pressure counterpart is $p a^{-4}$. The signed error satisfies

$$
 L\big(\Pi_{\rm measured}(X,X)-p_{\rm ideal}\big)
  = p\,kt\,\frac{a^3+a^2+a+1}{a^4}.
$$

The [positive coefficient](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleComparisonPressure.lean) lies between $1/16$ and $240$ for the allowed factors. Hence the pressure error is exactly of order $1/L$ at fixed $kt\ne0$. At every positive time it is nonzero almost everywhere on an open set of positive volume.

## Scope of the obstruction

The common device, launch and observation region allow a quantitative test of one proposed identification of the two evolutions. Exact pressure agreement would require eliminating radial compression in this protected region, changing the thermodynamic law, or allowing the measured core to respond. In particular the obstruction leaves open motion confined to the shell. Bounds in this window alone say nothing about the narrow regions crossed by a moving pressure discontinuity.

[The whole-vessel estimate](circular-whole-comparison.md) extends the comparison to the jump layers and the gap in mean square.
