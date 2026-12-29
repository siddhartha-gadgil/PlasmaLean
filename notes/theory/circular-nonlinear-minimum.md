# Nonlinear potential energy on two moving plasma cells and a vacuum gap

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-497` |
| Title | Nonlinear potential energy on two moving plasma cells and a vacuum gap |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-470](circular-fixed-wall-performance.md), [N-494](circular-unified-pulse.md) |
| Dependency requirement | The positive two-surface ideal form, corrected equilibrium, wall gap and normal graph coordinates |
| Produces | A local finite-displacement energy minimum, an exact harmonic vacuum representative and a conditional bound on interface motion |
| Difficulty | Research. Cubic geometric errors must be controlled uniformly for rapidly oscillating surfaces and arbitrarily large flux changes. |
| Status | Lean proves the variational result at launch. [N-500](circular-ideal-motion.md) derives flux and energy for a given smooth ideal motion. |
| Lean evidence | [coercive](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCoercive.lean), [harmonic_vacuum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHarmonic.lean), [physical_minimum](../../PlasmaLean/Design/CircularMovingGraphWallFinitePhysical.lean), [physical_no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteBudget.lean), [ten_second_minimum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteDevice.lean) |
| Audit evidence | Circular and full checks at [a8426d7f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a8426d7f) covering 58,880 circular and 123,461 total project declarations. |
| Last updated | 2026-12-29 |

## Which energy is minimized?

Keep the conducting wall fixed and move the two corrected interfaces by small normal graphs $f,g$. One diffeomorphism $\Phi=\mathrm{id}+V$ moves both surfaces and fixes the exterior of the wall. Inside the two plasma cells, independent rearrangements by material isotopies may precede $\Phi$. This permits tangential slip across the pressure jump. The magnetic flux is pushed forward and mass is conserved. The vacuum field $Y$ must have the prescribed transported pairings against closed one-forms. These pairings include the fluxes through cuts and the boundary data.

In magnetic units the [physical potential](../../PlasmaLean/Design/CircularMovingGraphWallFinitePotential.lean) sums the integrals of
$$
 |B_{\rm new}|^2+\frac{2\mu p}{\gamma-1}\rho^\gamma
$$
on each actual plasma region, with its own positive initial pressure $p$ and density relative to its initial value, and $|Y|^2$ on the actual gap. The same neighborhood works for every $\gamma>1$. Write $\Delta E$ for the change from the initial energy.

## The estimate

Write $D$ for the sum of the squared graph heights integrated with the reference surface weights, $L$ for the sum of the two half-order load forms, and $C>0$ for the wall constant. In the moved gap there is a unique least-energy field $Y_*$ up to almost-everywhere equality. The [physical theorem](../../PlasmaLean/Design/CircularMovingGraphWallFinitePhysical.lean) gives
$$
 \Delta E\ \ge\ \frac D2+\frac{L}{4C}
       +\int_{\rm gap}|Y-Y_*|^2
       +\frac{\mu\min(p,q)}{2|W|}
          \left(\sum_{\rm cells}\int|\rho-1|\right)^2 ,
$$
where $|W|$ is the volume inside the wall and $p,q$ are the two initial pressures. Thus a nonzero interface displacement costs strictly positive energy. Particle relabelings can leave the measured state fixed.

## Why the second variation suffices here

Put $A=DV$, $J=\det(1+A)>0$, and write $B+U$ and $n$ for the magnetic flux and unit-normalized mass in the reference coordinates. The [stored density](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEnergy.lean) is
$$
 \frac{|(1+A)(B+U)|^2}{J}+
 \frac{2\mu p}{\gamma-1}J\,(n/J)^\gamma .
$$
The flux increments may be arbitrarily large in $L^2$. For the magnetic term, test the perspective inequality $|y|^2/J\ge 2 z\cdot y-J|z|^2$ at
$z=B+U+AB-(\mathrm{tr}\,A)B$. The [expansion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteExpansion.lean) and [integrated estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteIntegral.lean) pair $U$ with closed tests. The first variations cancel between the three regions by the pressure jumps. The remaining surface curvatures enter exactly the linear ideal estimate. The convex thermal support plane leaves the nonnegative remainder $H$ after using the two mass identities.

For $h$ bounding $V,DV$ uniformly and $Q=U+\operatorname{curl}(V\times B)$, the [sum over all three regions](../../PlasmaLean/Design/CircularMovingGraphWallFiniteSum.lean) gives
$$
 \Delta E\ge \tfrac14\sum\|Q\|_2^2+D+H-Kh^3 .
$$
Write $s_j$ for the order-$j$ weighted absolute Fourier sum of a height. The [joint extension](../../PlasmaLean/Design/CircularMovingGraphWallFiniteLifts.lean) gives $Kh^3\le D/2$ once $s_7(f)+s_7(g)$ is sufficiently small. This comparison to $D$ matters for rapidly oscillating displacements. The wall estimate also gives $L\le C\sum\|Q\|_2^2$.

## Returning to physical space

[Pulling back closed tests](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMoments.lean) identifies the reference constraint with the entire admissible vacuum class on the moving domain. The [orthogonal projection](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHodge.lean) minimizes energy in this affine space and splits off exactly $\int |Y-Y_*|^2$. Compactly supported gradient and curl tests give [weak magnetostatics](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHarmonic.lean) there. A gradient reaching the wall instead tests the prescribed normal data. This is the Hodge construction on the actual gap.

[Change variables in both plasma cells](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEuler.lean). The exact thermal remainder on one cell is the integral of
$$
 \frac{2\mu p}{\gamma-1}\big(\rho^\gamma-1-\gamma(\rho-1)\big).
$$
For $s=\sqrt{\rho}$ the bracket less $(\gamma-1)(s-1)^2$ equals
$s(s^{2\gamma-1}-1-(2\gamma-1)(s-1))\ge 0$. Thus [a single inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEulerHellinger.lean) works for every $\gamma>1$. Apply Cauchy–Schwarz to $|s-1|(s+1)$ and use the volume bound in the wall to get the [combined density estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEulerTotal.lean).

## What prevents an excursion?

Assume the order-seven radius varies continuously. At an attempted exit from a small radius $\epsilon$, suppose $s_{13}(f)+s_{13}(g)\le R$. The [interpolation estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteHeights.lean) gives $s_7^5\le K s_{13}^3 D$ separately for each height. Consequently the threshold on the exit sphere is positive. The [energy budget](../../PlasmaLean/Design/CircularMovingGraphWallFiniteBudget.lean) permits nonnegative kinetic energy and a bound on external work. If the initial total energy plus allowed work is below the initial equilibrium potential plus that threshold, such an exit is impossible.

The result applies to the ideal fixed-wall problem at the launch of [the same device](../../PlasmaLean/Design/CircularMovingGraphWallFiniteDevice.lean). The released kinetic pulse has different equations. Neither long-time smoothness nor propagation of the required high-order bound for a nonlinear free-boundary evolution follows from this calculation.

## From the equations

[N-499](circular-vacuum-derivative.md) gives the moving vacuum work. [N-500](circular-ideal-motion.md) proves energy conservation and a stronger criterion with one Fourier tail bound. Material particles can travel far in their cells.
