# Differentiating the vacuum energy on a moving gap

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-499` |
| Title | Differentiating the vacuum energy on a moving gap |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-497](circular-nonlinear-minimum.md) |
| Dependency requirement | The physical Hodge projection and a twice continuously differentiable motion with positive Jacobian |
| Produces | The shape derivative at a single time, expressed as Maxwell stress work on the actual domain |
| Difficulty | Research. The field is only square-integrable and a choice of representatives need not be differentiable in time. |
| Status | Proved in Lean for prescribed smooth motion and fixed closed moments. |
| Lean evidence | [Gap.minimum_rate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapMinimum.lean), [Gap.Static.rate_spatial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapStatic.lean), [Relative.allowed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeFlux.lean) |
| Audit evidence | Circular and full checks at [07a35bb8](https://github.com/siddhartha-gadgil/PlasmaLean/tree/07a35bb8) covering 60,052 circular and 124,633 total project declarations. |
| Last updated | 2026-12-29 |

## Freeze the flux for one time step

Let $D$ be the reference vacuum gap and $R_t$ a smooth family of admissible charts. Set $F_t=DR_t$ and $J_t=\det F_t>0$. A material field $Z$ gives the physical field $F_tZ/J_t$ at $R_t x$. With the magnetic energy normalized to the squared norm, [change of variables](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapIntegral.lean) gives

$$
 b_t(X,Y)=\int_D\frac{\langle F_tX,F_tY\rangle}{J_t}\,dx,\qquad
 E(t)=\min_{Z\in B+\mathcal N} b_t(Z,Z).
$$

Here $\mathcal N$ is the closed space of square-integrable fields annihilating every closed one-form used to test the boundary and cut fluxes. The [minimum is attained](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapOptimizer.lean) by the physical weak harmonic field, expressed in reference coordinates. The affine constraint space is fixed.

Fix $t$ and write $Z$ for a minimizer there. At $s$ use a possibly unrelated minimizing representative $Y$. Their difference $U=Y-Z$ lies in $\mathcal N$, so $b_t(Z,U)=0$. On a small interval around $t$, [compactness on unit vectors](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapBounds.lean) gives $b_s(U,U)\ge m\|U\|_2^2$ for $m>0$ and

$$
 |b_s(Z,U)-b_t(Z,U)|\le L|s-t|\|Z\|_2\|U\|_2.
$$

Expanding $b_s(Z+U,Z+U)$ and completing the square gives the [two-sided comparison](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapEstimate.lean)

$$
 0\le b_s(Z,Z)-E(s)\le
 \frac{L^2}{m}(s-t)^2\|Z\|_2^2.
$$

Thus the gain from readjusting the field is second order. The derivative of $E$ equals the derivative with $Z$ fixed. The latter follows by [dominated differentiation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapFixed.lean), using a multiple of $\|Z(x)\|^2$ as majorant. The argument gives a derivative within the set of chart times, including one-sided derivatives.

## Work in physical coordinates

For the Eulerian velocity $u=\dot R_t\circ R_t^{-1}$ and physical minimizer $Y_t$, [the work formula](../../PlasmaLean/Design/CircularMovingGraphWallFiniteMaterialWork.lean) reads

$$
 E'(t)=2\int_{R_t D}
 \left(\langle Du\,Y_t,Y_t\rangle-\tfrac12 |Y_t|^2\operatorname{div}u\right)\,dy.
$$

The magnetic stress is integrable for the available square-integrable field. The [variational Maxwell equation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteGapStatic.lean) with prescribed moments already implies minimality.

## Why the extension of the interface is immaterial

Compare two charts given by displacements supported inside the fixed wall, each with displacement and derivative bounded by $1/4$. Suppose the charts agree pointwise on the outer plasma torus. The [straight interpolation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativePath.lean) stays injective. A path in the complement of the torus stays in its original path component after pullback. Consequently the [two charts enclose the same volume](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeCells.lean).

In the homotopy formula for a closed test, the primitive vanishes on the torus and is supported away from the wall. [Integration by parts](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeGradient.lean) on the reference gap kills its pairing with the divergence-free field. This preserves [all the flux constraints](../../PlasmaLean/Design/CircularMovingGraphWallFiniteRelativeFlux.lean), even if the field crosses the fixed wall. In [N-500](circular-ideal-motion.md) the energy estimate and the motion can therefore use different interior extensions.
