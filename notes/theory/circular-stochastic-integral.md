# Stochastic integration on the measured particle histories

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-505` |
| Title | Stochastic integration on the measured particle histories |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-501](circular-angular-motion.md) |
| Dependency requirement | Continuous kinetic martingales with their conditional covariances on the same finite history measure |
| Produces | Stochastic integrals for all kinetic tests and a normalized tangential noise with exact recovery |
| Difficulty | Research. The angular diffusion matrix loses rank and its square root grows at small momentum. |
| Status | Lean proves the forward and inverse stochastic representations. [N-507](circular-reaction-histories.md) supplies the additional noise and verifies the Brownian law. |
| Lean evidence | [kinetic_representation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoRecord.lean), [kinetic_tangential](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLiftRecord.lean), [recover](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular.lean) |
| Audit evidence | Circular and full checks at [33d263c4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/33d263c4) covering 61,034 circular and 125,615 total project declarations. |
| Last updated | 2026-12-29 |

## Which integrals are determined by the histories?

Fix one of the four observed species and a nonnegative angular coefficient $\alpha$. On the finite law from [N-501](circular-angular-motion.md), let $M$ denote the three momentum martingales and $N^u$ the generator-corrected process for an admissible kinetic test $u$. All increments use the active lifetime. Then

$$
 N_t^u-N_0^u =\int_0^t \nabla_p u(s,X_s,P_s)\cdot dM_s .
$$

The [Lean construction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoLaw.lean) defines this integral by stopped left sums. For a step integrand $G$, expansion of the squared error and conditioning on each left endpoint gives the isometry with the time integral of

$$
 (G-\nabla_p u)^\top a(G-\nabla_p u),\qquad
 a=2\nu(P)(|P|^2 I-PP^\top).
$$

The mixed term uses the covariance of the kinetic test with each momentum coordinate. This identifies the integral on the original law. The [maximal estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoConvergence.lean) gives mean-square control uniform in time and convergence in outer probability for the uniform path distance. A [diagonal selection](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingItoDiagonal.lean) gives one deterministic subsequence converging uniformly almost surely for any prescribed countable collection of tests. Representing this test class does not imply a representation theorem for every martingale of the filtration.

## Normalizing and recovering the angular noise

When $\alpha>0$ and $p\ne0$, write $\nu(p)=\alpha/|p|^3$. Define

$$
 \sigma_{j\ell}(p)=\sqrt{2\nu(p)}(e_\ell\times p)_j,
 \qquad H_{\ell j}(p)=\frac{(e_\ell\times p)_j}{\sqrt{2\alpha}\sqrt{|p|}}.
$$

Set both matrices to zero in the degenerate cases. For fixed $\alpha$, the entries of $H$ extend continuously to zero. On the active nondegenerate phases, $\sigma H$ and $H\sigma$ are the projection $\Pi$ onto the plane perpendicular to $p$.

The [normalized martingale](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingLiftLaw.lean) $T=\int H\,dM$ has conditional covariance density $\Pi$ and cross covariance density $\sigma$ for $(M,T)$. They vanish on inactive phases. In the [reverse direction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular.lean), bounded continuous truncations of $\sigma$ define the square-integrable integral
$$
 M=\int\sigma\,dT.
$$
The truncation error is controlled by the integrable angular variance, even though $\sigma$ itself can grow like $|p|^{-1/2}$. A three-dimensional Brownian driver would also have to supply the missing normal variance and the increments on inactive phases.
