# Geometric costs and a first correction for magnetic return

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-523` |
| Title | Geometric costs and a first correction for magnetic return |
| Kind | proof |
| Addresses | `G-1`, `G-7`, `G-8`, `Q-41`, `Q-43` |
| Depends on | [N-520](circular-return-cost.md) |
| Dependency requirement | The calibrated jumps and strip tests for the bounds, or a common strip with Diophantine estimates for the correction |
| Produces | Two further constraints on the original proof and the exact nonlinear remainder of a corrected seed |
| Difficulty | Research. The two analytic constructions constrain different parameters. A change in size cannot remove a dimensionless shape constraint. |
| Status | The estimates are proved. The corrected seed still needs a verified nonlinear bound on separated sheets. |
| Lean evidence | [Distortion](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorWall.lean), [inner amplitude](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorBand.lean), [secant test](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCohomSlope.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## Independent checks on the old scale

The cost in [N-520](circular-return-cost.md) is partly geometric. Suppose the old return data and the two vacuum fields satisfy the stated pressure jumps, including $\mu(Q-H)=28.8$. On the nearby cancelling torus $K$ furnished by the return proof, let $R$ denote cylindrical radius and $LG$ the intermediate field. In the marked coordinates the following estimates hold pointwise.
$$
 4.6656\cdot10^{26} R^2
 \le (\|LG\|^2+57.6)\,\|\partial_1 K\|^2.
$$
Where the intermediate field corresponds to at most $5300$ T in the original units one has $\|\partial_1 K\|\ge 5.7\cdot10^8 |R|$. Uniform changes of length leave this ratio fixed. It depends on the marked parametrization. Treating it as a lower bound for the aspect ratio of every surface would lose a hypothesis.

A second test comes from the *inner* jump. For the specified Newton tube, patch, smallness bound on $2u^2$, and
$$
 L^2u^3=\mu_{\rm pulse}(512696.52288-461426.870592),
$$
the [band bound](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorBand.lean) gives $L>4\cdot10^{13}$ and a magnetic scale for $L/2$ above $2.8\cdot10^{12}$ T. Improving only the outer proof would still leave this cost.

## An alternative first correction

In strip coordinates let $H(z,P)$ be the energy and $V(z,P)$ the angular velocity. Use successive cohomological equations for the graph displacement $P$ and phase correction $\phi$. With base frequency $b$, twist approximation $Q(z)$ and corrected frequency $\widehat b$, the [exact residuals](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCohomFields.lean) are
$$
 H_{\rm new}(z)=H(z,P)-H(z,0)-bP,
$$
$$
 V_{\rm new}(z)-\widehat b
 = V(z,P)-V(z,0)-Q(z)P
   +(\partial_x\phi)(V(z,P)-b).
$$
The terms on the right measure nonlinear variation, error in the chosen derivatives and a product of two corrections. Calling them quadratic requires bounds on each factor. The [secant estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCohomSlope.lean) reserves explicit margins for the correction before placing a frequency in the selection window. The identity alone gives neither convergence nor a smaller realized field.

The [diluted family](circular-dilute-radiation.md) attacks a different parameter. It keeps the analytic construction, changes physical density and time, and leaves the cost of the original fixed-density problem unchanged.
