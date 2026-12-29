# The field cost of the analytic return proof

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-520` |
| Title | The field cost of the analytic return proof |
| Kind | proof |
| Addresses | `G-1`, `G-7`, `G-8`, `Q-41`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-518](circular-spectral-budget.md), [N-519](circular-angular-relaxation.md) |
| Dependency requirement | The analytic return data with two retained centers, calibrated outer pressure jump and the stated field envelope |
| Produces | An explicit lower bound for the field forced by this certificate and an alternative residual criterion |
| Difficulty | Research. Small parameters in a sufficient existence argument can force very large fields even after the current estimate improves. |
| Status | The lower bound is verified. An alternative criterion has an exact coincident seed and has yet to be verified on a finite-pressure device. |
| Lean evidence | [Return limit](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMDrop.lean), [field floor](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMDevice.lean), [target](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMWindow.lean), [residual criterion](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorMatch.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## Two independent choices that force very large fields

The [geometric current estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFloor.lean) uses a sufficient threshold on the field amplitude. In the indicated family it makes the requested relative tolerance times the lower field bound exceed $2.5\times 10^{15}$ T. [Angular relaxation](circular-angular-relaxation.md) gives a different way to control signed conduction. A second difficulty survives even if one makes no demand on current.

The geometric construction uses a Newton iteration for an analytic return map. Write $t$ for the normalized outer jump, $D$ for the comparison scale and $e$ for the initial error in its majorant. The [coefficient estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMRate.lean) gives $A\ge 8.8\times10^{16}$. The very first quadratic step and the allowed error budget imply $1.76\times10^{17}e\le1$. The comparison assumptions then imply
$$
  1.056\times10^{18}D\le1,\qquad
  1.1\times10^{36}|t|\le1.
$$

The estimates apply to a pair in the comparison family. The retained-center and window conditions supply such a pair, including a distinct neighbor. Thus they apply to the original return certificate itself.

## Physical consequence

Write $\ell>0$ for the field amplitude, independent of physical length. At the outer pressure step
$$
 \ell^2 t = \mu_{\rm pulse}(461426.870592-0).
$$
[Calibration](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMDevice.lean) yields $\ell>5.6\times10^{18}$. At the vacuum permittivity, the magnetic conversion of $\ell/2$ exceeds $3.9\times10^{17}$ T. With the specified envelope, every point of the protected tube exceeds that field strength. This is a necessary consequence of the auxiliary inequalities in this proof. It gives no lower bound on every stellarator.

Conversely, [the moderate amplitude target](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinKAMWindow.lean) gives an explicit sufficient window $30\le\ell\le11000$ under the normalized core strength hypothesis. It entails the ten-second device theorem and the conditional inverse-frequency test on a suitable tube. No device meeting these additional conditions has been constructed.

## A different small quantity

At coincident surfaces the field trace for the total pressure jump is an [exact seed](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorCenter.lean) for the exterior return problem on a common regular complex strip. Both defects vanish. A useful alternative is to measure the true holomorphic residual after a predictor and to estimate its secant as the retained labels vary. The [new test](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorTest.lean) can accept a finite pressure jump. The [selection argument](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinAnchorMatch.lean) allows an offset and a positive slope for the predictor. The retained windows can be chosen arbitrarily narrow without charging the full separation of their centers against the error budget.

This leaves three concrete tasks. Construct separated physical sheets, control the predicted return on a common complex strip with verified twist and secants, and retain the geometric and field bounds through the rest of the construction. Coincidence alone has zero intermediate volume and cannot be used as a device.

[Return geometry](circular-return-geometry.md) examines the independent inner jump and the first correction. [The longer pulse](circular-dilute-radiation.md) addresses the field constraint by lowering the density while retaining the original return argument.
