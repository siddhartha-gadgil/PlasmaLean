# Absolute passage and a signed meridian signal

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-488` |
| Title | Absolute passage and a signed meridian signal |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26` |
| Depends on | [N-481](circular-fixed-width.md), [N-483](circular-section-current.md) |
| Dependency requirement | The sharp charge balance, angular detectors, corrected torus charts and planar kinetic limits |
| Produces | A common sharp cut for a finite family, a positive-measure lower bound on meridians and a local absolute upper bound at each positive width |
| Difficulty | Research. Signed transfer can conceal large opposing currents. The kinetic trace on a specified null section requires additional estimates. |
| Status | Verified in Lean with three different orders of choices |
| Lean evidence | [Typical.common](../../PlasmaLean/Design/CircularMovingGraphRelSurveyCommon.lean), [device_mean_meridian](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorMeridian.lean), [Growing.local_passage](../../PlasmaLean/Design/CircularMovingGraphRelColumnarLocal.lean) |
| Audit evidence | Circular and full declaration checks at [3ba7041f](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3ba7041f), covering 55,303 and 119,884 project declarations respectively. |
| Last updated | 2026-12-29 |

## A common offset for finitely many runs

Let $c$ denote the numerical speed of light in SI units and $I$ the linked current. Use the device and tolerance $\eta$ from the sharp section theorem. The offset $z$ ranges over $(-c,c)$ metres. For a finite family of $n$ permitted experiments, the set of offsets where at least one experiment spends at least $Q>0$ coulombs in absolute current satisfies
$$
 Q\,|\text{exceptional offsets}|
   \le (2c)\,n\,\frac59\,\eta |I|.
$$
This follows by integrating first in the offset and then applying the elementary measure bound to the sum. Thus if $Q>5n\eta |I|/9$, [one offset](../../PlasmaLean/Design/CircularMovingGraphRelSurveyCommon.lean) works simultaneously for all $n$ experiments. It can be chosen in any specified measurable subset longer than the exceptional length bound. Both the canonical trace and the direct kinetic section there have time integral of absolute current below $Q$. In particular this controls the integral against any measurable time modulation of magnitude at most one. The offset can depend on the experiments.

## A nonzero signal on sharp half-planes

Let $I_i\ne0$ be one signed winding current. For the half-plane at toroidal angle $\theta$ let $j_\theta(t)$ be the projected kinetic current, integrated first in height and then in cylindrical radius. The [angular identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorMeridian.lean) uses the physical current density and gives
$$
  \int_0^H \frac{I_{\rm mean}(t)}{I_i}\,dt
   =\frac{1}{2\pi}\int_{-\pi}^{\pi}
       \frac{1}{I_i}\int_0^H j_\theta(t)\,dt\,d\theta .
$$
The left side uses a compact detector equal to $d\phi/(2\pi)$ throughout the body and the required collar. It carries the displacement identity. The right side uses the ordinary conduction current on the half-planes.

The leading contribution of the removed gradient cancels for the full angular mean. The normal response with fixed field data is the same along a face to the required order. Its coefficient integrates to zero on that closed face. The [uncorrected mean](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorRaw.lean) therefore has the same leading term as the corrected one. For each sufficiently short $H>0$, take the launch tolerance sufficiently small and dilation sufficiently large. The [sharp conclusion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorSharp.lean) gives a set of angles of positive measure on which the ratio inside the angular integral has the predicted sign and magnitude greater than $b_i H^3$, with $b_i>0$. The angles can depend on the run and on $H$. This argument uses the whole circle and leaves the gradient term in a general aperture unresolved.

## Prescribing a local patch

Use model coordinates $x$ with physical position $cx$. Fix a point $p$ on either corrected interface, a tangent vector $v$ there with $v_1=1$ and $\|v\|\le K$, and a strict prefix $0<T<10$. A [short secant projected onto the tangent plane](../../PlasmaLean/Design/CircularMovingGraphRelTangentAdmits.lean) supplies a uniform $K$ on the central meridian. Consider
$$
  U(R,z,h)=\{x:\|x\|\le R,\quad |x_1-z|\le h\}.
$$
Write $A(t,x)$ for the carrier count in elementary charge units, with both helium populations counted twice. The [local stock estimate](../../PlasmaLean/Design/CircularMovingGraphRelTangentBall.lean) bounds its integral over any ball of radius $S$ by $C(S)$, independent of the phase ceiling and magnetic amplitude. It tests the carrier conservation law against the slowly varying translated weight $(1+\|x/40\|^2)^{-2}$.

Along a prepared sequence with $\Lambda\to\infty$ and launch tolerance tending to zero, the integrated inventory on each compact patch centred at $\Lambda p$ [converges to a planar column](../../PlasmaLean/Design/CircularMovingGraphRelColumnarFlattened.lean). Translating by $sv$ for $s\in[0,1]$ preserves the column. Each point in the ball of radius $R+K$ can lie in the translated patch for at most $2h$ units of $s$. Fubini and the stock estimate therefore give
$$
 \lim_{\Lambda\to\infty}
 \int_0^T\int_{U(R,z,h)} A(t,x+\Lambda p)\,dx\,dt
 \le 2h\cdot 10 C(R+K).
$$
[The current bound](../../PlasmaLean/Design/CircularMovingGraphRelColumnarLocal.lean) follows by multiplying by the SI conversion factor $10^{20} e c$ with $e$ the elementary charge, and allowing an arbitrarily small error in the inventory. The displayed spatial integral uses model volume. To obtain physical volume one must multiply by $c^3$.

One may choose any fixed positive $h$ after the kinetic parameters. The dilation threshold can depend on $h$.

## Comparing two widths

For expanding sequences of smoothed solutions, a [kinetic test](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxAction.lean) compares the average $F_b$ of absolute normal current over a strip of half-width $b$ to the carrier inventory average $M_h$ over a larger patch of half-width $h$. These are both integrated in time and use the kinetic normalization. The [result](../../PlasmaLean/Design/CircularMovingGraphRelTangentFluxExpanding.lean) for $0<b\le h\le1$ is
$$
 F_b\le 2|e_{\rm model}|M_h+C_\tau\sqrt h+\tau .
$$
For each $\tau>0$ the constant is uniform in both widths, the patch centre and offset, eventually along the sequence. The comparison uses a smooth approximation to the sign of normal velocity, flat near zero momentum, and a primitive of the difference between two spatial kernels. The derivative in the transport direction generates the measured currents. The remaining terms are supported in the enlarged strip. Local field energy bounds then give the square root.

[N-491](circular-prescribed-current.md) passes to the measured run and covers the whole slab. It controls the absolute charge on each fixed sharp section, together with instantaneous bounds on compact ranges of positive detector widths.
