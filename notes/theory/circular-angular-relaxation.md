# Signed meridional current from angular relaxation

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-519` |
| Title | Signed meridional current from angular relaxation |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-501](circular-angular-motion.md), [N-502](circular-common-aperture.md) |
| Dependency requirement | A reference device and its standard unperturbed launch, with six free angular diffusion amplitudes |
| Produces | A signed current reading below any prescribed fraction of the nonzero winding current at every time from launch to ten seconds |
| Difficulty | Research. The diffusion rate degenerates at high momentum and is singular at rest. Its amplitude must be chosen before the pulse solution. |
| Status | Lean verifies the theorem for smooth normalized profiles. Ordinary scattering rates and unsigned or single-plane readings remain open for this approach. |
| Lean evidence | [Local energy](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCollarTrials.lean), [signed current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxSigned.lean), [relative bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxRelative.lean), [device theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxDevice.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## What would a meter read?

Fix any device in the construction. Choose a burn parameter in the specified interval, the associated pair of homogeneous launch populations and a positive permittivity. For all sufficiently small relative half-widths $h>0$ choose a nonnegative smooth function $g$ supported in $[-h,h]$, of integral one. Such a profile exists at each width. At physical length $D=c_{\rm light}\Lambda$ the reading in amperes is
$$
 I_g(t)=\int_{\mathbb R} \frac{g(s/D)}{D}\,I_{\rm plane}(t,s)\,ds,
$$
where the plane measurement uses the positive radial half of the meridional section. The winding current $I_{\rm link}$ is its fixed signed reference. The outer pressure jump forces nonzero exterior field on the sheet. The period bound there proves $|I_{\rm link}|/\Lambda>0$ without any prior lower bound on the shell field.

For every $\delta>0$ there are six positive thresholds on the angular diffusivities. At any fixed coefficients above these thresholds, for every draw, lower size bound and set of positive error allowances, the [measured ten-second experiment](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxMeasured.lean) can be chosen so that
$$
 |I_g(t)|<\delta\,|I_{\rm link}|\qquad(0\le t\le 10).
$$
The same observation has an exact integrated balance with the displacement flux and the corresponding derivative almost everywhere. Absolute values inside the plane average would be stronger. The rates may depend on the profile, target, launch and device. The proof does not price them at measured collisionality.

## A localized energy bound before choosing rates

A global volume estimate of order $\Lambda^3$ loses a power of length. All nonzero current lies within fixed physical distance of the initial sheets. Compare the full particle and Maxwell energies, omitting the static coil field, to a reference run at zero angular diffusion. The launches have matching energy. Outside a slightly larger collar the two runs agree in the needed energy densities. Their source differences cost at most a constant times the collar volume. The reference energy on that collar is bounded by the calibrated support and density.

Subtracting the two balances gives a [local bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialCollarTrials.lean) $K\Lambda^2$ on the energy throughout the pulse. The constant precedes the six coefficients, momentum cutoff and sensor fields. A [smoothed indicator](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxSmoothing.lean) with a uniform gradient lets us test the weak equation on the collar. The torus stays away from the axis, so the discontinuous choice of radial half-plane also has a smooth extension where the test matters.

## A finite family of angular tests

The degree-one angular harmonic has eigenvalue $-2$ for the spherical Laplacian. For background see the nonrelativistic collision operator in [Mijin and coauthors, equation 25](https://scientific-publications.ukaea.uk/wp-content/uploads/MIJIN_2020_PLASMA_PHYS-_CONTROL-_FUSION_62_095004.PDF#page=5). Here we use relativistic momentum $p$, $r=\|p\|$, and velocity $V(p)$. The rate is $\alpha/r^3$. On $a<r<2R$ put
$$
 q(r)=1-a^3/r^3,\qquad H_n(p)=G(r)q(r)^n\,\langle V(p),E\rangle ,
$$
where $E$ is a fixed direction and the smooth gate is one on $[2a,R]$ and vanishes off the larger annulus. Extend by zero. Then $0\le q\le \rho=1-a^3/(2R)^3<1$ on the support. The [exact difference identity](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxAngular.lean) is
$$
 \frac{\alpha}{r^3}\Delta_{\mathbb S^2}H_n
    =-\kappa(H_n-H_{n+1}),\qquad \kappa=2\alpha/a^3.
$$
This also holds at the origin by the support condition. Multiplying by the spatial test and integrating gives continuous moments $F_n$ with an integral balance. The launch is radial, so all $F_n(0)=0$. The energy bound gives $|F_n|\le A\rho^n\Lambda^2$. The transport, field and source terms in the $n$-th balance together have magnitude at most $C_n\Lambda^2$, independently of the diffusivities.

The damping comparison iterated backwards from $n$ gives
$$
 \sup_t |F_0(t)|\le \Lambda^2\left(A\rho^n+\kappa^{-1}\sum_{j<n} C_j\right).
$$
The constants need no summability. Choose the two tails first. The ratio of speed to energy tends to zero at rest and at infinity, so [the discarded moment](../../PlasmaLean/Design/CircularMovingGraphRelSpatialRelaxTails.lean) can be made arbitrarily small relative to the local energy. Next take $n$ large and finally choose each scattering coefficient large enough for the finite sum. Summing the six signed estimates and converting the profile to SI units yields the stated relative bound.
