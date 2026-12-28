# What a zero-width section measures

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-483` |
| Title | What a zero-width section measures |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26` |
| Depends on | [N-476](circular-measured-transport.md), [N-481](circular-fixed-width.md) |
| Dependency requirement | The spatial current and displacement laws, charge continuity, compact support, radial bulk and the corrected polar charts |
| Produces | Absolute estimates at a fixed width in every direction, an instantaneous current on each central plane, small signed transfer and finite time response, and a nonzero localized signal |
| Difficulty | Research. The volume estimates alone do not control a specified null section. |
| Status | Verified in Lean for the original measured runs, with a separate cutoff condition for the unfiltered peak |
| Lean evidence | [ten_second_fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean), [sharp_sections](../../PlasmaLean/Design/CircularMovingGraphRelPlaneReading.lean), [currents](../../PlasmaLean/Design/CircularMovingGraphRelSectionThreshold.lean), [responses](../../PlasmaLean/Design/CircularMovingGraphRelTemporalDevice.lean), [device_sector_meridian](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorDevice.lean) |
| Audit evidence | Circular and full declaration checks at [8fbdf11d](https://github.com/siddhartha-gadgil/PlasmaLean/tree/8fbdf11d), covering 53,835 and 118,416 project declarations respectively. |
| Last updated | 2026-12-29 |

## Three readings with different units

Write $I$ for the linked winding current in amperes, $D=c\Lambda$ for the physical length in metres and $c$ for the numerical light speed in SI units. Let $J$ be the kinetic current density. We compare three operations.

1. At each time average $\|J\|$ across a slab of prescribed positive width. The result after integration over the other two coordinates is in amperes.
2. Fix a half-plane, integrate the signed transverse current over any time interval and take the spatial width to zero. The answer is in coulombs.
3. On that very plane use a specified temporal response. For a normalized time average the output is again in amperes.

The first and third readings can be made small relative to $|I|$. The charge budget in the second case can be any prescribed positive number of seconds times $|I|$. The same device works for every allowed interval and offset. A sufficient estimate for an instantaneous peak involves an extra kinetic parameter.

## Centering all the slabs

Define $s_\phi(z)=z_1\cos\phi-z_0\sin\phi$. Given $0<w\le20c$ and $\eta>0$, choose a large field amplitude and then any sufficiently large length. For every $0\le\phi\le\pi$, $w\le u\le20c$ and $0\le t\le10$, [the centered detector](../../PlasmaLean/Design/CircularMovingGraphRelAxialCentered.lean) satisfies
$$
  \frac1{2u}\int_{|s_\phi(z)|<u}\|J(t,z)\|\,dz < \eta |I|.
$$
The domain includes both halves of the slab. In [N-481](circular-fixed-width.md) the location could vary with the scale. Here it is prescribed by the axis.

The [polar covering](../../PlasmaLean/Design/CircularMovingGraphRelPolarCover.lean) keeps the actual azimuth in the parametrization of each corrected face. The radial coordinate stays above a fixed positive fraction of $D$. At a given azimuth $\phi$ all points of a face close to the plane must be near one of four parameter values, counting the ends of the angular chart. Discretize the other parameter with $O(D)$ points. Thus only $O(D)$ centers are needed for the part of the pressure collars near the detector. To allow points further away, the radius required in this cover grows linearly with $1+|s_\phi|$.

In light-second coordinates the [weight](../../PlasmaLean/Design/CircularMovingGraphRelAxialBeam.lean) is $(1+(s_\phi/40)^2)^{-2}$. Its gradient has norm at most one twentieth of the weight. The carrier continuity estimate from N-481 therefore applies. On the collars one can majorize the weight by a sum of translates of a fixed multiple of $(1+\|z\|^2)^{-2}$. This is integrable in three dimensions. Integrating the [majorant](../../PlasmaLean/Design/CircularMovingGraphRelAxialVolume.lean) costs $O(D)$ uniformly in direction. Division by $2u$ and the lower bound for $|I|$ yield a sufficient amplitude proportional to $1/(\eta w)$.

## Taking the width to zero

Fix the forward half-plane $z_0>0,\ z_1=s$ with $|s|<c$. A pointwise plane integral of a spatial equivalence class need not be intrinsic. Start instead with the SI electric displacement $F(t,s)$ integrated over this plane. At fixed $t$ it is initially defined for almost every $s$. Let $g_t(s)$ be the plane integral of the change in charge density since launch. On the larger band $(-2c,2c)$ the continuity and Maxwell identities with a common test imply [the weak Gauss law](../../PlasmaLean/Design/CircularMovingGraphRelPlaneOffset.lean)
$$
  \int f'(s) F(t,s)\,ds = -\int f(s) g_t(s)\,ds .
$$
The transition selecting the forward side can be placed away from the plasma. A primitive of $g_t$ differs from $F$ by a constant almost everywhere. Testing against derivatives of compactly supported functions proves the [constant assertion](../../PlasmaLean/Design/CircularMovingGraphRelPlaneConstant.lean) without choosing a good offset for each time.

The continuous representative $F_*(t,s)$ is the [limit of symmetric means](../../PlasmaLean/Design/CircularMovingGraphRelPlaneFlux.lean) at every $|s|<c$. It starts at zero. The actual signed current $i(v,s)$ on almost every plane then gives [the transfer](../../PlasmaLean/Design/CircularMovingGraphRelPlaneTransfer.lean)
$$
 \lim_{\epsilon\downarrow0}\frac{1}{2\epsilon}
   \int_{s-\epsilon}^{s+\epsilon}\int_a^b i(v,y)\,dv\,dy
 = F_*(a,s)-F_*(b,s)
$$
for every $0\le a\le b\le10$. To prescribe a charge limit $Q=\delta |I|$ use the centered bound with numerical tolerance $\delta/18$ at half-width $c$, where $\delta$ is in seconds. The integrated absolute value of $g_t$ on the band $(-c,c)$ is less than $4Q/18$ at each endpoint. Thus $F_*$ differs from its band average by at most this amount. The average changes by at most $10Q/18$ during ten seconds. Adding these three estimates gives a strict bound $Q$ on the absolute value of every signed transfer.

## Current and finite response

Project the covering centers onto the section. A sum of [two-dimensional integrable kernels](../../PlasmaLean/Design/CircularMovingGraphRelSectionArea.lean) of integral at most $C D$ bounds the indicator of the projected collars for all $|s|<c$. With the kinetic density ceiling $K$ this bounds $|i(t,s)|$ by $M=KCD$ at almost every offset for each time. Integrate first, average in a neighborhood of an arbitrary offset and pass to the limit. The function $t\mapsto F_*(t,s)$ is $M$-Lipschitz at **every** such offset. The [canonical current](../../PlasmaLean/Design/CircularMovingGraphRelSectionLaw.lean)
$$
  j_s(t)=-\partial_t F_*(t,s)
$$
therefore exists almost everywhere in time and integrates to every transfer. A countable dense set of times recovers the displacement simultaneously at all times for almost every plane. On those planes $j_s=i(\,\cdot\,,s)$ almost everywhere in time by [differentiation](../../PlasmaLean/Design/CircularMovingGraphRelSectionRecovery.lean).

For an absolutely continuous weight $w$ on $[a,b]$, integrate by parts using $F_*(t,s)-F_*(b,s)$. This gives
$$
 \left|\int_a^b w(v)j_s(v)\,dv\right|
 \le Q\left(|w(a)|+\int_a^b|w'(v)|\,dv\right).
$$
The bound uses the oscillation of the displacement. For a nonnegative increasing weight the parenthesis is exactly $w(b)$. Two [consequences](../../PlasmaLean/Design/CircularMovingGraphRelTemporalReadings.lean) hold uniformly over the pulse.

- The absolute value of the signed mean current on $[a,b]$ is less than $Q/(b-a)$ for $b>a$.
- A detector of response time $\tau>0$ turned on at any $a$ has output $y(a)=0$, $\tau y'=j_s-y$ almost everywhere and $|y(t)|\le Q/\tau$ throughout. The [solution](../../PlasmaLean/Design/CircularMovingGraphRelTemporalResponse.lean) is convolution with $\tau^{-1}\exp((v-t)/\tau)$ for $a\le v\le t$.

Consequently $\delta=\eta\tau$ controls every such detector of response time at least $\tau$ by $\eta |I|$. The raw peak is a different question. The [sufficient amplitude](../../PlasmaLean/Design/CircularMovingGraphRelSectionThreshold.lean) depends on $K$, which grows with the momentum cutoff. In the [existence proof](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteBurn.lean) that cutoff is itself chosen after field bounds. The two inequalities do not yet close.

## A nonzero signal near the pressure faces

A smooth localized volume test can detect a current even when the signed transfer is small. The [normal tubes](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarTubePair.lean) of the corrected tori give the full angular integral. A [weak meridional form](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarWeakDevice.lean) uses a correction by a gradient. The resulting integrated current, normalized by any nonzero winding current, has a signed, nonzero coefficient at order $T^3$ for short times. The same canonical runs also admit the sharp transfers [above](../../PlasmaLean/Design/CircularMovingGraphRelPlaneCommon.lean). The order of limits matters. Choose a sufficiently short time, then take the geometry sufficiently large and the tolerance sufficiently small.

The coefficient persists for a corrected probe in any fixed positive angular aperture, with the [same preparation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorDevice.lean). The size threshold may depend on the aperture. Removing the gradient adds a polarization term. The [exact difference](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorCost.lean) has a [quadratic upper bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorQuadratic.lean) up to an arbitrarily small error. This still does not justify a cubic lower bound for the uncorrected probe. A constant normal contribution [cancels on each complete pressure face](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorZero.lean). The normal column currents now [converge in time integral of absolute error](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSectorRealize.lean), giving a way to analyze the missing term.

For the full angular mean [N-488](circular-absolute-passage.md) now proves the cancellation at the required order, and obtains a signed lower bound on a positive measure of sharp meridians.
