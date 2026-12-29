# Momentum and angular scattering on individual particle histories

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-501` |
| Title | Momentum and angular scattering on individual particle histories |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-496](circular-continuous-process.md) |
| Dependency requirement | Continuous histories with the SI occupation and generator identities |
| Produces | Relativistic transport, signed work and the conditional covariance of angular noise |
| Difficulty | Research. The inverse-cube coefficient is singular at low momentum, and a weak first moment alone cannot determine the increments. |
| Status | Lean proves the martingale formulation for each of the four observed species. No Brownian representation is assumed. |
| Lean evidence | [Record.kinetic_lorentz](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathLorentz.lean), [Record.kinetic_controlled](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathControlRecord.lean), [Record.kinetic_covariance](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovRecord.lean), [Record.kinetic_angular_system](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSdeRecord.lean) |
| Audit evidence | Circular and full checks at [07a35bb8](https://github.com/siddhartha-gadgil/PlasmaLean/tree/07a35bb8) covering 60,052 circular and 124,633 total project declarations. |
| Last updated | 2026-12-29 |

## The deterministic part of a trajectory

Take one of the four observed species in the SI process of [N-496](circular-continuous-process.md). Write $X$ and $P$ for the position and momentum of a particle between its birth and removal. The endpoints are clipped to the ten-second pulse. Write $v(P)$ for the relativistic velocity, $F$ for the Lorentz force in the model's momentum units, $F_E$ for its electric part and $\nu$ for the angular diffusion frequency.

Almost every path has $\dot X=v(P)$ and satisfies the signed electric-work identity. The [momentum magnitude](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathMagnitude.lean) is absolutely continuous, with almost-everywhere derivative

$$
 \frac{d}{dt}|P|=\langle e(P),F_E\rangle,\qquad
 e(P)=P/|P|\quad(P\ne 0),\qquad e(0)=0.
$$

This follows from [smooth radial tests](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathRadialLimit.lean) with uniformly bounded gradients. They carry no angular noise. The magnetic force does no radial work. An [electric field bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingPathElectric.lean) that holds almost everywhere in space at each time gives pathwise bounds by the occupation identity. With zero scattering the full vector momentum is absolutely continuous and $\dot P=F$ almost everywhere.

## The random part

For all nonnegative scattering parameters, [the coordinate equations](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSdeLaw.lean) give, simultaneously for all ordered times $s,t$,

$$
 P_t-P_s=\int_{(s,t]\cap I_{\rm life}}(F-2\nu P)\,du+M_t-M_s.
$$

Outside the lifetime, momentum is evaluated at the nearer endpoint. The three components of $M$ are continuous square-integrable martingales. For every event $A$ available at $s$ the identity on the finite particle measure $\mathbb P$ is

$$
 \int_A (M_t-M_s)_j (M_t-M_s)_k\,d\mathbb P
 =\int_A\int_{(s,t]\cap I_{\rm life}} a_{jk}\,du\,d\mathbb P,\qquad
 a=2\nu (|P|^2 I-PP^{\mathsf T}).
$$

The [three columns](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingSdeTensor.lean) $\sqrt{2\nu}(e_\ell\times P)$ are perpendicular to momentum and give a square root of $a$ in the sense $\sigma\sigma^{\mathsf T}=a$. The trace is $4\nu |P|^2$. This agrees with the radial calculation since $2P\cdot(-2\nu P)+\operatorname{tr}a=0$.

## How the conditional identity is obtained

The generator martingale gives the conditional mean. The harder step identifies the second moment with only integrable drift along the occupied paths. A [bounded penalty](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovPenalty.lean) supplies one bound by rescaling and Fatou's lemma. For the reverse direction use

$$
  (\Delta u-\Delta A)^2\ge (\Delta u)^2-2\Delta u\,\Delta A
$$

for the test increment and its accumulated drift. The [right-endpoint approximation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovAnchor.lean) controls this cross term. Uniform integrability and polarization then give the [product martingales and event identities](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTreeCouplingCovLaw.lean) for the admissible tests. Choosing the momentum coordinates yields the formula above.

The covariance identity and explicit columns do not by themselves construct a driving Brownian motion. The measured motion still uses the gated source and angular collision model.

[N-505](circular-stochastic-integral.md) realizes the kinetic tests as stochastic integrals against the momentum martingales and recovers those martingales from normalized angular noise.
