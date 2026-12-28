# Instantaneous current at arbitrarily fine resolution

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-492` |
| Title | Instantaneous current at arbitrarily fine resolution |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26` |
| Depends on | [N-491](circular-prescribed-current.md) |
| Dependency requirement | Prescribed sharp transfers, the uniform bounds at fixed width and the positive angular diffusion comparison |
| Produces | One bound on the canonical sharp current, all interval transfers per unit time and all positive central half-widths up to one in model coordinates |
| Difficulty | Research. The width may tend to zero much faster than the length scale grows. |
| Status | Proved in Lean with six strictly positive angular coefficients. [N-495](circular-pointwise-current.md) supplies a continuous kinetic reading at every positive time. |
| Lean evidence | [Heat.narrow](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatNarrow.lean), [Growing.thin_snapshots](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatRuns.lean), [ten_second_peak](../../PlasmaLean/Design/CircularMovingGraphRelResolutionsDevice.lean) |
| Audit evidence | Circular and full checks at [531c0da9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/531c0da9) covering 57,243 circular and 121,824 total project declarations. |
| Last updated | 2026-12-29 |

## The reading and the bound

At fixed offset $z$, the [electric displacement flux](../../PlasmaLean/Design/CircularMovingGraphRelPlaneFlux.lean) $\Phi_z(t)$ through a prescribed meridional surface determines the transferred charge $\Phi_z(t)-\Phi_z(u)$ from time $t$ to $u$. For the canonical sharp reading put $J_z(t)=-\Phi'_z(t)$, with the derivative set to zero when it does not exist in the defining convention. Let $I_*$ be the linked winding current in amperes.

Fix any fraction $\eta>0$. At a sufficiently large magnetic amplitude, after choosing a preparation with positive angular scattering, there are a common launch tolerance and minimum dilation. For each eligible measured pulse above that scale there is a number $I$ with $0\le I<\eta |I_*|$. At every offset $|z|<c$ in SI coordinates and every pair $0\le t\le u\le 10$,
$$
 |J_z(t)|\le I,\qquad |\Phi_z(t)-\Phi_z(u)|\le I(u-t).
$$
The second inequality applies without any differentiability convention. The transfer also agrees with the time integral of the canonical current. For each prescribed time the [kinetic reading](../../PlasmaLean/Design/CircularMovingGraphRelPeaksBudget.lean) is bounded by $I$ at almost every offset. [N-495](circular-pointwise-current.md) identifies a common continuous representative at positive times. The [all-width estimate](../../PlasmaLean/Design/CircularMovingGraphRelPeaksAll.lean) on the current averaged over a slab bounds the integral of the absolute transverse current density before cancellation.

The launch and dilation bounds work at once for every time including the endpoints and every positive model half-width up to one. In [N-491](circular-prescribed-current.md) the minimum width entered those bounds. That result continues to apply with nonnegative scattering, including zero.

## Why a narrow spike would affect a wider detector

Fix a translation of the measuring patch and an observation time $T$. For one species write $F_b(z)$ for a masked Gaussian measurement centered at transverse coordinate $z$ with terminal width $b$. The normalization of the Gaussian factor is proportional to $b^{-1}$. Within distance $b$ of the center the Gaussian factor is at least $e^{-1/4}/b$. One spatial mask covers the patch of radius $R$ and vanishes beyond radius $R+1$.

A [momentum cutoff](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatOmit.lean) avoids the set $p_0=0$. This plane has zero volume. Dominated convergence on the momentum support makes the total error in the stock over the patch at most $b$ per species. This uses the phase density ceiling. The aperture can be very small, and none of the later thresholds need to be uniform in it.

The [backward comparison](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatDuhamel.lean) tests the actual nonlinear run with a transported Gaussian. The angular second derivative of the phase cancels the principal term from differentiating its spread. The remaining terms cost at most $C\sqrt{s}$ over a backward time lag $s\le 1$, uniformly in $b$. Choose $s>0$ so this is at most $1/4$.

* If $T\le s$, compare with the [launch majorant](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatLaunch.lean). The initial momentum envelope is integrable, independent of position and has bounded integral. Its spatial pairing with the Gaussian costs the area of the projected support times a fixed Gaussian mass.
* If $T>s$, go back exactly $s$. Positive scattering gives a lower bound on the delayed Gaussian spread on the gate. The [shift estimate](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatLagShift.lean) bounds the change of this delayed reading by $B|z-w|$, uniformly in $b$. Set $h=1/(2(B+1))$. Transfer both readings to the terminal time, paying at most $1/4$ twice. Including the species weight, $F_b(z)\le F_b(w)+2$ for $|z-w|\le h$.

The [alternative](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatControl.lean) holds with a common $h$ after taking a minimum over the six species. In the second case average $w$ over the interval of length $h$ about $z$. The part of the integral inside the patch of half-width $h$ is bounded by its carrier stock times the Gaussian mass. Outside, Gaussian leakage tends to zero as $b$ tends to zero with $h$ fixed. The [averaged comparison](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatAverage.lean) gives a bound independent of $b$ on the normalized reading.

Consequently if the stock in the larger patch at half-width $h$ is at most $hH$, the stock in the smaller patch is at most $b\,C(R,H)$ for every sufficiently small $b>0$. The [coefficient](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatBudget.lean) is independent of the acceleration bound, scattering strength and upper momentum radius. These enter the auxiliary widths. This distinction lets us choose a field strength before the kinetic parameters.

## From one patch to the winding

[Uniform thinning](../../PlasmaLean/Design/CircularMovingGraphRelMeridianSharpHeatRuns.lean) applies after a common scale threshold to all centers, times and offsets. The broader bound at a fixed center on either pressure face follows from [the fixed-width theorem](../../PlasmaLean/Design/CircularMovingGraphRelSnapshotsUniform.lean). Its constant depends on radius and transversality. This proves the [shrinking-width hypothesis](../../PlasmaLean/Design/CircularMovingGraphRelResolutionsDevice.lean) for any sequence of widths tending to zero. The covering and compactness argument in [N-491](circular-prescribed-current.md) now yields the global bound. The size comparison is with the linked current. It leaves open the absolute size of that current and of local current densities on a practical machine.

A second method controls work along timelike curves. A [translated curve estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakIntegrated.lean) separates the free electric field and a smoothed past-cone discrepancy from the work along a neighboring curve. [Local strong limits](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityPeakResolved.lean) under the stated phase and field hypotheses allow a nearby curve to be selected by averaging. This method still needs bounds for the free field and verification of its limit hypotheses. The Gaussian proof of the peak estimate is independent of these inputs.
