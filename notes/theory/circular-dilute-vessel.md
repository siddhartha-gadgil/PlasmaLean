# How small can the fields be across the vessel?

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-527` |
| Title | How small can the fields be across the vessel? |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-524](circular-signed-intervals.md), [N-525](circular-dilute-equations.md), [N-526](circular-dilute-radiation.md) |
| Dependency requirement | Prescribed inverse-cube scattering coefficients above the selected thresholds, freely enlarging the geometry after choosing the tolerances |
| Produces | Uniform whole-vessel root-mean-square ceilings, pressure and weak-force estimates, two protected tori and a lower bound on each sheet current |
| Difficulty | Research. Volume concentrations and current cancellation. |
| Status | Lean verifies a common measured family with an arbitrarily small exceptional volume fraction and unbounded size. Control the peak fields and unsigned current in the disturbed layers. |
| Lean evidence | [`Dilute.controlled`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteControl.lean), [`Dilute.Whole.balance`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteBalance.lean), [`Device.dilute_scan`](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteScan.lean), [`Device.sheet_tradeoff`](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteLinked.lean), [`Dilute.sheet_floor`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteControl.lean) |
| Audit evidence | Circular and full audits at [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f27910) for 69,871 and 134,452 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## From the protected tube to the vessel

The [earlier budget](circular-dilute-radiation.md) permits any positive magnetic ceiling on a particular protected tube. Two separate choices give a wider result. First increase $a$ to bring the launch field below $B_{\max}/2$ everywhere, including the winding. Then increase $\Lambda$ to reduce the volume occupied by the disturbance. The pulse lasts $10a^2$ seconds and the physical length scale is $L=a^2 c_{\rm light}\Lambda$. The reference winding and the chosen pair of magnetic tori are common to these choices.

At each time $t$ in the full closed interval the root-mean-square magnetic and electric fields on the physical vessel are below their respective prescribed positive ceilings. A single fixed compact layer, of arbitrarily small prescribed relative volume, contains all changes. Outside it the magnetic field equals its launch value and the electric field is zero. The two protected embedded tori retain their irrational transforms of magnitude at least $1/3$. These statements use the specified Maxwell representative. Inside the layer a root-mean-square estimate allows large pointwise values.

## Weak force and pressure

For each pair of unit test directions, integrate the squared change in their component of the charged stress over all space. Division by $L^3$ gives a bound $Z/a^4$. The instantaneous force test pairs the flux with the gradient of a compactly supported $C^1$ scalar in the vessel. For gradients bounded by one and a unit force direction, the absolute value after division by $L^3$ is at most $F/a^2$. Both $Z$ and $F$ can be prescribed positive before enlarging the device. Exact balance across the vessel holds at release. Subsequently these bounds include the disturbed layers and the interior protected region retains exact balance.

## Signed amperes and the price of dilution

A sharp meridional interval of length at least $2Lh$ within the scan range gives a signed mean whose magnitude is below $\delta$ times the absolute linked current in the physical coil. The current integral between any two times equals a difference of displacement measurements. The estimate does not bound the unsigned sum of countercurrents.

In fact each launch sheet satisfies
$$
\Lambda k_d\le (B_{\max}/2)\,|I_{\rm sheet}|
$$
with the same positive geometry constant $k_d$ for every cut. The winding factor grows linearly in $a$ at fixed $\Lambda$. A small net current can therefore coexist with large opposing currents. This is a cost of this construction, with no universal impossibility claim.

**Follow-up, 29 December 2026.** [N-532](circular-common-winding.md), [N-534](circular-prompt-energies.md).
