# Transport, perturbations and section currents on the ten-second pulse

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-476` |
| Title | Transport, perturbations and section currents on the ten-second pulse |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-475](circular-ten-second-device.md) |
| Dependency requirement | A measured SI pulse with the two marked tori, exact protected core, pressure interfaces and a fixed winding |
| Produces | Common operating records, gross and net transport bounds, a counterexample at small scales and separated currents |
| Difficulty | Research. These are traces and comparisons of weak solutions, with a different order of quantifiers for each measurement. |
| Status | Verified in Lean for the laws and quantifiers below. Physical interpretations and extensions are identified separately. |
| Lean evidence | Default library, [ten_second_conduction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionScenarios.lean), [ten_second_round_scenarios](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundScenarios.lean) |
| Audit evidence | Circular and full declaration checks at [13cce11a](https://github.com/siddhartha-gadgil/PlasmaLean/tree/13cce11a), covering 48,114 and 112,695 project declarations respectively. |
| Last updated | 2026-12-29 |

The added results on survival, regional stability and the nonlinear planar limit passed both audits at [dae02717](https://github.com/siddhartha-gadgil/PlasmaLean/tree/dae02717). [N-478](circular-grey-radiation.md) treats the energy exported by a photon field.

## What is measured

A particle that leaves a cell and comes back once contributes zero to its net export, two to its gross crossing count and one to its count of first exits. The question for C2 is which of these quantities is small over the ten seconds of [N-475](circular-ten-second-device.md). The answer depends on the cell.

All mathematical assertions through the current estimates below are **compiled Lean results**. Names of device theorems are relative to `GraphMetric`. The [research record](../reasoning/2026-12-21-stellarator-existence/) gives the wider problem. These extensions use the same reaction, inverse-cube scattering, controller and wall assumptions as N-475. Let $D=c_{\rm light}\Lambda$ be the physical length multiplier.

| Test | Where the estimate holds | Meaning |
| --- | --- | --- |
| [Signed transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialNetScenarios.lean) | Every positive label of the nested observation plan and every pair of times | The absolute value of net export can be made arbitrarily small for D, T and electrons, relative to each initial count. Laboratory kinetic energy is measured in joules per initial electron. |
| [Gross transport](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossScenarios.lean) | Both marked magnetic tori, every measurable subset of times | The absolute value is taken before integrating individual normal velocities. The full-interval fractions are constants divided by $D$. |
| [First-exit exposure](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossExposure.lean) | Each marked cell, including subsequent homogeneous cohorts | Only particles starting within ten light-seconds of the boundary can get out. Exposure is bounded in the measured solution. A [pathwise consequence](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossPath.lean) holds for every causal history measure with the stated starting-count domination. Its existence is a separate problem. |
| [Measured spherical cuts](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundRecord.lean) | A continuum of labels inserted inside the smaller marked cell | The same gross estimates hold uniformly on each band of reference radii $a\le h\le w$ with $a>0$. These are diagnostic cuts. The two magnetic tori remain in the plan. |

### Why the gross bound is well defined

At each time the measured phase agrees almost everywhere throughout an **open** neighbourhood of the marked tori with the homogeneous zone law. Two such laws must agree, since the neighbourhoods overlap on positive volume. This [trace argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRegular.lean) avoids sampling a weak solution on a null set. For a chart $X$ with angular variables $(u,v)$, a test $w$ and momentum measure $\mu_{i,t}$, [the measured amount](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossSurface.lean) is

$$
 \int\!\!\int_{\rm chart}\int_J\int |w(p)|\,
 \left|v_i(p)\mathbin{\cdot}(\partial_u X\times\partial_v X)\right|
 \,d\mu_{i,t}(p)\,dt\,du\,dv .
$$

Take $w=1$ for particle counts. For laboratory heat, use each charged species' kinetic energy and sum the four contributions. The area factor scales as $D^2$ and the [initial inventory](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossInventory.lean) as $D^3$. Their [ratio](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRatio.lean) scales as $1/D$ with constants independent of the sensors or angular perturbation. A [common area-to-volume bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossChartFamily.lean) suffices for a family of admissible charts. For balls of physical radius $R$, the [exposure fraction](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossRoundExposure.lean) is at most $3c_{\rm light}(10\,{\rm s})/R$. This gives the sufficient scale $\Lambda\ge 30/(fa)$ for an exposure allowance $f>0$ on the entire reference band, with time measured in seconds.

### A failed uniform bound

At fixed device size, consider the small balls on the very same plan. Their [labels](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyLabels.lean) tend to zero with the enclosed volume. The launch densities are positive on some momentum patches with nonzero normal speed, giving a strictly positive integrated crossing coefficient. For each of D, T and electrons the numerator scales as $R^2$ and the denominator as $R^3$. Given any proposed bound, **every sufficiently small positive radius violates it**. This also occurs for [small regular toroidal copies](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossTinyDevice.lean). The argument permits repeated crossings. It implies no comparable divergence of the number of distinct particles escaping.

## What persists under perturbation

The [allowed weight](../../PlasmaLean/Design/CircularMovingGraphRelPerturbProfile.lean) is measurable, bounded pointwise and odd in each of the three momentum coordinates separately. One example is a small spatially modulated multiple of $p_1p_2p_3/|p|^3$, set to zero at the origin. Reflection symmetry preserves the launch number, current, energy and stress moments. For the [operating conclusion](../../PlasmaLean/Design/CircularMovingGraphRelPerturbMeasured.lean) the changes are confined to collars of width one light-second. The kinetic continuation result [allows more general spatial support](../../PlasmaLean/Design/CircularMovingGraphRelPerturbDevice.lean).

For each finite list of reaction parameters in $[52000,52002]$ and nonnegative scattering coefficients, one can choose a common positive perturbation tolerance and one physical size. For each setting an observer handles every permitted perturbation. The [combined statement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionRecorded.lean) uses the same realization for the operating record, transport and current estimates. These claims concern the constructed approximation class. They do not assume uniqueness of all weak solutions.

Two realizations on the same zones at the same scale agree outside the moving collars. The total count agrees exactly. The six-species spatial integral of the momentum $L^1$ difference, divided by that total count, is bounded by $U/D$ [uniformly over time](../../PlasmaLean/Design/CircularMovingGraphRelPopulationUniform.lean). This smallness comes from geometry and permits large pointwise differences.

A local check makes the limitation precise. The uncentred charged momentum trace has a [positive threshold for change](../../PlasmaLean/Design/CircularMovingGraphRelStressObstructionAe.lean) depending on the run. At almost every time, for **every** radius $h>0$, each ball of radius $h$ centred on the outer pressure boundary contains a set on which the scalar change exceeds the threshold. Its volume has a common positive lower bound for that time and radius across all centres. This result is compatible with a small volume-normalized global error.

### From inventory bounds to paths

**Compiled Lean extensions.** For a regular domain $V$ strictly inside the wall, set $V_t=\{x\in V:\mathrm{dist}(x,V^c)>c_{\rm light}(b-t)\}$. The [survival bound](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossConeRecord.lean) gives
$$
 \int_{V_a}\rho(a)+\int_a^b\int_{V_s} S(s)\,ds\ \le\ \int_V\rho(b).
$$
The source is signed and can include electric work in the energy case. The argument uses the static weak balance, including in transition layers. For a closed observation window [the joint clock measure](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockMonotone.lean) adjoins past removals and future births at their frozen event times. A [compact representation argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialGrossClockChain.lean) gives all one-time laws on one space of causally ordered paths. A path law for the microscopic scattering process would require additional information beyond these marginals.

[N-479](circular-neutral-paths.md) now gives positive lifetimes almost surely, measurable exit events and exact agreement with the measured vector currents on Borel spacetime regions.

### Relative perturbations in both pressure regions

[Neutral continuation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityDevice.lean) allows small, measurable, pointwise relative changes throughout the occupied plasma with zero local charge density and fixed initial field. Initially vacant phase cells remain vacant. On unit balls in light-second coordinates whose centres are farther than thirteen light-seconds from both pressure sheets, [the regional estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialStabilityRegional.lean) bounds the squared $L^2$ field error from launch and squared $L^2$ distribution error from the homogeneous reference by $K\delta^2$ for relative amplitude $\delta$. It holds at every time for fields and at almost every time for each species. The constants and permitted radius are fixed before the dilation. This concerns the constructed class of weak solutions. [N-479](circular-neutral-paths.md) extends the error estimates through both layers in a volume average, recovers all time traces and proves a measured gain bound. An equal initial isotope split is no longer automatic.

## Which current is controlled

Maxwell circulation includes displacement current. The [relative estimate](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionFraction.lean) uses the absolute value of the particle current through a meridional section and a nonzero linked winding current $I$. For any requested ratio $\eta>0$ and fixed permittivity, a suitable winding gives a band average below $\eta|I|$ at each time. One section also has pulse-averaged absolute current below this bound. The [mean displacement charge](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionDisplacement.lean) has Lipschitz constant $\eta|I|$. On the selected section its absolutely continuous representative has increments smaller than $10\,{\rm s}\,\eta|I|$ on the pulse. Actual readings agree with this representative on a prescribed countable schedule. This leaves the instantaneous particle current on individual sections open.

Enlargement alone cancels out of the launch ratio. On a family with covering constant $\kappa$, [Shape.launch_requirement](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticRequirement.lean) locates a single outer point $q$ such that for every inner meridian $\phi$,
$$
 B_{\rm unit} I_{\rm inner}(\phi)
 < \eta\,C(\kappa)\,\lVert B(0,D X_{\rm out}(q))\rVert .
$$
Here $I_{\rm inner}$ is the absolute [inner sheet current in reference units](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticNecessary.lean). Holding that current away from zero with bounded geometry forces a large outer field as $\eta$ decreases. The transfer to a pointwise interior estimate in `Shape.core_requirement` additionally uses a normalized outer field bound.

On a [subfamily with close pressure faces](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticJoint.lean), the pressure jump gives a [different comparison](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticTransfer.lean) on a protected open ball. Every outer launch value of $|B|^2$ is less than the interior value at any pulse time plus a fixed pressure correction and an allowance chosen before $\eta$. Thus a fixed interior field ceiling forces the reference inner current to be $O(\eta)$ even without a bound on the normalized outer trace. We have no uniform lower bound on the inner current.

[N-477](circular-cyclotron-startup.md) studies the independent radiation consequence of the sufficient field choice.

### An auxiliary calculation

With the six launch distributions, free streaming and the source-free planar Maxwell fan, [PlanarResponse.remaining](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarPeriods.lean) gives a nonzero first impulse $t^2 M_{\rm core} I_{\rm shell}/4$ if the two signed intermediate periods agree and are nonzero and the two remaining periods vanish. The weight $M_{\rm core}$ is a positive inverse-energy moment with squared charge weights. This is a **compiled theorem about the auxiliary problem**. [The corrected periods](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarLaunch.lean) now give those cancellations. For a pair of nonlinear planar columns the [strong limit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarLimit.lean) controls the integrated phase discrepancy from free streaming by $o(t^2)$. The [Lorentz contribution](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarCut.lean), divided by $t^2$, has a right limit at each point of the cut. The integral of these limits recovers the same coefficient and is nonzero. This order of operations avoids an exchange of integration and the limit. [The full planar current](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarSelected.lean) is nonzero at a selected poloidal coordinate at almost every sufficiently small positive time. The [angular integral](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarMeridian.lean) has a nonzero quadratic leading term assuming a jointly measurable choice of the capped currents. For expanding stopped solutions, [local measurements](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarProbeLimit.lean) at each fixed point of either curved face converge in time $L^1$ to the corresponding planar probe on intervals shorter than the common stopping bound. [N-481](circular-fixed-width.md) establishes the integrated lower bound for localized measurements on the actual three-dimensional runs. It also controls a global angular probe and a detector of fixed physical width at every time.

## Scope

The signed and gross tests, exit exposure and current estimates answer different parts of C1 and C2. An application to a device with a prescribed upper field, maximum size or minimum volume beta must check that those constraints permit the required amplitude and dilation. General nonlinear stability, microscopic histories realizing the collision terms and a finite hardware cooling scheme remain open.
