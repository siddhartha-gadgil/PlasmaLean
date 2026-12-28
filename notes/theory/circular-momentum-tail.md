# A uniform momentum bound from the high part of the light cone

**Update of 28 December.** [N-475](circular-ten-second-device.md) proves the spatial measurement and gain conclusions on the same Maxwell solution. It supersedes the open status of this step below.

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-474` |
| Title | A uniform momentum bound from the high part of the light cone |
| Kind | method |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-471](circular-maxwell-continuation.md) §§2–9, [N-472](circular-relativistic-pulse.md) and [N-473](circular-two-point-variation.md) |
| Dependency requirement | The actual stepped winding, relativistic cell law, six nonnegative inverse-cube coefficients, physical planar references, local comparison and the fixed-cap retarded estimate |
| Produces | A full-duration weak pulse and two global energy identities on every sufficiently large dilation of the calibrated winding |
| Difficulty | Research. The retarded force is sampled on a null surface, the pressure steps radiate moving jumps and the angular rate can be singular at zero. |
| Status | Verified for the specified equation, coefficients and launch. For spatial operating measurements see [N-475](circular-ten-second-device.md). |
| Lean evidence | [`coil_full`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCoil.lean), [`CompleteBurn.inverse_cube`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean), [`CompleteRun`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteRun.lean), all in the default import graph |
| Audit evidence | `e63860a0`, Lean 4.37.0. Targeted build with warnings as errors and axiom check on 44,478 circular declarations. Full library axiom check on 109,059 declarations. |
| Last updated | 2026-12-28 |

## Purpose and scope

The field comparison in [N-471 §8](circular-maxwell-continuation.md) aims for convergence to a specific driven field. Continuation only uses an upper bound. A weaker conclusion avoids a second comparison through the two propagating discontinuities.

Choose a positive permeability parameter, tolerance and wall parameter. The same preparation and winding give the two homogeneous zones at each pressure parameter in $[52000,52002]$. For any such pair, charge parameter and six coefficients $\alpha_i\geq0$, use frequencies $\alpha_i/r^3$ on $r>0$. Fix the duration $T=10$. There are launch and source bounds such that **for every sufficiently large momentum cap $L$, then for every sufficiently large spatial dilation $\Lambda$**, there is a weak solution on $[0,T]$ for the original sources. Its momentum stays in the prescribed ball. It has a global energy balance for the evolved field and one including the stationary coil field. These use a continuous energy representative, identified with the moment almost everywhere in time.

## Dependencies

* [N-471](circular-maxwell-continuation.md) supplies the single-sheet geometry and the retarded formula. [N-472](circular-relativistic-pulse.md) fixes the relativistic launch and source, including charge balance. The proof uses the angular coefficients just specified.
* [N-473](circular-two-point-variation.md) supplies the idea of comparing two momenta in a common rotation frame. We only need the integrated translation bounds of an actual planar limit on bounded patches.

## Sources and prior work

See N-471 §§3–8 for the background on the retarded representation and the comparison problem. The new step below uses the positive high-momentum integral directly. The [formalization log](circular-formalization.md) records the successive Lean results and checks.

## Theory development

### What can survive in a translated box

Stop smooth approximations at a fixed large $L$. For a sequence of translated origins with dilation tending to infinity and smoothing radius tending to zero, pass to a subsequence. The origin sees one pressure sheet, a homogeneous region, or vacuum. The two sheets cannot both remain at bounded distance.

In the sheet case, take a planar weak reference with its own two radial exterior states. The momentum translation estimates come from testing the smoothed two-point difference on annuli. Common rotations preserve the radial coefficients. The entropy estimate bounds the remaining radial change, and the interface estimate includes the two moving jumps. Finite differences suffice here, so there is no need to choose a spatial slice of a measure-valued derivative. In a wedge, compare the weak kinetic equation and the two signed Maxwell equations. Charge conservation propagates the Gauss constraint from the neutral tangential launch. On common representatives the zero-data inequalities force both discrepancies to vanish. This identifies the extracted limit for the sheet on every required patch. Flat regions use the corresponding homogeneous comparison.

The approximating planar references have momentum support bounded by one $A_*$ fixed before $L$ and independent of the axial length of the patch. The bound passes to their limits. Hence the phase mass above $A_*$ tends to zero in every fixed translated space-time box, up to the stopping time. If this failed uniformly in the centre, choosing the offending centres would produce just such a box in one of the preceding limits.

### Sampling the high part

Write $h_A(s,x)$ for the total phase density at $|p|>A$ and let $K$ be the spatial averaging kernel at the observation point, including the smoothing of the forcing. The integral to bound has the form
$$
 \int_{\mathbb S^2}\int_0^t \int_{\mathbb R^3}
 |K(x-(t-s)\omega)|\,h_A(s,x)\,dx\,ds\,d\sigma(\omega).
$$
With the kernel centred at the chosen point this samples a thickened backward light cone. Small space-time mass alone need not give a small integral on a surface.

The lateral estimates (M27) give the extra information needed. After passing to a common subsequence, for each of the six species, the integral
$$
 \int_{|w-y|<t}\int_{A<|p|\le L}
       |f_i(t-|w-y|,w,p)|\,dp\,dw
$$
is eventually at most $\epsilon$ for almost every vertex in the translated observation patch. This follows from the comparison on the sides of cones and the reference support. Take $A\geq\max(1,A_*)$. The polar Jacobian is $(t-s)^2$. On $t-s\geq d>0$ divide by it at cost $d^{-2}$, sum the six species and average in the vertex. The short tip costs at most $C_L d$ by the fixed-cap density bound. First choose $d$, then $\epsilon$. This proves uniform smallness of the smoothed integral by extraction at any sequence of offending centres. Its continuity at fixed smoothing extends the estimate to all times of a strict prefix.

### How the order of choices closes the estimate

In the retarded formula the part below $A$ has constants fixed before $L$. The singular angular term costs an integrable inverse square in three momentum dimensions. The reaction term is estimated separately using the gain support and the cropped source. For a preliminary fixed-cap field bound $J$, the part above $A$ costs at most a finite constant depending on $L$, the sensor cutoff and $J$, times the integral just estimated. Ask that this product be at most one. The remaining field inequality has a constant term plus a multiple of the time integral of the field bound. Gronwall now gives a bound $X$ independent of $L$ on every strict prefix of the limiting lifetime.

Choose $L$ large enough that $Q+T\|q\|X<L$, where $Q$ covers all birth and launch momenta. If stops persisted, their times would have a positive subsequential limit $S$. For $0<\tau<S$ use $X$ up to $\tau$ and the fixed-cap bound $J$ on the remaining time. The momentum envelope at the stop $S_n$ is at most
$$
 Q+\tau\|q\|X+(S_n-\tau)\|q\|J .
$$
Take $\tau$ close enough to $S$, then $n$ large. This is strictly below $L$, contradicting a stop, including a sequence of early stops tending to $T$. A diagonal choice of dilations and smoothing radii gives survival for every sufficiently large dilation and then all sufficiently fine regularizations on it. Compactness on that fixed winding gives the stated weak solution.

## Claims and evidence

All the following are compiled Lean theorems in the default import graph.

| Assertion | Evidence |
| --- | --- |
| Interface variations and identification on compact patches | [`Column.Change.Multiplier.interfaces`](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierInterfaces.lean), [`SheetRun.Ready.observe`](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetObserve.lean) |
| Uniform support of the reference and small cone integral | [`Column.Sheet.Coordinates.low_phase`](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyLowPhase.lean), [`StoppedRun.high_scan`](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancyHighScan.lean) |
| The uniform field estimate and removal of the stop | [`Tail.field_uniform`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTailField.lean), [`Prior.survives`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedTailFixed.lean) |
| Full duration with both energy laws | [`coil_full`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCoil.lean), [`CompleteBurn.inverse_cube`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean) |

## Difficulty, barriers and readiness

The proof controls the chosen finite pulse. It gives neither a practical size threshold nor uniqueness or nonlinear stability of the evolving state. A different angular frequency, gain law or longer duration requires checking the comparison, birth and continuation estimates again. The mechanical stability result for the initial wall problem has a different scope.

## Outputs and next dependencies

The [`CompleteRun`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteRun.lean) retains the surviving regularizations and the precise weak limit. Use the regularizations on the fixed dilation to identify the state beyond the two disturbed layers. Then transfer the measurements to the spatial test in [N-472](circular-relativistic-pulse.md) with the actual SI field and local powers. [`WholePulse.every`](../../PlasmaLean/Design/CircularMovingGraphRelEveryTrace.lean) supplies every time slice under its stated bounds.
