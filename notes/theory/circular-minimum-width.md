# Minimum launch width on a funded pulse

| Field | Value |
| --- | --- |
| ID | `N-551` |
| Title | Minimum launch width on a funded pulse |
| Kind | Proof and obstruction |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-550](circular-thermal-visits.md), N-circular-formal |
| Dependency requirement | Calibrated pressure and current moments, balanced smoothing, high-rate continuation and the reference heat tests |
| Produces | Exact admissible widths at fixed relative radius, a jump obstruction, and a second-order field law at all six rates |
| Difficulty | Research. The positivity constraint must be enforced on the entire transition, including its vacuum edge. |
| Status | Compiled Lean theorems under the stated hypotheses |
| Lean evidence | [Width.installed](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthInstalled.lean), [Range.endpoint](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthFunded.lean), [Width.jump_barrier](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthJump.lean), [Release.full_law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullLaw.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## How small can a matched launch be?

For the construction of [N-550](circular-thermal-visits.md), let \(w\) be the smoothing radius in light-seconds, \(\Lambda\) the dilation in the same units and \(r=w/\Lambda\) the reference radius. The physical length multiplier in metres is \(c_0\Lambda\). Choose the stress correction \(S_r\) on the reference device. Fix the calibration and the normalized charge \(q>0\).

**Compiled Lean theorem.** In a [single installation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthInstalled.lean), after choosing the two homogeneous burns one may take any sufficiently narrow open distance collar of the two faces. Choose the corrections before the permittivity. At each sufficiently small \(r>0\), the [admissible widths](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthFunded.lean) form the closed half-line
\[
 w\ge w_*(r)=\sup_{z,i,p}\frac{r\,|O_r(z,i,p)|}{E_r(z,i,p)}>0 .
\]
Here \(E_r,O_r\) are the even and odd momentum parts of the specified launch at reference scale. Use zero for the quotient at zeros of \(E_r\). For **every** such width, including the minimum, the matched launch at \(\Lambda=w/r\) supports the [ten-second estimates](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSharpVisits.lean) for gain, heat reserve, fields, displacement, and first visits. The cap can depend on the preparation. The five charged rates must then be sufficiently large, and the neutron rate may vanish. At every positive smaller width that distribution is negative somewhere. This characterizes the chosen family. Another current ansatz could have a different threshold.

### Positivity at the endpoint

[Dilating the data](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthRatio.lean) leaves \(E_r\) unchanged and replaces \(O_r\) by \(r O_r/w\). At an earlier sufficient width \(w_0\) the modulation of each radial packet lies between one half and three halves of its density parameter. Write that modulation as \(b(p)\). At \(w_0/2\) it is [exactly](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthDouble.lean) \((3b(p)-b(-p))/2\ge0\). Thus \(w_*\le w_0/2\). Evaluating at \(p,-p\) shows that \(E_r\ge0\), and that \(O_r\) vanishes wherever \(E_r\) does. The [supremum criterion](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthCritical.lean) gives pointwise nonnegativity at \(w_*\) even if no maximizer is available. Every admissible distribution is bounded by twice its even part. The new [kinetic family](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthFixed.lean) allows this cap.

### Why the minimum cannot go to zero

At a point of the outer face with tangential jump of magnitude \(d>0\), the [uniform obstruction](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthJump.lean) gives
\[
 \liminf_{r\downarrow0}w_*(r)\ \ge\
 \frac{127\,d}{4q(28.8+d^2/8)} .
\]
In Lean every strictly smaller positive number is excluded for all sufficiently small \(r\). The neighbourhood may depend on the fixed relative stress bound.

Along the normal chord the smoothed fraction falls from one to zero. Before it reaches one half, [some point](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthGradient.lean) has \(r|\nabla\Theta|\ge1/4\). There the momentum scale equals one. [Projecting the sheet current](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthSheet.lean) onto the direction of the limiting jump yields \(w|J|\ge(d-o(1))/4\). The [current capacity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthCapacity.lean) follows by bounding each parallel speed by \(b_i+p_\parallel v_\parallel/255\), with \(b_D=b_T=1/25000\) and \(b_e=1/8\), then using the exact density and stress moments. It gives \(127|J|\le q(1+Mr)\sigma\), where \(\sigma\le28.8+d^2/8+o(1)\) on this patch. Neither faster scattering nor a larger momentum cap removes this initial constraint.

## Why both static tests survive shrinking

The odd current changes with size but integrates to zero in the [electron inventory](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthDensity.lean). After dividing by \(\Lambda^3\), the stock is exactly
\[
 \int \frac{P(z)}{\lambda(z)^2 R_0(\lambda(z))}\,dz
\]
on the reference gas. Here \(P\) includes a third of the trace of the stress correction, and \(R_0\) is the sum of the radial pressure moments. The two reference volumes outside the modified collar have the [same cubic scaling](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthRegions.lean). Consequently the [two sufficient tests](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthMargins.lean) for gain and heating have identical truth values at all admissible widths with the same \(r\). The [thin collar argument](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthCollars.lean) chooses the collar, then the relative radius bound, so both tests hold throughout the range. The lower endpoint follows from initial nonnegativity alone. Neither test is claimed necessary for a successful burn.

## Second-order release at arbitrary exposures

Write \(U\) for the normalized Maxwell pair. The launch carries two dipoles, in deuterons and electrons. Let \(\mathcal D_\alpha(t)\) denote the free Maxwell propagation of the corresponding current deficits, integrated over their actual remaining time. For every tolerance \(\epsilon>0\) there is a common short interval on which [the field increment](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullLaw.lean) satisfies
\[
 \left\|U(t)-U(0)-\mathcal D_\alpha(t)-t^2 Z(t\alpha)\right\|_2
 \le\epsilon t^2 .
\]
The interval is chosen before the six angular rates and all realized continuations on the fixed preparation. The [SI estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullSI.lean) controls both electric and magnetic errors in spatial mean square integrated over all space.

The second term \(Z\) is purely electric. The formula integrates the streaming, force and reaction source of the damped launch at normalized time \(u\), projecting the resulting current after angular damping through the remaining lag \(s-u\), over \(0<u<s<1\). It [extends continuously](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullLimits.lean) to infinite exposure in any subset of coordinates. Only [four exposures](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullFour.lean) remain. The neutral slot carries no charge and the launch has no fast helium to supply the thermal helium source at this order. Setting the two initial dipole exposures to zero [recovers the tritium and fast helium formula](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullPair.lean). When all four tend to infinity, the [remainder after the propagated dipoles](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullSaturated.lean) is \(o(t^2)\).

## Scope

A minimum width at each reference radius and an asymptotic obstruction do not give a usable upper bound in metres. A size certificate would need to evaluate or bound \(c_0w_*(r)/r\) for a particular admissible radius and geometry, then check the physical cost of the required angular rates. The launch profile also makes the edge density sensitive to the cooling rule. These are independent checks.