# Sharp first visits to each interior torus

| Field | Value |
| --- | --- |
| ID | `N-550` |
| Title | Sharp first visits to each interior torus |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-549](circular-thermal-variance.md), N-circular-formal |
| Dependency requirement | Conditional displacement tails, angular relaxation and the process with entry, removal and occupation laws |
| Produces | Two-sided bounds on visiting thermal histories, a short neutron flight estimate and an electric measurement interval |
| Difficulty | Research. Positive spatial variance alone cannot force contact with a given surface. |
| Status | Compiled Lean theorems under the stated hypotheses |
| Lean evidence | [Shift.sharp_visits](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSharpVisits.lean), [Shift.mark_order](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftMarkOrder.lean), [Passage.half](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronHalf.lean), [Release.wavePair_law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimLaw.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## What does one internal torus see?

**Compiled Lean theorem.** Keep the fixed preparation, cap ordering, cover, volume surplus and heating reserve of [N-549](circular-thermal-variance.md). Require the preparation collar to lie in a sufficiently small neighbourhood of the two pressure faces. Its [allowed reference thickness](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftLocalMarks.lean) is chosen before physical scaling. Let \(Q_i\) be the measure of complete thermal histories of species \(i\), including births during the pulse, and \(V_i(U)\) the \(Q_i\)-mass of histories that visit \(U\) at least once. The two marks are the physical images of the prescribed internal tori.

There are \(H\ge1\) and \(a,A>0\) such that for \(0<\eta\le1\), when all five charged amplitudes are at least \((H/\eta)^2\), [one funded ten-second solution](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSharpVisits.lean) has the displacement, heat, gain and electric estimates of N-549 and satisfies
\[
 a\,\alpha_i^{-1/2}\ \le V_i(U)\le\ A\,\alpha_i^{-1/2}
 \qquad \left(\frac{H^2}{\eta^2}\le\alpha_i\le\frac{H^2}{\eta^4}\right).
\]
This holds simultaneously for both marks and all four thermal species in the displayed range, under every realization of the four thermal processes. The neutron amplitude can be any nonnegative number. For equal large charged amplitudes \(R\), take \(\eta=H/\sqrt R\). The constants depend on the preparation. Multiple crossings of the same torus by one history count once.

For a [regular local patch](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftLocalData.lean) in the unchanged gas, fix the field bound and let \(\alpha_i\) tend to infinity. The [lower estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftOrder.lean) needs the other charged amplitudes only above a constant times \(\sqrt{\alpha_i}\). The upper estimate uses a linear volume bound for small neighbourhoods of the target and [only the observed rate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSingle.lean). These statements apply to physical solutions with those data.

## A local test that forces visits

Use a defining function \(\phi\) at a regular point of \(U\), a cutoff \(\zeta\) equal to one there, and a buffer \(\sigma>0\). A zero of \(\phi\) within \(2\sigma\) of the support of \(\zeta\) belongs to \(U\). Choose the sign of \(\phi\) separately for the two cohorts distinguished by entry position, so their entry height is nonpositive. By [continuity along a history](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchSide.lean), seeing positive height in the support then implies a visit to \(U\) or an excursion of at least \(\sigma\) from that history's entry.

Put \(r=\alpha_i^{-1}\). Let \(u\) be the corrected height obtained by adding the [angular dipole correction](circular-thermal-variance.md) for the direction \(\nabla\phi(x)\). On the physical support the correction and the drift of \(u\) are \(O(r)\). The [sign identity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchNormal.lean) gives
\[
 (u-\phi)D\phi\,v_i=r\,b_i(r,p)\,(D\phi\,p)^2
\]
with \(b_i\ge0\) bounded below by a positive constant on a suitable band of momenta away from zero for \(0<r\le1\).

Choose [a smooth cutoff of the function](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchBend.lean) \(\exp[-1/(s+1/4)]\) on \(s>-1/4\), extended by zero to the left. Use a cutoff equal to one for \(|s|\le 1\) and denote the result by \(f\). Its second derivative is nonnegative on \(s\le0\) and positive on \(|s|\le1/8\). For \(r\le\delta\), apply the process identity to
\[
  \zeta\left\{\delta f(\phi/\delta)+f'(\phi/\delta)(u-\phi)\right\}.
\]
[The drift](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchChain.lean) contains \(\zeta f''(\phi/\delta)(u-\phi)D\phi\,v_i/\delta\). The remaining terms and the endpoint values are \(O(\delta)\). On the chosen side they vanish outside the strip \(|\phi|\le\delta\). Terms on the other side cost \(O(\delta+r/\delta)\) on histories reaching it. Summing over both cohorts gives [the inequality](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchInequality.lean)
\[
 c_0\frac r\delta O_\delta
 \le C_1\delta S_\delta+
 C_2(\delta+r/\delta)\,[V_i(U)+Q_i(\text{excursion}\ge\sigma)] .
\]
Here \(S_\delta\) counts entry, termination and occupation in the strip on the patch. The smaller occupation \(O_\delta\) is measured in the central strip where \(\zeta=1\), with momentum bounded away from zero and \(|D\phi\,p|\) bounded below.

The [spatial bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftBound.lean) and strip volume give \(S_\delta\le C_3\delta\). A [regular subpatch](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftLocalLower.lean) has volume at least a constant times \(\delta\). The [radial population](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOccupyMass.lean) provides positive occupation in a fixed momentum band over seconds one through ten, including for thermal helium. At rates of order \(1/\delta\) the charged comparison in phase space costs order \(\sqrt{\delta}\) in norm. Integrating against the shrinking spatial test supplies another \(\sqrt\delta\), so increasing the rate constant gives [\(O_\delta\ge c_1\delta\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftLocalMass.lean).

[Choose](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTouchScale.lean) \(\delta=s\sqrt r\) with \(s>0\) fixed and small. The first term on the right costs \(O(s^2 r)\) against a left side of at least \(c_0c_1r\). The [large excursion mass](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftSingle.lean) is \(O(r)\) by the Gaussian tail. This gives the lower bound of order \(\sqrt r\) without taking a trace of the limiting phase distribution on the torus.

## Free neutron flight

Take zero neutron scattering. Measure \(D\), the diameter bound of a measurable convex receiver \(A\), in light-seconds. For a continuous even weight \(q\) nonnegative on the neutron band, [pair opposite momenta](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronHalf.lean). When the endpoints are more than \(D\) apart at least one has left. The radial source weights are equal and the error in the actual source is controlled by charged relaxation. At a charged threshold \(H'/\eta^2\), for \(0\le t\le10\),
\[
  G_{A,q}((t-3.227D)_+)\le
  2 N_{{\rm exit},q}(t)+B\eta\sqrt{|A|\int_{\rm band}q^2}.
\]
The source and exits both count only births inside \(A\). If the exterior is at least \(0.184\delta\) light-seconds from a measurable region containing the outer plasma and the preparation collar, then [the number of exits](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedTime.lean) is bounded by the all-space burn at \((t-\delta)_+\) plus \(\epsilon t\) for charged rates sufficiently large depending on \(\epsilon>0\). These bounds concern flight, with no prescribed absorption by a material wall.

## Duration of the initial electric measurement

Use the [time-dependent prediction](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimProfile.lean) from N-549, inserting the tritium and fast helium exposures \(\alpha_Tt,\alpha_Ft\) in the coefficient of \(t^4\). It [stays positive](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimPrices.lean) for total energy and every polarization in a detector containing the prescribed rim, even when either exposure goes to infinity. Write \(R=1+\alpha_D+\alpha_e\). At fixed relative tolerance in \((0,1)\) the [energy fit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimLaw.lean) holds to \(c/R\) uniformly in the six amplitudes on realized solutions. For total energy the [upper duration](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimDuration.lean) is \(C/R\) even allowing a constant rescaling of the prediction. For polarized measurements the upper bound uses the projected dipole response. [Sufficiently large initial coefficients](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimWindows.lean) give order \(1/R\) on a fixed detector.

## Scope

Sharp first visits leave open the number of repeated passages and the energy crossing the surface. A physical size bound also requires finding a preparation and calibrated rates satisfying the quantitative hypotheses together.