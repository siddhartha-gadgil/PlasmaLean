# First-contact energy and the six angular exposures

| Field | Value |
| --- | --- |
| ID | `N-542` |
| Title | First-contact energy and the six angular exposures |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-541](circular-thermal-arrivals.md), N-circular-formal |
| Dependency requirement | The all-space thermal process, an occupied momentum cap, the measured launch and the fixed-width field estimates |
| Produces | Inverse-square estimates for thermal arrivals and first-contact energy, a short-time electric approximation uniform over all rates, and estimates for continuing a regularized evolution at fixed scale |
| Difficulty | Research. Separate relative errors at entry from absolute errors. Resolve singular initial layers in the angular evolution. |
| Status | Verified estimates. The estimates on a reached time interval do not by themselves give a continuation theorem. |
| Lean evidence | [WallPhysical.Observed.joules](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalJoules.lean), [Onset.Exposure.Spectrum.energy](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumEnergy.lean), [Run.rapid_scan](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastScan.lean), default imports |
| Audit evidence | Local strict rebuild and both [circular](../../scripts/check_circular.lean) and [project](../../scripts/check_axioms.lean) axiom audits. Physical calibration remains open. |
| Last updated | 31 December 2026 |

## Purpose and scope

Fix the measured launch of N-541, with its positive launch electron count \(N_e\), momentum cap \(L\) and ten-second duration. Let \(d>0\) be the gap in metres from its initial gas to the target. No relation between \(d\) and a light travel distance enters the contact estimate. The underlying launch is still large. All named declarations below are relative to `PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved`.

## Claims and evidence

### A second power of the scattering strength

**Compiled Lean theorem.** [WallDiffusion.quadratic](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallSquareContact.lean) takes the path, birth and support hypotheses of N-541 with an integrated *squared* Lorentz acceleration bound \(F_i\) against the occupied measure. The actual pulse supplies it by [WallPhysical.Global.square](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalSquare.lean), using field energy and a bound on number density. The cost is independent of the angular coefficients.

Let \(N_i\) bound the mass entering slot \(i\), \(K\) the ratio bound on local thermal gain to local electron density, and \(\kappa=1/(40(1+K))\). Set \(c\) equal to the speed of light. For \(\chi\) the spatial barrier in N-541, put
\[
 a=6 b_1/d,\qquad b=(6 b_2+18 b_1^2)/d^2,
\]
where \(b_j/d^j\) bounds its derivatives. These new constants bound the first two derivatives of \((1+\kappa/2)\chi^4\) after each is divided by \(\chi^2\) wherever positive. Both vanish where \(\chi=0\).

For \(g=c/(2\alpha_i)\), use the angular corrector of N-541 on the new barrier, with regularization parameter \(g^2\). The [endpoint comparison](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallSquareEdge.lean) permits an absolute error of \(g^2(2L)^6 a^2/(2\kappa)\) on both sides. The lower comparison uses \(\chi^4\) and the upper one uses \((1+\kappa)\chi^4\). The [absolute drift](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallSquarePoint.lean) costs at most
\[
 \chi^4/40+g^2\left[ca/m_i+20(cL^3b)^2+
 20(5L^2a)^2|\dot p_{\rm Lorentz}|^2\right].
\]
With occupation mass at most \(10N_i\), the absolute charges sum to at most \(R_i=D_i/\alpha_i^2\), where
\[
 D_i=(c/2)^2\left[
 \big((2L)^6 a^2/\kappa +10(ca/m_i+20(cL^3b)^2)\big)N_i+
 20(5L^2a)^2 F_i\right].
\]
The electron replacements cancel the leading incoming charge. The remaining fraction is at most \(\kappa K\le1/40\) times electron occupation tested against \(\chi^4\). Together with the drift charge this uses at most half that occupation after integrating over ten seconds. [The resulting estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTwoGate.lean) bounds this weighted occupation by \(20R_e\) and the visiting mass by
\[
 M_i(U)\le 2R_i+80K R_e .
\]
The older first-power estimate is also available. Its constant can be smaller for moderate rates.

### Joules carried at the first visit

**Compiled Lean theorem.** For every closed target, [WallArrival.first_meas](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallArrivalTime.lean) and [WallArrival.measurable_firstEnergy](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallArrivalEnergy.lean) give the time and energy in the completed trajectory law. A visit is restricted to the active lifetime. The first instant may be the birth time or a tangency. A compactness argument with countably dense test times detects such a visit even if no test time is itself a hit. [WallArrival.path_support](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallArrivalSupport.lean) transfers the occupied momentum bound to every instant, using the entry bound even for a singleton lifetime.

On the very same four thermal path laws, [Observed.decay](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalDecay.lean) and [Observed.joules](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalJoules.lean) imply, if all four coefficients exceed or equal \(a_0>0\),
\[
 \frac{\sum_i M_i(U)}{N_e}\le\frac{C(d)}{a_0^2},
 \qquad
 \frac{J_{\rm first}(U)}{N_e}\le
 \mathrm{keV}\,L\,\frac{C(d)}{a_0^2},
 \qquad C(d)=\frac{\sum_i(2D_i+80K D_e)}{N_e}.
\]
The first inequality is valid for arbitrary targets using outer measure. In the second, \(\mathrm{keV}\) is the conversion to joules and \(L\) is the numerical momentum bound in keV/\(c\). Records created after launch can contribute. The estimate counts one visit per record and supplies no material response.

### An approximation on all angular time scales

**Compiled Lean theorem.** [Onset.Exposure.Spectrum.all_rates](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumMain.lean) and [Spectrum.energy](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumEnergy.lean) fix the launch and \(\epsilon>0\), then supply \(\sigma>0\) for every nonnegative six-tuple of rates and every measured continuation. Put \(A=\max(1,\min(\alpha_D+\alpha_e,1/t))\). For \(0<t\le\sigma\), the normalized electric increment differs in Maxwell norm from the model by at most \(\epsilon A\). In the energy version, for a readout with projection \(P\) and energy \(Y\),
\[
 \left|Y(t)/t^4-p_{\rm unit}c^3\|P\,{\rm model}(\alpha,t)\|^2/8\right|
 \le \epsilon A^2 .
\]
The model adds the initial current dipole deficits to the triangular average of the angularly propagated source. In particular the tritium exposure can tend to infinity while the deuterium and electron rates stay bounded. [The compactness step](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLimit.lean) retains all six limiting exposures in the extended half-line and separates the tritium initial layer. The bound is absolute on this scale. A relative error needs a lower bound on the signal.

### Estimates at a fixed device scale

**Compiled Lean theorems.** The [fixed-width free-field estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallFiniteBudget.lean), `fixed_uniform`, chooses a price before the dilation, using a derivative bound on the prepared self-field. [WallPhysical.Fast.exterior](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastExterior.lean) controls the high-momentum mass of a regularized solution on a reached interval with a supplied field bound. For every \(\kappa>0\) and sufficiently fine angular approximation the tail beyond the launch radius plus one is at most \(C\kappa\) if the relevant charged rates are at least \(\kappa^{-2}\) on the transition range. It uses the [quadratic entropy identity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastEntropy.lean) and [angular dissipation on dipoles](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInverse.lean). [Run.rapid_scan](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastScan.lean) transfers control to the retarded cone integral above the larger radius \(Q+2\) on strictly earlier intervals, for refinements tending to zero and all charged rates tending to infinity.

## Difficulty, barriers and readiness

These last estimates address the time of existence of the free kinetic evolution. They assume control along a sequence of stopped approximations. A continuation step must close that assumption. The large-device hypotheses in the prepared profiles, the field and burn comparison and the measured energy balance also need separate attention. No bound on attainable physical scattering rates, wall absorption, fast-product energy export or electrical output follows here.
