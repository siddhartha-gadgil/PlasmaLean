# Thermal arrivals and electric measurements on one pulse

| Field | Value |
| --- | --- |
| ID | `N-541` |
| Title | Thermal arrivals and electric measurements on one pulse |
| Kind | Proof and formalization |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | N-532, N-537, N-circular-formal, `Removal.realized_station`, `WallBirth.inheritance` |
| Dependency requirement | A measured smooth launch, path laws on a common free evolution, local electron balance and a uniform electromagnetic energy estimate |
| Produces | Thermal contacts at every positive launch gap and the optimal duration of a quartic electric fit on the same solution |
| Difficulty | Research. Angular scattering is singular near zero momentum. The sensor and the contact bounds must hold on the same continuation. |
| Status | Verified in the stated kinetic model |
| Lean evidence | [WallPhysical.realized](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRealized.lean), [WallPhysical.Installed.joint](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalJoint.lean). Default imports. |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed. Physical calibration remains open. |
| Last updated | 31 December 2026 |

## Purpose and scope

A target can be well inside ten light-seconds of the launch. How much of the thermal ensemble can reach it by ten seconds? How long can a quartic in time describe the electric energy? The two questions in Paper B involve the same angular scattering.

Fix the common launch from [the station theorem](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltExposureStationRealized.lean). Its existence still requires a sufficiently large smoothing width \(w\) and then a sufficiently large length parameter \(\Lambda\), with physical scale \(c\Lambda\). The angular generator coefficient away from zero momentum is \(\alpha_i/|p|^3\). The thermal slots are deuterium, tritium, electrons and thermal helium. The remaining slots are fast helium and neutrons.

All names below are relative to `PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Matched.Resolved`. The linked files are imported in the default library.

## Claims and evidence

### Thermal contacts

**Compiled Lean theorem.** [WallDiffusion.contact](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDiffusionContact.lean) and [WallDiffusion.uniform](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDiffusionPrice.lean) assume a regular observation domain, the process laws of slot \(i\) and the electrons, a compact launch set, vanishing launch barrier integrals, occupied momenta bounded by \(P>0\), positive rates for those slots, electron balance and local number production at most \(K n_e\). Here \(n_e\) is electron density. For incoming mass at most \(N\), integrated Lorentz acceleration at most \(F\), and separation \(d>0\) in metres, put
\[
 C(P,d,N,F)=\frac{c}{2}\left[
 \left(2(2P)^3\frac{a_1}{d}+10 P^3 c\frac{a_2}{d^2}\right)N
 +5P^2\frac{a_1}{d}F\right].
\]
With the [spatial cutoff constants](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDiffusionCosts.lean), the resulting costs \(C_i,C_e\) bound the mass of records visiting any target \(U\) at least \(d\) from launch,
\[
 M_i(U)\le C_i/\alpha_i + 10 K C_e/\alpha_e .
\]
Repeated visits of one record count once. A new record after a reaction can count again.

The [corrector](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDiffusionJet.lean) adds to a cutoff \(\chi(x)\) the term
\[
 \frac{c}{2\alpha_i}\,\mathrm{clip}_P(p)
 \frac{|p|^4}{\sqrt{r^2+|p|^2}\sqrt{m_i^2+|p|^2}}\,p\cdot\nabla\chi .
\]
The clip equals one on occupied support. The angular Laplacian multiplies a coordinate by \(-2\). The uncancelled part of the original streaming term becomes [uniformly small](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallDiffusionBound.lean) as \(r\downarrow0\), even at zero momentum. Other terms give the endpoint, second derivative and force costs above. Electron loss and replacement cancel locally, controlling thermal creation away from the launch.

**Sourced theorem for comparison.** [Angst, Bailleul and Tardif, Proposition 2.2.1](https://arxiv.org/pdf/1501.03679#page=8) prove a Brownian limit for the accelerated Euclidean position at high angular noise with unit speed. Our fixed-time estimate with relativistic speed, forces and births is independent of that limit.

### Momentum excursions

**Compiled Lean theorem.** [WallTail.measured](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTailMeasured.lean) applies to a measured thermal representative and corresponding dynamical path law on a regular domain. Incoming momentum radii including births are \(27400,33600,190,27400\) keV/\(c\). For \(b>0\), the mass reaching the corresponding radius plus \(b\) is at most
\[
 \frac{10\,\kappa_i^2}{b^2}\int n_i(t,x)|E(t,x)|^2\,dt\,dx ,
\]
where \(\kappa_i\) is the [SI force conversion](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallTailElectric.lean). Radial work removes the magnetic and scattering terms. This estimate needs no cap on the momentum during the history.

### The optimal quartic fit

**Compiled Lean theorem.** Let \(Y(t)\) be electric energy in joules, \(H=\lim_{t\downarrow0}Y(t)/t^4\) and \(s=\alpha_D+\alpha_e\). A positive coefficient \(G\) fits on a prefix when \(|Y(t)/t^4-G|\le\eta G\) there. For \(0<\eta<1\) the longest fitted prefix [is attained](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltRefitRecord.lean). If \(U,L\) are the supremum and infimum of the ratio on the prefix, the [minimax error](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltRefitRange.lean) is \((U-L)/(U+L)\), attained at \((U+L)/2\).

[Onset.Relaxation.Refit.improvement](../../PlasmaLean/Design/CircularMovingGraphRelResolvedAngularTiltRefitImprovement.lean) fixes \(0<\gamma<2/(1+\eta)\), \(0<\xi<\eta\) and a floor \(H\ge C s^2\) with \(C>0\). For sufficiently large \(s\), the fitted duration \(T_*\) exceeds \(\gamma\) times the last reading accurate for \(H\) and is less than ten seconds. Its coefficient is unique and
\[
 \frac{H}{1+\eta}\le G\le \frac{(1+\xi)H}{1+\eta},\qquad
 Y(T_*)=(1-\eta)G T_*^4 .
\]
[WallPhysical.readings](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalReadout.lean) uses polarization on any fixed positive rim width. It supplies constants \(A,B>0\) with \(A/(1+s)\le T_*\le B/(1+s)\) for total energy and every unit polarization on every measurable in-vessel detector containing that rim, uniformly in the other rates.

### Quantifiers on one device

**Compiled Lean theorem.** [WallPhysical.realized](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRealized.lean) supplies installations for all permitted current and wall tolerances and calibrations. [WallPhysical.Installed.joint](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalJoint.lean) then fixes the distance \(d>0\), tolerance \(\theta>0\), rim width and fit parameters. There is a lower threshold for the four thermal scattering coefficients. For every choice above that threshold and every nonnegative choice of the other two coefficients there is a continuation of the same launch with its measured survey, the electric conclusions and
\[
 \frac{\sum_i M_i(U)}{N_e(0)} < \theta
\]
for **all** such targets \(U\). The positive launch count and the [cost per electron](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalImpact.lean) are chosen independently of the rates. A [global SI representative](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalGlobal.lean) agrees with the measured fields inside the vessel. The new path laws and the original survey need not use identical random realizations.

## Difficulty, barriers and readiness

The target gap can be arbitrarily small at fixed launch. The allowed scattering coefficients have no upper bound. Neither the launch scale nor the required rates have been certified in a reactor range. Material interaction, deposited heat, contacts of fast helium and neutrons, and magnetic confinement at bounded rates remain separate questions.

The next tests are whether the quadratic force budget in [WallPhysical.Global.square](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalSquare.lean) gives a better power of the rate, and whether high-momentum transport admits continuation without slow spatial variation.
