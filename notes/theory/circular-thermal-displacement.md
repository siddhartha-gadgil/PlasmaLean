# Thermal displacement and first visits to internal surfaces

| Field | Value |
| --- | --- |
| ID | `N-548` |
| Title | Thermal displacement and first visits to internal surfaces |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-547](circular-quantitative-pulse.md), N-circular-formal |
| Dependency requirement | Thermal martingales, the corrected exponential test, bounded physical densities and quantitative source comparison |
| Produces | Internal first-contact bounds on the same pulse as the gain and measured fields |
| Difficulty | Research. The distance from an internal surface to the launch is zero. New particles can be created at any time. |
| Status | Compiled Lean theorems, conditional on the stated preparation and scattering hypotheses |
| Lean evidence | [Shift.quantitative_transport](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftJoint.lean), [WallDiffusion.from_origin](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftTail.lean), [WallDiffusion.inside](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftSeries.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## A path starts at its own point of entry

**Compiled Lean theorems.** Fix a positive length \(d\) in metres. Use the joint pulse of [N-547](circular-quantitative-pulse.md) with \(\ell\ge4\), the birth allowance and the sharpened reserve below. The [new theorem](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftJoint.lean) increases the constant \(H\) in the common condition \(\alpha_i\ge H/\eta^2\) for the five charged species, \(0<\eta\le1\). The neutron rate remains arbitrary and nonnegative.

Take any of the four thermal laws \(Q\) and any group \(G\) of histories identifiable from the start, including selection by entry position, time or momentum. The [displacement estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftPath.lean) gives, for \(\eta\le r\le1\),
\[
 Q\{z\in G:\exists t\in[0,10],\
       |X_z(t)-X_z(\mathrm{entry})|\ge 2rd\}
 \le 3 Q(G)\exp\!\left[-\frac{\ell}{2}\left(\frac r\eta\right)^2\right].
\]
The event can use outer measure. Each record includes its whole active lifetime and is constant outside it. The estimate is valid even for a particle born in the interior during the pulse.

[Restrict the compensated martingale](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftLaw.lean) to an event known from the start. The optional stopping estimate now charges only the initial value on that event. For entries in one ball of radius \(rd/2\), reaching displacement \(2rd\) implies reaching a point of distance at least \(3rd/2\) from its centre. This leaves the gap \(rd\) required by the [exponential barrier](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftCell.lean). Cover the compact set of possible entries by finitely many such balls. [Pass to disjoint pieces](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftPatch.lean) before adding the bounds. Their initial masses add exactly, avoiding a factor proportional to the size of the cover.

## No gap at the measured surface

Let \(U\) be a target, possibly in the burning region. Suppose its open \(a\)-neighbourhood has volume at most \(Aa\) for \(0<a\le2d\). The [entry measure](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftDensity.lean) has a spatial density bounded independently of the rates. This follows from the momentum and amplitude caps at launch, and from the bound on the positive source by the electron density, integrated over ten seconds. Consequently a common \(C\) bounds the mass of each law and \(Cr\) bounds the mass entering the \(2rd\)-neighbourhood for \(0<r\le1\).

Group entries by distance in bands of width \(2\eta d\). Band \(n\) contains at most \(C(n+1)\eta\) entries, including when the final band takes all remaining positions. A visit costs displacement at least \(2n\eta d\). The [band estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallShiftInside.lean) bounds the visiting mass by \(3 C\eta\,2^{-n}\), using \((n+1)e^{-\ell n^2/2}\le2^{-n}\). Summing gives \(6 C\eta\) per species. The [result for physical measurements](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftContact.lean) bounds the number of visiting histories per initial electron by
\[
          \frac{24 C}{N_e(0)}\,\eta .
\]
For closed targets the same expression times `Fusion.keV` times the momentum cap bounds first-contact energy per initial electron. All targets obeying the common volume condition are allowed simultaneously. This is a first-visit result. Repeated crossings of the same particle, including very fast returns, could contribute substantially to gross flux.

[The two internal marks and both pressure faces](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSkinMarks.lean) satisfy the volume condition after scaling to physical coordinates. [The four-surface result](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalShiftFour.lean) bounds first visits and energy for their union and every closed subset. The surfaces stay at their initial positions throughout this test. The proof does not require them to remain tangent to the evolving field. More generally [compact sets covered locally by smooth parametrizations](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSkinSurface.lean) have the required volume bound under the stated chart hypotheses.

## Freely streaming neutrons

Set \(\alpha_n=0\). For a momentum \(p\), write \(v_n(p)\) for the neutron velocity in the evolution coordinates. The [exact neutron population](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronExact.lean) at time \(t\) is
\[
 f_n(t,x,p)=\int_0^t S_n(s,x-(t-s)v_n(p),p)\,ds
\]
as a phase-space identity for every time. The initial neutron population is zero. Testing against a smooth terminal observable transported backwards along the straight characteristics annihilates the streaming term. The electric and magnetic force terms vanish by neutrality. Replacing the actual source by the fixed radial prediction gives [phase norm error at most \(10.5 C\eta\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastNeutronRate.lean) over the entire pulse, since translation in the spatial variable at each momentum preserves volume. Energy deposited in a material wall requires further modelling.

## Other consequences for the same preparation

* [The sharper regional reserve](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryInvoice.lean) charges the part of the collar inside the outer plasma region at 270.4 and the rest at 2636.4 per unit reference volume in model units. [The prefix error is proportional to \(\eta t\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryBilledRate.lean) from time zero. [The operating theorem](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryJoint.lean) now uses this split and includes the power estimates. [The reference test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryThin.lean) also covers launches passing the earlier, more restrictive test.
* [The six sources](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSourceRate.lean) approach their radial values with time-integrated phase norm \(O(\eta)\), including the initial transient, on every prefix. There is also an \(O(\eta)\) spacetime norm bound. The pointwise bound has an additional exponentially decaying term.
* [The initial electric fit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFourClock.lean) holds through \(c/\max(1+\alpha_D+\alpha_e,\alpha_T,\alpha_F)\) on all detectors containing the fixed band, for every measured solution admitting the approximation. Here \(F\) denotes fast helium. Neutron and thermal helium scattering can be arbitrarily fast without shortening this guarantee.

## Scope

The argument controls transport by the angular diffusion in the kinetic model. The first-visit bound applies to other surfaces with the same volume property as well as to magnetic surfaces. It supplies no evidence yet that magnetic geometry alone would keep a hot plasma confined at realistic rates. The preparation may still be large. A useful next test is whether the root mean square displacement actually has the predicted inverse square root scale.
