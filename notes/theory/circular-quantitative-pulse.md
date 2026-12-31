# One charged rate threshold for thermal contact, burn and radiation

| Field | Value |
| --- | --- |
| ID | `N-547` |
| Title | One charged rate threshold for thermal contact, burn and radiation |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-546](circular-quantitative-relaxation.md), N-circular-formal |
| Dependency requirement | Charged comparison through the launch layer, exponential contact estimates and the angular current formula |
| Produces | One pulse with Gaussian thermal bounds, quantitative power and field estimates, and a funded heat account |
| Difficulty | Research. Keep one set of thermal path laws across many clearances and a relative estimate even through the rapid electric transient. |
| Status | Compiled Lean theorems for the gated kinetic model |
| Lean evidence | [Charged.quantitative_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueScale.lean), [Release.quantitative](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveRateMatch.lean), [Release.universal_clock](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRange.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) |
| Last updated | 31 December 2026 |

## Order of choices

**Compiled Lean theorem.** Use a fixed loaded preparation satisfying the two static tests in [N-545](circular-charged-pulse.md), with the cap and gate chosen as in [quantitative_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueScale.lean). Choose any \(\delta>0\) in metres and any \(\ell\ge1\) with \(\ell\ge240 K_b\), where \(K_b\) is the birth bound. There is \(H>0\) such that for \(0<\eta\le1\) and
\[
     \alpha_i\ \ge\ H/\eta^2\quad(i\ne n),\qquad\alpha_n\ge0 ,
\]
one measured pulse has all of the following properties. The constants in the error estimates precede \(\eta\) and all six rates.

* The [absorbed gain and heat account](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenuePaid.lean) hold, with gain above 16.398 and a positive heating reserve at every positive time.
* For **every** \(r\in[\eta,1]\) and every target at distance at least \(r\delta\) from the launch gas, the [thermal visit count](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueGaussian.lean) per initial electron is at most \(18\exp(-\ell r^2/(2\eta^2))\). For closed targets the kinetic energy of first contacts is bounded by the same expression times `Fusion.keV` times the momentum cap. The same four path laws work for all these tests. The [scaling calculation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueDistance.lean) bounds the price of exponent \(\ell(r/\eta)^2\) at the smaller gap by the price at gap \(\delta\) and exponent \(\ell\), divided by \(\eta^2\).
* The [charged radial inventories and full source](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenuePredicted.lean) have error \(O(\min(t,\eta))\) in their respective norms, after including the source correction \(\mathcal C(g_\alpha(t))-\mathcal C(Pf^0)\). There is no correction for radial tests. From \(t=\eta\) onward the uncorrected source error is \(O(\eta)\) even in the neutron slot. This controls births. The neutrons can subsequently leave.
* The [integrated current and measured free-field errors](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveRateRead.lean) are \(O(\eta)\) throughout the pulse. On detectors cleared of the free wave the imposed coil contribution remains. For the matched field in [N-545](circular-charged-pulse.md) the error in Maxwell norm is simultaneously \(O(t\min(t,\eta))\) and \(O(\eta t\min(1,(\alpha_D+\alpha_e)t))\).

## Where the estimates improve

[The current ceiling](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveRateDelayed.lean) bounds the current norm by \(C\eta+C'\exp(-t/\eta^2)\) at almost every time. Up to time \(\eta\), use the uniform initial approximation and [exponential saturation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveRatePair.lean) on bounded momentum support. After that, compare the charged species with the radial solution, whose current vanishes. The integral up to \(t\) is at most \(C\eta t+C'\eta^2\). For \(t\ge\eta\) the last term is \(O(\eta t)\). On the shorter interval [the quadratic bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveUniform.lean) supplies \(O(t^2)\).

The [angular maximum principle](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastSpinMinimum.lean) keeps the comparison populations in the region of validity of the source estimates. [The four scalar readings](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCompositeBurn.lean) are the event rate, fuel kinetic loss, fast helium energy at birth and neutron energy at birth. Their errors in spatial \(L^2\) obey the same two estimates as the source. [Heat deposition](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastCompositeHeat.lean) needs no angular correction even at the start because there is initially no fast helium.

For a fixed measurable cut \(A\) of finite volume and arbitrarily small \(e>0\), [a second argument](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryWeighted.lean) gives, for sufficiently large charged rates, a bound on prefix heat \(Q_A\) in terms of event count \(R_A\) in the model's normalized variables. For \(0\le t\le10\),
\[
 Q_A(t)\le3900R_A(t)+et,\quad
 Q_A(t)\le(2636.4|A|+e)t,\quad
 Q_A(t)-3500R_A(t)\le(270.4|A|+e)t .
\]
The [radial kinetic balance](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastInventoryBudget.lean) pays for conversion from the inventory created since release. This sharper estimate is stated separately. The joint theorem still uses the earlier sufficient test `Reserve`.

## Polarization for arbitrary measured rates

For a fixed launch, cap and rim width, the [common quartic interval](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRange.lean) of [N-546](circular-quantitative-relaxation.md) now holds also for **unbounded** active rates, uniformly in direction and detector. For any chosen relative accuracy between zero and one, the interval extends to \(c/\max(1+\alpha_D+\alpha_e,\|\alpha\|_\infty)\). This concerns measured solutions that exist. The argument first controls the [fixed rim](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetAll.lean) by resolving the common kernel of its two readings, then [controls the part of the detector outside the rim](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetWindows.lean) by the radial current multipliers. This resolves directions with weak signal without a positive lower bound on the active projection.

## Limits and next question

No numerical size or upper bound on the rates is certified. The thermal estimate uses distance from the entire launch gas. A surface in the plasma has zero such distance. Tracking each trajectory relative to its own point of entry would address transport across internal surfaces. An initial encounter, repeated crossings and energy absorbed by a material wall are distinct observables.
