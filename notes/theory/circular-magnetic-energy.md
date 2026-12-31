# Magnetic self-energy and the minimum physical length

| Field | Value |
| --- | --- |
| ID | `N-552` |
| Title | Magnetic self-energy and the minimum physical length |
| Kind | Proof and obstruction |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-551](circular-minimum-width.md), N-circular-formal |
| Dependency requirement | Matched dipoles, the uniform release expansion, the Maxwell generator and the funded width criterion |
| Produces | A strong induction profile, a signed energy change, SI jump bounds and an exact length test |
| Difficulty | Research. The propagation term produces a magnetic correction on the same scale as the electric remainder. |
| Status | Compiled Lean theorems under the stated hypotheses |
| Lean evidence | [Release.two_term_physical](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionPhysical.lean), [Release.self_law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionJoules.lean), [Release.self_drop](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionDecrease.lean), [Width.size_product](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthCharge.lean), [Range.length_limit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthBudget.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## Can the magnetic response be seen separately?

**Compiled Lean theorem.** Fix a loaded launch, a cap above the preparation threshold and one realized run. The estimates below hold uniformly over all nonnegative rates and all realized runs with these data. Write \(c_0\) for light speed and \(P_0=10^{20}\,{\rm keV}\) in SI pressure units. Subtract the fixed coil field to define
\[
 E_B(t)=\frac{\varepsilon c_0^2}{2}
 \int_{\mathbb R^3}|B(t)-B_{\rm coil}|^2.
\]
There is a continuous function \(L\) of the two exposures \(a=t\alpha_D\), \(b=t\alpha_e\), including their infinite endpoints, such that
\[
 E_B(0)-E_B(t)=P_0c_0^3\, t^2 L(a,b)+o(t^2).
\]
The [error divided by \(t^2\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionJoules.lean) tends to zero uniformly. For each \(\sigma>0\), the energy [strictly decreases from launch](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionDecrease.lean) at every sufficiently small positive \(t\) satisfying \(a+b\ge\sigma\). At fixed finite rates the coefficient tends to zero, so this sign conclusion needs its exposure hypothesis. The result concerns the energy relative to the imposed field. It does not identify the change in coil work or the net electrical balance.

### Why the energy falls

Let \(J_0\) be the initial normalized current and \(D_i(u)\) its component lost by damping the initial dipole in species \(i\) through exposure \(u\). The [strong second-order expansion](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionLaw.lean) gives the electric profile of [N-551](circular-minimum-width.md) plus a [magnetic induction term](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionMean.lean). Each dipole is propagated through the time left after release. Taylor expansion in the domain of the Maxwell generator gives weight \(1-s\) at normalized time \(s\). The [two fields separately](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionPhysical.lean) have \(o(t^2)\) spatial \(L^2\) errors in SI units.

Skew symmetry transfers the generator to the initial field. The resulting [pairing](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionWork.lean) is
\[
 L(a,b)=\int_0^1(1-s)\langle J_0,D_D(sa)+D_e(sb)\rangle\,ds.
\]
The two deficits are nonnegative multiples of the initial current. Each pairing increases strictly with exposure. Therefore
[the extrema](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionBounds.lean) are \(0\) at \((0,0)\) and \(\|J_0\|_2^2/2\) at \((\infty,\infty)\), with no other extremizers. The [positive lower bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionFloor.lean) is
\[
 L(a,b)\ge \tfrac16\min_{i=D,e}\langle J_0,D_i(1)\rangle\min(1,a+b).
\]
The factor is \(\int_0^1s(1-s)\,ds\). For the energy difference the square of the magnetic increment costs \(O(t^4)\). Only the two exposures above must converge for the [normalized loss to have a limit](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionDecrease.lean). The remaining four rates can vary freely among realized runs.

## What can a size limit exclude?

Keep the normalized geometry, stress correction and relative radius \(r\) fixed. By [charge scaling](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthCharge.lean) the threshold \(w_*(q,r)\) of N-551 satisfies \(q w_*(q,r)=w_*(1,r)\). The even part of each packet is unchanged, and the odd part scales as \(1/q\). Write \(e\) for the elementary charge in coulombs and \(B_u\) for the magnetic unit. The minimum length multiplier in metres satisfies
\[
 R_*(\varepsilon,r)=c_0 w_*(q(\varepsilon),r)/r,\qquad
 B_u(\varepsilon)R_*(\varepsilon,r)=
 \frac{{\rm keV}}{c_0e}\frac{w_*(1,r)}r .
\]
This multiplier converts reference lengths to metres. A diameter must still be multiplied by its reference value. On the admissible interval of \(r\) the [exact length test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthBudget.lean) for a funded preparation below or at \(R\) is \(R_*\le R\). The interval can depend on \(\varepsilon\). Vacuum permittivity is fixed for the physical application.

For a marked outer jump of normalized amplitude \(d>0\), [the SI obstruction](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWidthSI.lean) implies
\[
 c_0 w>0.000746\,d/(28.8+d^2/8)\quad\text{metres}
\]
for all sufficiently small relative radii at fixed stress constant and vacuum permittivity. The sharper asymptotic obstruction itself is below \(0.000197\) metres. This last number gives **no** upper bound for a sufficient width.

## The remaining edge problem

For a cooled packet at scale \(0<\lambda\le1\), [the relativistic pressure moment](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthMoment.lean) satisfies
\(32\le R(\lambda)\le32/\lambda\) by comparison of the particle energies before and after scaling. Therefore the calibrated number at corrected positive pressure \(P\) lies between \(P/(32\lambda)\) and \(P/(32\lambda^2)\). Cooling can increase density substantially.

[The smoothed fraction estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdScale.lean) bounds \(\lambda(\Theta) r|\nabla\theta|\) by \(C\Theta\) when \(0\le\theta\le\Theta\le1\) and \(\theta\) is a mollified indicator. The proof bounds a kernel derivative through the logarithm of the kernel and the mass of its support. The constant is \(40.5\) for the original cooling rule. A [scalar alternative](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdTemper.lean) divides the logarithm in that rule by \(30\), gives \(C=61.2\) and enforces \(\Theta/\lambda^5\le1\). At this revision the alternative is a scalar comparison. The change in the full preparation and its effect on the width need separate checks.
