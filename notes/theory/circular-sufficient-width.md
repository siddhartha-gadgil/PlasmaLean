# A sufficient physical width and the electromagnetic energy change

| Field | Value |
| --- | --- |
| ID | `N-553` |
| Title | A sufficient physical width and the electromagnetic energy change |
| Kind | Proof and design test |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-552](circular-magnetic-energy.md), N-circular-formal |
| Dependency requirement | The minimum admissible width, mollified fractions, calibrated moments and magnetic release expansion |
| Produces | Two-sided length bounds, a uniform electric forecast and the sign of the combined field energy coefficient |
| Difficulty | Research. Current capacity degenerates near vacuum. At saturation the leading energy changes cancel. |
| Status | Compiled Lean theorems under the stated assumptions. A 20 m installation remains open. |
| Lean evidence | [Width.bounded_radii](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthRadii.lean), [Fixed.meters_sharp](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdMeters.lean), [Release.forecast_law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastLaw.lean), [Release.selfEnergy_drop](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionBand.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) passed |
| Last updated | 31 December 2026 |

## A two-sided length test

At vacuum permittivity let \(B\) bound the magnitude of the normalized current density on the two reference sheets with respect to area. This is the tangential field jump in normalized units. Use metres for the physical length multiplier \(R\) and smoothing radius \(rR\). For any marked point on the outer face write \(d>0\) for the jump there. In a funded family of [N-551](circular-minimum-width.md) at fixed nonnegative relative stress constant there is \(a>0\) such that
\[
 \frac{0.000746d}{(28.8+d^2/8)r}<R_*(r)
       \le \frac{0.0193 B}{r}
 \qquad (0<r\le a).
\]
The [two bounds](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthRadii.lean) hold on the same interval. Thus taking the relative width closer to zero forces the size to diverge even though the evolution proof has dispensed with a ten-light-second separation.

For the sharp electron cutoff in the constructed device, the [upper bound](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdMeters.lean) gives a funded pulse at **every** \(R\ge0.0193 B/r\). Cap and scattering choices follow preparation. One \(B\) exists before choosing the thin collars. A sufficient test for a 20 m reference radius is
\[
 0.000965 B\le r\le a .
\]
This last interval may be empty. We have no lower estimate for \(a\) or evaluated value of \(B\) for a concrete winding. If the test fails there is still room to evaluate the exact width directly. The full diameter depends on the reference geometry.

### Proof of sufficiency

The two sheets have positive separation. At small radius the mollifier sees [at most one sheet](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdFaces.lean). Continuity of the normal bounds its area average by the magnitude of the averaged normal times a factor arbitrarily close to one. The normal average gives the gradient of the mollified fraction. With the gradient estimate of N-552, the outer gas fraction \(\Theta\), the momentum scale \(\lambda\), the reference current \(J_r\) and the pressure \(\sigma_r\), this gives
\[
 r\lambda |J_r|\le62 B\Theta\le(62B/28.8)\sigma_r.
\]
The [constant 62](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCurrent.lean) accommodates either scalar comparison in N-552. The choice of cooling rule for the whole construction still matters.

The [moment bounds](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdCoefficients.lean) and [nonnegativity of the modulated packets](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdReserve.lean) give a current allowance \(2 P_e\lambda |J_r|/\Lambda\le q\sigma_r\), together with sufficiently small relative stress. Here \(P_e\) bounds the prepared electron momentum and \(\Lambda=R/c_0\). The stress becomes small with \(r\). It suffices that
\[
 rR\ge (2P_e)(62/28.8)(c_0/q) B.
\]
The cutoff gives \(P_e=190\) and \(c_0/q<4(0.000747)/127\) at vacuum permittivity. Rounding up gives the claimed \(0.0193\). Using the looser \(P_e=244\) gives \(0.0248\).

## How much of the magnetic decrease reappears in the electric field?

Use the exposures \(a_D=t\alpha_D\), \(a_e=t\alpha_e\), launch current \(J_0\) and lost dipoles \(D_i\) of N-552. Write
\[
 G(s)=D_D(sa_D)+D_e(sa_e),\qquad Q(s)=\int_0^s G(u)\,du .
\]
Include the electric energy in \(E_{\rm self}\) alongside the magnetic energy relative to the winding field. For every realized solution on the fixed launch and cap,
\[
 \frac{E_{\rm self}(0)-E_{\rm self}(t)}{P_0c_0^3t^2}
 = L(a_D,a_e)-\tfrac12\|Q(1)\|_2^2+o(1)
 = \int_0^1\langle J_0-G(s),Q(s)\rangle\,ds+o(1).
\]
The [error is uniform](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionTotal.lean) in all six rates. The [identity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionIdentity.lean) follows by differentiating \((1-s)\langle J_0,Q(s)\rangle+\|Q(s)\|^2/2\). The surviving and lost dipoles have the same direction at every relevant point. Their [overlap is positive](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionMixed.lean) unless both exposures vanish or both are infinite. In the [latter case](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionGlobal.lean) the leading magnetic loss and leading electric gain are equal. Neither corner gives a sign for the next term.

On every set \(a_D+a_e\ge\sigma>0\), \(\min(a_D,a_e)\le R_0<\infty\), the [actual drop is bounded below](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionBand.lean) by a positive constant times \(t^2\) at sufficiently early times. This measures a change from launch. Time monotonicity and the energy balance for the coils remain separate problems.

## A forecast with a fixed time interval

The two-term electric forecast integrates the lost dipoles and adds the second-order electric correction with all four active exposures of N-551. For any prescribed relative accuracy in \((0,1)\), [the total electric energy estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastLaw.lean) holds on a single sufficiently short interval for all realized rates. The same is true for each fixed directional detector containing the specified rim and seeing nonzero projected launch current. The interval may depend on that detector. At small exposure the reference estimate uses the lower bound on the response in the rim. At large exposure the projected dipole norm dominates the bounded second term by concavity and the common sign. Keeping this dependence on the exposures avoids the shrinking fit interval of a constant quartic coefficient.
