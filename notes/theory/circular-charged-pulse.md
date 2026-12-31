# Paying for every prefix with freely streaming neutrons

| Field | Value |
| --- | --- |
| ID | `N-545` |
| Title | Paying for every prefix with freely streaming neutrons |
| Kind | Proof and method |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-544](circular-fixed-yield.md), N-circular-formal |
| Dependency requirement | Fixed launch, angular relaxation, positive thermal path laws, local radial reaction and free Maxwell propagation |
| Produces | A joint five-rate theorem including absorbed gain, a heat reserve, thermal arrivals and radiation of the initial field |
| Difficulty | Research. Resolve the initial layer without discarding the interval before a positive delay. |
| Status | Compiled Lean theorems for the gated model at sufficiently high charged scattering. |
| Lean evidence | [Charged.fixed_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueJoint.lean), [Charged.profitable](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueFamily.lean), [Release.physical_quadratic](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveIncrement.lean) |

## What the pulse pays for

**Compiled Lean theorem.** [Charged.fixed_gain](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueJoint.lean) permits zero neutron scattering. Choose a family covering the two nominal zones and fix a positive width. Choose the momentum cap sufficiently high, the gate above that cap and a prepared launch with bounded measurable correction region satisfying the two static tests below. For any positive target separation and any admissible exponent from [N-543](circular-fixed-continuation.md), the field ceiling is fixed before choosing the field accuracy. Above a common threshold for the five charged coefficients, every nonnegative neutron coefficient admits one ten-second pulse with all the following properties.

* [Funded](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenuePaid.lean) gives absorbed gain strictly greater than 16.398 under the 50 keV launch allocation per initial electron and against the calibrated paid input. Fusion credit uses only the two plasma regions.
* At every \(0\le t\le10\), counting all helium heat deposited in space and only fusion events inside the outer plasma surface, the credit of 3500 keV per event covers the debit plus \(0.00004\,t\) keV per initial electron. The [unit conversion](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueReserve.lean) uses the actual initial count. This cumulative energy allowance gives no instantaneous ordering of input and output powers.
* The same [thermal path laws](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueContact.lean) give the exponential bounds on first contacts and their kinetic energy for every separated target, with closedness needed for the energy bound. Free neutrons can reach the target. These estimates cover the four thermal populations.
* The [integrated current](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOpeningCurrent.lean) is as small as requested. The dynamic field follows free propagation and the [cleared detector estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOpeningClearing.lean) leaves just the maintained coil contribution within tolerance.

## Two launch tests

Write \(W\) for the changed region in reference coordinates, \(D=(\Lambda W)^c\), \(N\) for the whole initial electron inventory in the code's normalized units, \(N_D\) for the nominal inventory on \(D\), and \(Y_D\) for its nominal ten-second yield. The tests are

\[
 16.398(50N)<17589Y_D,\qquad
 0.00004N+105000\Lambda^3|W|<0.0111 N_D .
\]

The first is [Surplus](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnTest.lean) from N-544. The coefficient 105000 is the global pointwise cap on the model heat meter. It pays for even the worst possible history in the entire collar. With the [number cap and small rim](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalBurnMargin.lean) of N-544, the additional [sufficient inequality](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueThin.lean) is
\[
 (0.00004 C+105000)|W|<0.01106 (V-|W|),
\]
where \(V\) is the density-weighted reference volume and \(C\) bounds the launch density in the modified region. [Charged.profitable](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueFamily.lean) verifies both conditions on sufficiently thin reference collars, with actual preparations available for sufficiently large width followed by sufficiently large dilation.

## Why the estimate starts at time zero

**Compiled Lean theorems.** Angular relaxation cannot converge uniformly at time zero to the radial reaction alone where the launch carries current. [The opening law](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOpeningLaw.lean) retains the launch evolving by angular diffusion alone, denoted by \(S_\alpha(t)\). Its angular average \(S_0^{\mathrm{rad}}\) is independent of time. If \(Y(t)\) is the local radial reaction, the [composite approximation](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOpeningComposite.lean)
\[
 Y(t)+S_\alpha(t)-S_0^{\mathrm{rad}}
\]
has uniformly small phase \(L^2\) error on the five charged slots, for every \(0\le t\le10\). On \(D\) the last two terms cancel. The unchanged region thus has [no time delay](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastOpeningNear.lean). On the full space after any positive delay, [all six source slots](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedReaction.lean) and the [fuel, product and emitted neutron energy readings](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastChargedReadings.lean) converge. The neutron distribution can continue to travel.

[The rate estimates](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueUniform.lean) hold simultaneously on every cut contained in \(D\). Their [integrals](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueInterval.lean) have error at most \(\eta(t-s)\) on every subinterval. [Monotonicity](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueInterior.lean) credits events on the unchanged part of the plasma. [The collar estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalRevenueCollar.lean) debits the missing heating. The nominal reserve on \(D\) is at least \(0.0111N_Dt\). The combined error on this credit is at most \(3501\eta t\), so the static strict inequality covers all positive times at once.

## The electric transient on a fixed launch

**Compiled Lean theorems.** Write \(U_f(t)\) for free Maxwell propagation, \(P(a,b)\) for the electric profile at deuteron and electron exposures, and \(P_\infty\) for the free-wave initial derivative. The [matched field](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveCharged.lean) is
\[
 U_f(t)+t\{P(\alpha_D t,\alpha_e t)-P_\infty\}.
\]
For high charged rates its error in the Maxwell state norm is bounded by \(\eta t\min(1,(\alpha_D+\alpha_e)t)\) simultaneously on the closed pulse interval. For every nonnegative choice of the six rates the same error and the error around the initial state plus \(tP\) are [bounded by \(Ct^2\)](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveUniform.lean), with \(C\) independent of the rates. The [SI version](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastWaveIncrement.lean) bounds the sum of the integrated squared electric residual and magnetic increment by \(Ct^4\). This last estimate alone need not resolve the leading quadratic coefficient for bounded rates.

## Scope

The threshold depends on the preparation and requested tolerances. No claim of an attainable rate or of a particular engineering size follows. High angular diffusion is the trapping mechanism in this limit. The allowance credits the prescribed gated reaction and controller. It does not prove local alpha deposition, blanket performance, a material boundary law, net electrical gain or kinetic stability for arbitrary weak solutions.
