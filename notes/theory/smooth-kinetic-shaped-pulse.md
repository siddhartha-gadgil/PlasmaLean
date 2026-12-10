# A smooth plasma pulse on the shaped wall

| Field | Value |
| --- | --- |
| ID | N-227 |
| Kind | Finite-time smooth kinetic construction and operating exclusions |
| Addresses | G-1, G-2, G-8, G-10, Q-38, Q-39 |
| Depends on | N-220 for the vacuum winding surfaces, N-221 for the operational pulse, N-225 for the current-carrier obstruction, N-226 for the two-sign energy-only exclusion |
| Dependency requirement | Relativistic Vlasov–Maxwell with physically supported smooth particles and a stationary perfectly conducting wall. A reacting version additionally specifies a smooth binary D–T reaction channel. |
| Produces | A dilute positive-pressure finite-time construction, a guard-radius test for ordinary particles and a necessary density-duration product for absorbed gain |
| Difficulty | A static pressure-bearing equilibrium on the same smooth field, stability, verified absolute operating parameters and credible transport, reaction, deposition and component data |
| Status | The kinetic existence and perturbation arguments are analytic and have been independently reviewed. The angular-momentum cutoff, volume-reserve transfer and gain implication compile in the default library. |
| Lean evidence | Kinetic.angular_momentum_at_guard, cutoff_vanishes_on_collar, stays_inside_guard, FinitePulseTransport.of_profile_floors, volume_floor_of_density_error, FinitePulsePerformance.density_time_of_absorbed_gain |
| Audit evidence | Species-specific temperature scaling, smooth conductor compatibility, support bootstraps, density normalization and separate tests for actual current and frozen-time winding. Reaction model conserves charge eventwise. |
| Last updated | 10 December 2026 |

**A finite pulse permits regular time-dependent distributions that have no exact particle angular momentum on the shaped torus.** First fix a finite duration. On a straight cylinder, use particle energy and angular momentum to build a smooth thermal core with compact support and an empty collar next to the conducting wall. Species-dependent momentum widths allow deuterium, tritium and electrons to have the same central pressure temperature, for example 10 keV. The radial electrostatic and magnetic equations determine fields from the particle distributions. The construction requires a sufficiently small density scale.

Prepare the bent initial data using the cotangent momentum transformation, electric Gauss law and a closed magnetic-flux correction supported inside the tube. Over the specified duration, regularity of the Maxwell conductor problem and continuous dependence of the occupied characteristics keep the particles away from the wall for sufficiently weak bending and shaping. Estimates on \(f_s/\lambda\) keep relative density and temperature errors controlled as the density scale \(\lambda\) decreases. The allowable amplitude and density are unquantified. If the field must have both original irrational transforms throughout a collisionless pulse, fix a sufficiently small nonzero wall amplitude and its finite number of repeats, then reduce the density. The frozen-time field-line maps retain the two tori under the stated KAM margins. Their persistence at successive times is a magnetic geometry result. The characteristic estimate supplies particle confinement. [Kinetic construction, boundary data, order of limits and source review](../reasoning/2026-12-10-shaped-wall-equilibrium/smooth-kinetic-pulse.md)

The compiled guard-radius theorem gives a one-sided test in either charge sign. If the birth cutoff is \(G_+\), the angular momentum per charge changes at rate at most \(D\), the mechanical momentum per charge is at most \(U\) in magnitude, and the reference flux is at least \(B_*r^2/4\) in the collar, it suffices to have
\[
 G_++DT<B_*r_g^2/4-r_gU,\qquad 2U\le B_*r_g .
\]
An occupied orbit then stays inside \(r_g\) throughout the pulse. The actual field and torque estimates are required inputs. The integral budget theorem allows an energy or number-density error \(\delta\) to spend a reserve \(\delta\,\mathrm{Vol}(\Omega_r)\) on each control volume, including arbitrarily small interior volumes. Actual species balances and the resulting floors imply the finite-pulse transport clause. [Compiled support test](../../PlasmaLean/Theory/Kinetic/CylindricalSupport.lean) · [Control volumes and output goal](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

**What positive production means here.** Include a specified, energy-windowed D–T binary reaction, both incoming ion losses, charged alpha births and outgoing neutrons. Choose two initial momentum ranges of positive population on which the reaction rate is positive, and leave enough room for charged products. At fixed duration \(T\) on the straight cell the reaction count is \(\lambda^2TR_0+O_T(\lambda^3)\) with \(R_0>0\). Fixing a sufficiently small \(\lambda>0\) before reducing the bend preserves a strict positive yield. A macroscopic yield target, a wall deposition limit or a prescribed reactor density each needs a further quantitative test. This model omits ordinary Coulomb relaxation, turbulent losses and alpha slowing down. Neutron incidence at the material wall also requires time for flight. [Reaction model, fuel consumption and energy accounting](../reasoning/2026-12-10-shaped-wall-equilibrium/dilute-reacting-pulse.md)

If startup absorption is at least \(w\lambda V\) and the fusion energy is at most \(c\lambda^2VT\), a requested absorbed gain \(Q>0\) requires \(Qw\le c\lambda T\). The common volume cancels. Lean proves this directly from the finite-pulse goal with nonnegative sustaining input. Increasing the number of identical cells cannot remove this necessary condition. Proving a reacting history at small density and proving it at the density required by a fixed gain are different steps.

The sharp ideal equilibrium and this ordinary-carrier pulse have different fields. The static ideal stability result from N-224 and N-226 cannot certify the smooth kinetic field. Positive modeled production and wall avoidance also leave complete-cycle electrical output open.
