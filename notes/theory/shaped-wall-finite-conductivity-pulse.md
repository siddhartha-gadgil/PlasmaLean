# Finite conductivity, a smooth plasma edge and a minimum pulse pressure

| Field | Value |
| --- | --- |
| ID | N-239 |
| Kind | Finite-time construction and operating exclusions |
| Addresses | G-1, G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-221, N-228, N-234, N-237, N-238 |
| Dependency requirement | Fix an admitted tilted state for the layer construction and a positive relaxed ideal gap for the passive liner estimate. The gain test specifies a separate thermal fuel history and a cycle energy ledger. |
| Produces | Finite-time bounds for liner displacement, an ordinary current-carrying kinetic pulse after geometric dilation, and a lower bound on the operating pressure needed for net electricity. |
| Status | Lean checks the energy and conductance inequalities, the magnetic divergence and current identities, and the gain exclusion using supplied empirical reactivity intervals. The Vlasov–Maxwell construction and the geometric liner estimates have manuscript proofs. |
| Last updated | 10 December 2026 |

A stable sharp interface in ideal magnetohydrodynamics leaves two physical questions. What carries the current across a layer of positive thickness, and how much does a real conducting liner slow interface motion over the pulse? For the N-238 geometry there are finite-time results for both questions. A third calculation sets a pressure below which even a loss-free 16-second thermal pulse cannot pay for startup heating. No common operating point has yet passed all three tests. [The tilted equilibrium](shaped-wall-tilted-sheet.md) · [Finite-time confinement and transport evidence](../reasoning/2026-12-10-finite-thermal-transport/README.md)

### Current carriers at a smooth edge

For each admitted small pressure, the magnetic endpoints on the tilted torus admit an exactly neutral, stationary relativistic Vlasov–Maxwell front in the tangent plane. Convolution with the momentum marginals of the other species gives every species the same relative density profile, even when their thermal pressure moments differ. All distributions reach smooth hot or empty plateaus at finite distances and the magnetic field has the prescribed jump across the layer. Centering the front makes the first normal moment of its carrier current vanish. [Construction and endpoint conditions](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-kinetic-layer.md)

Keep the field strengths, pressure and spectra fixed and dilate the device by a factor D. A relative primitive of the magnetic flux difference yields an exactly divergence-free initial field interpolating between the actual curved harmonic fields. For each fixed time T, the launch is close to the stationary slab on every causal neighborhood of the layer when D is sufficiently large. Smooth continuous dependence and local uniqueness then give a self-consistent, collisionless, nonreacting kinetic pulse on the curved device. A liner farther than the disturbed region receives zero particle flux on that interval. There is no numerical bound here on the required size. The reference four-metre, 16-second launch in N-238 was evaluated in prescribed fields and has its own assumptions. [Curved finite-time construction and local theory](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-curved-kinetic-pulse.md) · [Lean magnetic and time estimates](../../PlasmaLean/Design/TiltedKineticPulse.lean)

At launch the net particle current grows exactly as D times the seed current through a meridional cut, because centering cancels the curvature term in its area element. During the pulse Ampère circulation in the untouched exterior includes displacement current. If a current cap applies from launch, the unit-scale current and clearance already constrain the maximum achievable buffer. Increasing D alone can therefore fail to fit the current allowance.

### What a liner of finite conductivity can establish

For a fixed passive liner, let g be the relaxed ideal lower bound for the surface displacement energy. For any positive a below g the field coupling across the vacuum gap gives a finite penalty C in the surface energy estimate. With sheet conductance Σ, an initial displacement-energy reserve bounded by amplitude A₀, and an admissible upper amplitude Aₘ greater than A₀, a sufficient condition is

\[
                     \Sigma\log(A_m/A_0)\ \ge\ C T .
\]

This bounds surface displacement in the surface L² norm at *every time* from launch through T, including transients. It applies to regular perturbations of the linear, unforced sharp-interface model. The amplitudes use the same area normalization; a surface maximum or a wall strike requires separate control. A conductor of positive thickness has an analogous bound using a volume penalty and bulk conductivity. A passive oscillator example shows that the ideal gap alone cannot determine the conductance needed for an actual pulse. The device-specific gap, coupling, conductance and launch reserve have yet to be quantified. [Derivation for both liner models](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-resistive-pulse.md) · [Lean initial-value estimate](../../PlasmaLean/Theory/Stability/TiltedWallPulse.lean)

### A pressure and current floor for net electricity

Consider the 5 T reference, a full 16-second burn, common local Maxwellian fuel and electron temperatures between 1 and 100 keV wherever D–T burns, scalar pressure bounded by p, and startup charged at least the full stock of 3pV/2 in the same heated volume V. Credit all the D–T fusion energy at the stated electrical efficiency. The 61 supplied Bosch–Hale reactivity intervals give a common upper bound on reactivity divided by temperature squared. Integrating this pointwise bound allows density and temperature to vary in space and time. Given a product of heating and electricity-conversion efficiencies at most 0.20, positive net electricity requires **p above 46.79265 kPa** and **reference beta above 0.4704%**. Even at unit efficiency the pressure must exceed **9.35853 kPa**. This uses a full-startup ledger and the project's empirical reactivity enclosures. A sub-keV burning region or nonthermal fuel requires additional rate information. [Gain derivation, cold-edge extension and sources](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-pulse-gain.md) · [Lean reactivity, integration and export checks](../../PlasmaLean/Design/TiltedPulseGain.lean)

Where the N-238 small-pressure instability bound also applies, ideal stability at a four-metre minor length and 5 T together with positive net output requires more than **37.43412 kA** through the sheet's vacuum-side meridian at the specified efficiencies. The available stable pressure interval and its liner clearance have no certified dimensional endpoint. The smooth kinetic construction permits compact spectra and excludes reactions. Establishing a reacting operating point requires an actual pressure in the overlap, its current allowance and liner data, and a transport and power budget on that same state. [Sharp-sheet current floor](../reasoning/2026-12-10-shaped-wall-equilibrium/current-pressure-cone.md) · [Finite pulse objectives](../../PlasmaLean/Theory/Contract/PulseGain.lean)
