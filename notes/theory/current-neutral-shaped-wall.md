# Opposing current sheets on the prescribed shaped wall

| Field | Value |
| --- | --- |
| ID | N-224 |
| Kind | Construction, conditional stability argument and pressure exclusion |
| Addresses | G-1, G-2, G-4, G-8, G-10, Q-30, Q-39 |
| Depends on | N-220 for the repeated wall, averaging and invariant-circle result, N-221 for the adopted pulse criteria, N-222 for the two-sheet cylinder and N-223 for the toroidal force obstruction |
| Dependency requirement | Fixed perfectly conducting wall, weak piecewise-smooth ideal equilibrium, harmonic fields with specified periods. Continuation uses smooth free-boundary dependence and the fixed-device KAM estimates. |
| Produces | A proposed equilibrium with exactly cancelling toroidal current, two exact irrational transforms and nonnegative ideal second variation on the same parameter branch. Conditional pressure, thickness and individual-current exclusions. |
| Status | Analytic construction under the hypotheses in the companion proofs. The limiting rotation and pinning inequalities have a rational replay. Scalar pressure and thickness bounds compile in the default library. |
| Difficulty | Controlling the physical pulse at finite layer thickness, including thermal particles, two intense internal currents and magnetic diffusion in the wall |
| Lean evidence | NeutralizedSheets.core_pressure_current, excludes_core_pressure, outer_translation_floor, core_pressure_thickness, core_pressure_quadratic, reference_thin_layer_excluded, normalized_beta_mono, reference_thickness_interval |
| Audit evidence | Independent Hessian sign and neutral-mode checks, positive-series enclosures and a zero-coupling limiting check in the replay |
| Last updated | 10 December 2026 |

Two opposing current sheets remove the net-current obstruction of N-223. They also introduce a new force-balance problem. Bending a centered pair produces a transverse force. A small eccentric displacement lets the imposed three-dimensional wall field exert a compensating force. Whether that displacement is restoring depends on the coupling between the two interfaces. Choosing the coupling to preserve the original winding profile can give a negative restoring coefficient.

## One branch with both twists and positive translation stiffness

Normalize the wall radius and common core and exterior guide strength to one. Fix the outer interface radius \(b=0.999\). The straight reference has eccentric core radius \(a=b-\delta\), an axial core field, a purely azimuthal middle field \(K/r\) about the displaced center, and an axial vacuum exterior. The two enclosed toroidal currents are equal and opposite. In physical units with guide field \(A\), pressure continuity gives

\[
 2\mu_0 p_c=K^2(a^{-2}-b^{-2}),\qquad
 2\mu_0 p_s=A^2-K^2/b^2 .
\]

Choose \(K^2=10\delta\) in normalized units. A rational computation with all 26 wall harmonics gives the limiting common-translation coefficient in \([5.0465,5.2894]\,10^{18}\) in the wall packet's normalization. The physical restoring form carries a further factor of the squared wall amplitude. The angular mean of the interfacial response is free and is included in this calculation. The same coefficients give the following strict brackets for the limiting rotation in turns per device circuit.

| Core collar | Rotation at lower radius | Rotation at upper radius | Target |
| --- | --- | --- | --- |
| \([25/32,13/16]\) | [0.102214, 0.102347] | [0.286827, 0.287213] | \(\sqrt2/8\) |
| \([53/64,27/32]\) | [0.485132, 0.485797] | [0.825720, 0.826872] | \(\sqrt2/2\) |

Choose a sufficiently small positive thickness, fix it, and then take a sufficiently small nonzero wall amplitude on the N-220 sequence. The center force has a simple zero with displacement \(O(\delta)\). Interior averaging and the invariant-circle argument transfer the two target rotations to that eccentric branch. The stability argument projects out the frozen axial flux and includes every full-device Bloch sector, including wavelength comparable to the total toroidal length. It yields nonnegative ideal second variation with a perfectly conducting wall under the stated interface and regularity assumptions. Bulk displacements of zero energy can remain. These are analytic arguments. The checker certifies the limiting coefficients independently of those continuum steps. [Eccentric equilibrium](../reasoning/2026-12-10-shaped-wall-equilibrium/eccentric-response.md) · [Thin-layer transfer](../reasoning/2026-12-10-shaped-wall-equilibrium/neutral-winding.md) · [Interval proof and replay](../reasoning/2026-12-10-shaped-wall-equilibrium/pinning-winding-screen.md) · [All-period ideal energy and assumptions](../reasoning/2026-12-10-shaped-wall-equilibrium/eccentric-stability.md)

## What the pressure law requires

If \(I\) is the current enclosed between the sheets, then
\[
8\pi^2 a^2b^2p_c=\mu_0 I^2(b^2-a^2).
\]
Consequently an individual sheet-current cap can exclude an operating point even when the total current is exactly zero. Nonnegative pressure in the intervening region also implies \(2\mu_0p_c a^2\le A^2(b^2-a^2)\). At 5 T and a core pressure of 320.435 kPa or more, a middle annulus of thickness at most 1.5% of the core radius fails this necessary condition. This conclusion is independent of a sheet-current cap.

For the coupling 10 construction the normalized core beta is \(10\delta[(b-\delta)^{-2}-b^{-2}]\). It vanishes quadratically as the thickness tends to zero. On the reference beta interval \([0.03221,0.03222]\), Lean puts the required thickness strictly between 0.0388 and 0.0389 of the wall radius. The thin-layer existence argument supplies no numerical upper bound on its admissible thickness. It cannot certify that operating pressure. [Compiled pressure and thickness bounds](../../PlasmaLean/Theory/Equilibrium/NeutralizedSheets.lean)

The two collars have moved relative to N-220. The original mirror-well and thermal population results require a fresh test on this field. A common duration, species distributions, deposited heat, fueling, wall loads and an output target are still needed for C2 and C5. The one-sheet passive-wall rejection in N-223 used a different current distribution. A realistic wall response for the neutral pair requires its own stability calculation. [Adopted finite-pulse contract and literature](../reasoning/2026-12-10-finite-thermal-transport/README.md) · [One-sheet operating exclusion](shaped-wall-operating-exclusion.md)
