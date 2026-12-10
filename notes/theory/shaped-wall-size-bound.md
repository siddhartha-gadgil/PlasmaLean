# The prescribed shaped wall requires over a billion repeats

| Field | Value |
| --- | --- |
| ID | N-229 |
| Kind | Necessary geometric bound and finite-pulse inventory bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 for the wall, N-221 for pulse accounting and N-227 for the dilute comparison |
| Dependency requirement | The original wall coefficients and repeat law. The volume estimate uses an injective toroidal chart with longitudinal mean radius one at each angle. |
| Produces | A necessary reference aspect ratio, a vessel volume floor and a thermal inventory bound for a specified hot volume fraction |
| Difficulty | Realizing all criteria on the remaining unrestricted-size wall or replacing the wall by a more compact construction |
| Status | Original Fourier intervals replayed independently. Pointwise and integral consequences are formalized in Lean. |
| Lean evidence | ShapedWallSize.nominal_point_repeats, nominal_repeats, radialVolume_tangent, radialVolume_average and thermal_startup_floor |
| Audit evidence | Two point evaluations and a Fourier bound. Checked the cosine normalization, centerline length per repeat and full-device thermal inventory. |
| Last updated | 10 December 2026 |

**Every embedded wall with the N-220 coefficients and repeat law needs at least 1,013,916,310 repeats.** This excludes smaller reference aspect ratios for every choice of magnetic field and pulse duration. The only physical requirement used for the count is a nonnegative wall radius. [Original wall](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Pointwise and Fourier proofs](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-size-obstruction.md)

Write the dimensionless radius as \(1+\epsilon h+\epsilon^2 k\) and the count as \(N=\lceil2^{-37}/\epsilon^2\rceil\). At \(\tan(\theta/2)=1/19\), \(\tan(s/2)=85/79\), the original coefficients give \(h\le110664958\) and \(k\le-140657966128602994357\). A nonnegative radius then requires \(y^2+110664958y-140657966128602994357\ge0\) at \(y=1/\epsilon\). At \(y=11804727715\) this increasing polynomial has value \(-6531962162\), giving the stated lower bound on the count. The exact rational checker supplies the two wall values as intervals. Lean proves their implication for every positive amplitude. Allowing an additive error of one percent of the reference minor radius at that point still requires more than a billion repeats. [Coefficient replay](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/wall_size_obstruction.py) · [Lean theorems](../../PlasmaLean/Design/ShapedWallSize.lean)

The major radius is \(N\ell\) for reference minor radius \(\ell\). Integrating the toroidal volume element and using the longitudinal mean radius at each poloidal angle gives \(V\ge2\pi^2N\ell^3\). At \(\ell=1\) m, the major radius exceeds one million kilometres and the vessel volume exceeds \(2.0013\times10^{10}\) m³. The major radius divided by the largest minor radius still exceeds 470 million. Using the volume-equivalent minor radius raises that lower bound to 985 million. [Dimensional and aspect-ratio conventions](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-size-obstruction.md)

For illustration, suppose one percent of the physical volume simultaneously contains fuel ions and electrons at number densities of at least \(10^{20}\,\mathrm m^{-3}\) each (total ions and electrons counted separately) and temperatures of at least 10 keV. At \(\ell=1\) m the stored thermal energy exceeds **96.1 TJ**. Supplying this energy from cold in 100 s requires over **0.961 TW** of mean delivered heat from all sources. Size, hot fraction and operating state are explicit choices in these dimensional examples. The unrestricted-size case with an alternative smooth magnetic field remains open. [Volume, units and pulse assumptions](../reasoning/2026-12-10-shaped-wall-equilibrium/vessel-pulse-inventory.md) · [Finite-pulse contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)
