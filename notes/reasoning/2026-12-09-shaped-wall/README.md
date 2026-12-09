# An annular magnetic well in a shaped, filled Euclidean torus

| Field | Value |
| --- | --- |
| ID | N-220 |
| Kind | Construction and obstruction |
| Addresses | G-1, G-8, G-10, Q-34, Q-39, Q-40 |
| Depends on | N-32, N-50, N-213, N-218, N-219 |
| Dependency requirement | Physical Euclidean Hodge star and period, smooth elliptic Neumann estimates, an exact area-preserving invariant-circle theorem, and the static collisionless particle equations. |
| Produces | A single filled wall with winding and trapped thermal births between two magnetic surfaces; limits on aspect ratio, omnigeneity and bulk thermal retention. |
| Difficulty | The absolute amplitude range depends on elliptic and invariant-circle constants. |
| Status | Complete informal construction and obstruction proofs. Integer interval arithmetic certifies the finite Fourier choices in the degree-five example. A standalone Lean theorem checks the guiding-centre escape inequality. |
| Lean evidence | `PlasmaLean.Kinetic.WallEscape.littlejohn_residence_quadratic` and six companion theorems checked separately against the project library. |
| Last updated | 9 December 2026 |

> Follow the most promising approach of shaping the wall and solving for its Euclidean magnetic field till you find a solution or obstruction.

The primary question is whether one prescribed wall and its ordinary, period-normalized Euclidean Neumann vacuum field can give both rotational transform on nested magnetic surfaces and a population of true guiding centres confined between them. A second question concerns the limitation on this procedure close to a round torus at fixed size and field. This follows N-218, N-219, G-1, G-10 and Q-39. The shape and integral curves are physical Euclidean objects in the untwisted circular bending frame. Kinetic claims use static, zero-electric-field collisionless Littlejohn dynamics. The scope is magnetic and particle confinement.

Modes are autonomous problem solving with an informal proof and targeted Lean checks of quantitative consequences. The decisive comparison is between the scale of the return map on the actual filled wall, the allowed change in the local magnetic derivatives and the physical location of the trapped population relative to both tori.

## Result

The wall is \(r=a+\epsilon h+\epsilon^2 k\) in each repeated cell. Its period-normalized Euclidean vacuum field has two nested magnetic tori with nonzero physical transform, and a local energy barrier between them confines an open set of thermal guiding centres for all time. At reference minor radius one, the degree-five prescription places the well near radius one half. The transforms are \(\sqrt2/8\) and \(\sqrt2/2\). For fixed temperature the whole-device trapped fraction is at least \(c\epsilon^2\). Both tori, every repeated pocket and the particles belong to the same field. The inverse-square growth in the required cell count has a matching lower bound in the stated class of small smooth repeated-wall deformations. [Construction and proof](05_final_manuscript.md) · [Aspect-ratio obstruction](aspect-obstruction.md)

A regular invariant surface through a strict three-dimensional Morse minimum cannot be exactly omnigenous: on two nearby lines its marked bounce actions at the same energy have ratio tending to one half. At fixed size, field strength, species and temperature, a different obstruction gives at most \(O(\delta^6)\) all-time Maxwellian survival in the guiding-centre model along smooth wall families approaching a torus of revolution. These restrictions leave substantial radial trapping possible on the growing-radius family. [Action obstruction](morse-action-obstruction.md) · [Fixed-size escape and full Lorentz comparison](omnigenous-wall.md)

| Evidence or extension | Location |
| --- | --- |
| Fixed degree-five frequencies, interpolation and physical wall | [Packet certificate](packet-certificate.md), [standard-library replay](computations/finite_packet.py) and [wall coefficient exporter](computations/wall_fourier.py) |
| Actual repeated bounces and thermal launch cuts | [Bounce theorem](annular-bounces.md) |
| Independent argument with exact prescribed derivatives | [Symmetric Hodge wall controls](combined-helical.md) |
| Filled Hopf boundary rotation at fixed thin aspect ratio | [Thin-wall calculation](filled-rotation.md) |
| Wall-strength contrast on every smooth magnetic boundary | [Virial inequality](wall-strength.md) |
| Lean statement, deductions, checks and scope | [WallEscape.lean](lean/WallEscape.lean) and [verification log](log.md) |
