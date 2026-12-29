# Expansion and contraction of the magnetic core

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-512` |
| Title | Expansion and contraction of the magnetic core |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-508](circular-local-cauchy.md), [N-510](circular-translating-contact.md) |
| Dependency requirement | A corrected equilibrium, a positive shell pressure and positive material mass densities |
| Produces | An expanding or contracting inner sheet with a fixed exterior and a sharp condition on the adiabatic exponent for this motion |
| Difficulty | Research. A pressure jump and magnetic traction acquire different factors under dilation. |
| Status | Verified at exponent 4/3. The necessity theorem assumes a common affine dilation and translation near the inner surface at a single time. |
| Lean evidence | [existence](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyExistence.lean), [pulses](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyPulses.lean), [shape](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyShape.lean), [transverse](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyTransverse.lean), [solve_iff](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpSlice.lean) |
| Audit evidence | Circular and full checks at [52f4d638](https://github.com/siddhartha-gadgil/PlasmaLean/tree/52f4d638) covering 64,281 circular and 128,862 total project declarations. |
| Last updated | 2026-12-29 |

## A solution that changes volume

Let $D$ be the inner plasma, let $E$ include the shell, and fix the mass densities $\rho,\sigma>0$ at launch. [N-510](circular-translating-contact.md) allowed the sheet to translate. Here we prescribe

$$
  a(t)=1+kt,\qquad P_t(x)=a(t)x
$$

throughout the core and in an adjacent open shell collar. The [core state](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyCore.lean) is elementary. Acceleration vanishes, the Jacobian is $a^3$, the mass density becomes $\rho a^{-3}$, and the frozen magnetic field at a material label is $a^{-2}F(x)$. At adiabatic exponent $4/3$, pressure becomes $p a^{-4}$. Both contributions to stress carry the same factor. Each [marked magnetic torus](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyMarked.lean) is carried by the dilation, with its field-line transform unchanged.

The transition to rest needs a separate argument. In the shell start a smooth velocity equal to $kx$ near the inner boundary and zero near the outer boundary. [Uniform local evolution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorHomologyUniform.lean) agrees with the explicit solutions in collars by finite propagation. Pulling stress back to reference coordinates introduces the cofactor $a^2$, leaving the multiplier $a^{-2}$ in the core. [Weight the reference test](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyWeight.lean) by this number near the core and by one near the outside. The difference in weak work is now supported in the interior of the shell. The shell equation and the static equilibrium identity [cancel it](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyMomentum.lean). This avoids any separate prescription of the unknown traction on a moving interface.

## Detecting the motion

A single positive existence time works for all sufficiently small $|k|$ at the fixed reference densities. One can first choose the time and then make the launch cost and deformation small. At distinct times $s,t$ the [volumes](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyMeasure.lean) differ by at least

$$
  \tfrac34|k|\,|t-s|\,\mathrm{vol}(D).
$$

In particular no Euclidean isometry identifies the two cores when $k\ne0$. At a point $x_*$ of maximal radius the velocity is normal to the moving surface, and on a [whole parameter patch](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyTransverse.lean) its distance from the current tangent plane is at least $|k|\|x_*\|/2$. This rules out pure relabelling.

## Why the exponent is forced

Suppose that at just one instant both sides of the inner interface use $x\mapsto rx+c$ on a [common open collar](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpCollar.lean), $r>0$. Test weak momentum with fields supported in shrinking neighborhoods of the sheet. The inertial terms disappear as the volumes tend to zero, even if the accelerations are nonzero. Subtracting the magnetic multiple of the equilibrium identity isolates the pressure jump. [The surviving equation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpGamma.lean) is

$$
  \mu(p-q)r^2(r^{-3\gamma}-r^{-4})=0 .
$$

Thus a nonzero jump and $r\ne 1$ force $\gamma=4/3$. For the prepared motion with the interior equation already solved this condition is also [sufficient](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyJumpSlice.lean). A different law of deformation or different normal derivatives on the two sides can change the jump condition. The argument leaves these possibilities open.
