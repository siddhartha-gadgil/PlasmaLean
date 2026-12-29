# Linear ideal stability of the measured launch

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-528` |
| Title | Linear ideal stability of the measured launch |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-525](circular-dilute-equations.md), [N-527](circular-dilute-vessel.md) |
| Dependency requirement | Positive adiabatic coefficient and mass densities, the fixed conducting wall and the specified finite-energy ideal displacement class |
| Produces | A unique global physical weak linear solution at the measured equilibrium with conserved energy |
| Difficulty | Research. Changing the mass norm and pressure while keeping the magnetic units physical. |
| Status | Lean verifies the common physical launch and all classical test motions. Control the time-dependent response to actual transport. |
| Lean evidence | [`Dilute.Whole.linear`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealLaunch.lean), [`WallLinear.Dilated.Physical.stable`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealStable.lean), [`WallLinear.Dilated.Physical.realize`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealMotion.lean), [`WallLinear.Dilated.Physical.weak_scale`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealWeak.lean), [`WallLinear.Dilated.Physical.unique`](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteIdealGroup.lean) |
| Audit evidence | Circular and full audits at [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f27910) for 69,871 and 134,452 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## Matching the equilibrium

The magnetic field and pressure in the fixed-wall energy principle must be those of the measured pulse at release. The Maxwell representative at time zero has the specified winding and two sheet traces. Its stress agrees almost everywhere with the launch pressure times the identity. The two zone pressures are $512696.52288/a^2$ and $461426.870592/a^2$ Pa. Magnetic strength scales as $1/a$, so the ratio of integrated pressure to magnetic energy retains its positive reference value.

## The second variation

Let $V$ denote the completed space of ideal displacements at the physical length $L$ before the change of mass. Write $j$ for the displacement into the mass space and $Q$ for twice the potential energy there. For positive reference mass densities $r,s$ use $r/a^2,s/a^2$. The embedding becomes $j/a$. The actual ideal form, including both interface terms and the minimizing vacuum response at fixed flux, becomes $Q/a^2$. The pressure terms give this factor directly. In the magnetic terms, dilation of the field acts twice.

In Lean the amplitude index for this last calculation is $\epsilon_0/(a^{-1})^2$. Its magnetic unit is exactly the physical launch strength and its auxiliary permeability is $\mu_0/a^2$. Dividing the form by $a^2$ restores $\mu_0$. The final energy uses the physical permeability throughout. This intermediate index has a different role from the auxiliary permittivity in the construction of the kinetic solution.

## Evolution

For physical mass-weighted velocity $y$, evolve $(x,ay)$ by the original linear solution operator and divide its velocity component by $a$. Against each classical test both scalar equations transform by the same factor. The converse follows by multiplying back. Density of the classical core and injectivity of the embedding are preserved.

This gives a strongly continuous linear group and uniqueness among continuous weak solutions. The conserved quantity is $\|y\|^2+Q(x)/a^2$. It controls kinetic energy, three magnetic variations, both compressions and both normal heights. The coefficient in the squared height estimate grows by $a^2$. The mass displacement can drift by at most the square root of this conserved quantity times elapsed time. Neutral motion remains possible.

The theorem concerns unforced linear ideal perturbations of the release equilibrium. The later reacting Maxwell pulse has separate field and stress estimates in [N-527](circular-dilute-vessel.md). Its evolving field is not assumed to follow this linear group.

**Follow-up, 29 December 2026.** [N-532](circular-common-winding.md).
