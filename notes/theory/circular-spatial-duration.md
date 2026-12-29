# Prescribed duration by enlarging the device

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-513` |
| Title | Prescribed duration by enlarging the device |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-510](circular-translating-contact.md), [N-512](circular-expanding-core.md) |
| Dependency requirement | Uniform local solutions at the chosen positive mass densities |
| Produces | Translation and radial motion on any prescribed finite interval in a vessel of suitable size |
| Difficulty | Research. Time dilation alone changes the inertial term relative to stress. Changing the length at the same rate restores weak momentum. |
| Status | Verified for suitably enlarged devices and specially prepared velocities. The required size has no engineering upper bound. |
| Lean evidence | [solution](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleSolution.lean), [energy_eq](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleEnergy.lean), [prescribed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleDuration.lean), [prescribed_radial](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleRadialDuration.lean) |
| Audit evidence | Circular and full checks at [52f4d638](https://github.com/siddhartha-gadgil/PlasmaLean/tree/52f4d638) covering 64,281 circular and 128,862 total project declarations. |
| Last updated | 2026-12-29 |

## Keeping the launch densities fixed

A local ideal solution on $[0,T]$ can be slowed at fixed size by changing the mass densities, as in [N-510](circular-translating-contact.md). There is another freedom in this existence question. Enlarge every length by $L>0$, including the vessel and the vacuum gap. Set

$$
 P^L_t(y)=L P_{t/L}(y/L),\qquad 0\le t\le LT .
$$

[The velocity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleMaterial.lean) is unchanged at corresponding labels. The acceleration acquires $1/L$, as does a spatial derivative of stress. The deformation gradient and its determinant are unchanged. No adjustment to either reference density is needed.

For [weak momentum](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleSolution.lean) pull each test $X$ back as $X(Lx)/L$. Its derivative is precisely $DX(Lx)$, and the factor in the acceleration term is accounted for by the test value itself. The remaining volume multiplier $L^3$ is common to all terms. The [test map](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleTest.lean) preserves admissibility at the interfaces. [Vacuum admissibility and minimization](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleVacuum.lean) pass between the two scales as well.

## The order of choices matters

Fix a requested time $S>0$. Choose the common reference time $T$ from the local theorem and take $L=S/T$. Choose the speed *after* prescribing the tolerances. The [kinetic energy](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleEnergy.lean) scales by $L^3$ and [Hausdorff distances](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleDistance.lean) by $L$. Thus a total energy allowance $\epsilon$ requires a reference allowance $\epsilon/L^3$. The local constructions admit arbitrarily small positive costs at the previously chosen $T$.

[Translation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleDuration.lean) works at every exponent $\gamma>1$. [Expansion and contraction](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionScaleRadialDuration.lean) take $\gamma=4/3$, with the physical dilation rate equal to the reference rate divided by $L$. Each construction gives a nonstationary solution for every sufficiently small nonzero admissible speed.

These results concern a family of vessels. They supply neither a numerical upper bound on the required size nor a positive minimum speed at fixed total energy. [N-514](circular-moving-comparison.md) instead holds the reference velocity nonzero as the length grows and tracks the energy per unit reference volume after dividing by $L^3$.
