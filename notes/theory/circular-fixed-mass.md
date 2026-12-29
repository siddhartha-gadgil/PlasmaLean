# Uniform interior motion at fixed mass densities

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-509` |
| Title | Uniform interior motion at fixed mass densities |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-504](circular-interior-evolution.md), [N-508](circular-local-cauchy.md), [N-494](circular-unified-pulse.md) |
| Dependency requirement | Smooth compact launch in an interior ball of a corrected equilibrium with positive core pressure |
| Produces | A uniform local stability statement within an eighth-order velocity bound, plus compressive examples preserving the two marked magnetic tori |
| Difficulty | Research. The Cauchy problem has to reproduce the exact equilibrium throughout the collar, including the divergence constraint. |
| Status | Verified in Lean. The positive local interval is common within the launch class. Both pressure surfaces remain fixed in this result. |
| Lean evidence | [stable_family](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyDevice.lean), [exists_motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorExistence.lean), [Device.active](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorActiveAxis.lean), [ten_second_motion](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDevice.lean) |
| Audit evidence | Circular and full checks at [3f5141d4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3f5141d4) covering 62,861 circular and 127,442 total project declarations. |
| Last updated | 2026-12-29 |

## A uniform time for a class of launches

Let a closed ball of radius $5R$ about $x$ lie in the open core. Keep the equilibrium, both mass densities and $\gamma>1$ fixed. Give the core a smooth velocity $V$ with support inside the ball of radius $R$. Assume

$$
 \sum_{|w|\le8}\sum_{i=1}^3\int |D_w V_i|^2\le L .
$$

One positive time works for the entire class. [The stability theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyDevice.lean) gives convergence to the equilibrium in velocity, relative density and magnetic field, uniformly in space and time through spatial derivatives of order four, as the initial kinetic cost tends to zero in this class. The high-order bound matters. Small kinetic energy alone allows arbitrarily rapid oscillation.

## Localization and the divergence constraint

Use the state $u=(n-1,V,B)$, where $n$ denotes density relative to the reference value $\rho$. On the physical window the equations are

$$
 \begin{aligned}
 D_t n&=-n\,\operatorname{div}V,\\
 \mu\rho nD_t V+\mu\nabla(p n^\gamma)&=(\operatorname{curl} B)\times B,\\
 D_t B&=(B\cdot\nabla)V-B\operatorname{div}V .
 \end{aligned}
$$

Here $D_t=\partial_t+V\cdot\nabla$. The [diagonal metric](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDMetric.lean) has blocks $\mu p\gamma n^{\gamma-2}$, $\mu\rho n I$ and $I$. The off-diagonal coefficients of the weighted system are transposes. Smooth clipping of the density, equal to the identity near one, ensures uniform positivity everywhere. A common spatial cutoff in all the matrices preserves symmetry.

The equilibrium field is smooth in the open ball by the [local harmonic argument](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDAnalytic.lean). Multiply it by a compact smooth cutoff. The localized field need only have zero divergence where the solution is read back into the plasma. Apply [N-508](circular-local-cauchy.md). The launch energy is [exactly](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyEnergy.lean) a fixed contribution from the extended magnetic field plus $\mu\rho$ times the displayed sum. The time interval can thus be chosen before the velocity in the class.

The [cone comparison](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDCollar.lean) with the static solution gives exact agreement across a collar, uniformly for short times. Shrink the interval once to keep the density in its unclipped regime. Differentiating induction gives
$\partial_t\operatorname{div} B+\operatorname{div}(V\operatorname{div}B)=0$.
The [particle equation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorMHDSolenoidal.lean) keeps this scalar zero in the physical region. Extending by rest now gives the actual device equations, with no change in boundary work.

The initial kinetic bound implies uniform smallness of the launch velocity within this class. A high value at one point would, by the common Lipschitz bound, force comparable values throughout a ball of controlled radius. The [continuity theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorFamilyStability.lean) then gives the uniform field conclusion by compactness in space and time and exact agreement outside the active region.

## What actually moves

At any given point of the open core, a smooth bump can give both nonzero velocity and nonzero velocity divergence at launch. [The particle estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionDilationRates.lean) controls the displacement and density change between every two distinct times on a small interval throughout a ball.

Choosing the patch inside the smaller marked magnetic torus protects a neighborhood of both tori. There the density is unchanged and the magnetic field agrees exactly with its initial value. [Every poloidal current test](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorTori.lean) and both rotational transforms persist. A positive kinetic floor on the interval can coexist with an arbitrarily small upper bound.

[One reference winding](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionInteriorDevice.lean) supports both this ideal experiment and the kinetic experiment of N-494. They use different evolutions. The [translating interface construction](circular-translating-contact.md) allows the inner pressure surface to move.
