# The first wave from the two pressure jumps

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-534` |
| Title | The first wave from the two pressure jumps |
| Kind | proof |
| Addresses | `G-1`, `G-4`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-527](circular-dilute-vessel.md), [N-532](circular-common-winding.md) |
| Dependency requirement | Compare the pressure traces and the Maxwell field of the same metered run |
| Produces | Equal strictly positive initial rates for the electric energy and the magnetic difference energy in the vessel |
| Difficulty | Research. Averaging the two traces of a discontinuous launch in the Maxwell energy space. |
| Status | Proved for each fixed dilation of at least one. Resolve the contribution of each sheet and the change in the full magnetic energy. |
| Lean evidence | [`Prompt.winding`](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptWinding.lean), [`MeteredRun.first_wave`](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptPulse.lean), [`MeteredRun.first_wave_si`](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptVessel.lean), [`Prompt.coefficient_pos`](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptPositive.lean), [`Prompt.power_bound`](../../PlasmaLean/Design/CircularMovingGraphMaxwellPromptMinimum.lean) |
| Audit evidence | Circular and full audits at [49a975a0be35c0e5d9d1e39b49f4dba35e344a24](https://github.com/siddhartha-gadgil/PlasmaLean/tree/49a975a0be35c0e5d9d1e39b49f4dba35e344a24) for 71,874 and 136,455 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## What happens at release?

At the equilibrium the magnetic field jumps across two current sheets. The initial kinetic populations have zero mean velocity and the released equations prescribe no sustaining sheet current. A small volume fraction affected by the resulting disturbance can conceal a large local response. What does a fast energy measurement see?

Fix the winding and the length dilation $\Lambda\ge 1$. Write $D$ for the resulting physical vessel, $\varepsilon$ for the permittivity and $\mu_{\rm SI}$ for the physical permeability. Lean gives the right limits

$$
\lim_{t\downarrow0}\frac{\varepsilon}{2t}\int_D|E(t)|^2
=\lim_{t\downarrow0}\frac{1}{2\mu_{\rm SI}t}
 \int_D |B(t)-B(0)|^2
=\frac{U\Lambda^2}{4}
 \sum_{j=1}^2\int_{\Sigma_j}|[B_*]|^2\,dS .
$$

Here $U$ is the joule conversion, $B_*$ the normalized reference field and $\Sigma_j$ its two corrected sheets. Common smooth contributions cancel in the jumps. The second integral measures how much the field has changed. To compute the change in total magnetic energy one must also include the cross term with $B(0)$.

## Why this limit is local in time

The wave group pairs opposite directions. The regular bulk derivatives cancel, and the half-space average of the normal speed leaves an integral over the sheets. Smooth measurements recover both one-sided traces by transverse approach. The nonlinear volume current is essentially bounded in the energy space at fixed size, hence contributes at most order $t$ in norm. The initial disturbance itself has norm of order $\sqrt t$.

All of this change still lies inside the vessel at sufficiently early times. The size of this time interval can depend on the winding. The calculation does not require isolation from the wall for a full ten seconds.

## A field cap forces a signal

Use the units of the reference pressure equations. If $s$ is permeability times the positive pressure drop, and $M$ bounds the magnetic magnitude on the lower-pressure side, the squared magnitudes differ by $2s$. Thus $M^2\ge 2s$ and

$$
|[B_*]|\ge M-\sqrt{M^2-2s}\ge s/M.
$$

Parallel traces with larger magnitude $M$ attain the first inequality at a point. Realizing those traces simultaneously around a whole torus is a separate design question. Compactness supplies finite caps for each winding and each corrected surface has positive area. Both slopes are therefore strictly positive.
