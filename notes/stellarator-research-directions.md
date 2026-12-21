# Four research directions for stellarators

Two of the four directions can be turned into fairly systematic research programmes with concrete deliverables in modest time. The other two contain substantially more open-ended problems.

I would distinguish obtaining a **new mathematical result** from constructing a **physically satisfactory stellarator**. The former is considerably more predictable.

## 1. Assessment of the four directions

| Direction | Open-endedness | First substantial result | Confidence |
|---|---|---|---|
| Quantitative rigidity | Low–medium | 2–5 days | High |
| Selective omnigeneity | Medium | 3–7 days | High for mathematical results |
| Geometric optimization | High | 1–3 weeks | Moderate |
| Inverse design through realizable currents | Medium–high | 1–2 weeks | Moderate for approximation theorems |

These are rough estimates for sustained agent-assisted research, including checking arguments and formalizing the central mathematical results.

## 2. Quantitative rigidity — the most predictable

The new exterior rigidity theorem gives us an unusually strong starting point. Furthermore, the updated repository already contains pointwise quantitative rigidity, sharp matrix constants and a certified example.

There is a natural sequence of increasingly strong results.

1. Derive local lower bounds on the quasisymmetry defect from field derivatives.
2. Extend these to regional integral and supremum bounds.
3. Obtain explicit dependence on coil clearance, current and field strength.
4. Establish compactness for a suitable class of admissible coil systems.
5. Deduce a uniform positive symmetry defect when a prescribed amount of rotational transform is required.
6. Investigate sharpness by constructing nearly extremal examples.

Steps 1–2 already have substantial foundations in the repository. Steps 3–5 have a plausible proof strategy using elliptic estimates, compactness and the exterior rigidity theorem.

The difficult part is obtaining **physically meaningful constants**. Qualitative compactness might give a positive lower bound that is extraordinarily small.

There is a credible mathematical paper here even if the last step proves difficult.

[Existing rigidity assessment](theory/period-rigidity-assessment.md) · [Sharp matrix theorem](../PlasmaLean/Theory/Fields/RankSharpGeneral.lean)

## 3. Selective omnigeneity — the most promising constructive programme

This is the direction I would prioritize for finding stellarators.

Helander's paper suggests replacing a difficult global geometric condition by a deliberately chosen distribution of confinement quality across particle classes.

The central object is the bounce action

$$
J(\psi,\alpha,E,\mu)
  =\oint \sqrt{2m(E-\mu B)}\,dl.
$$

Instead of requiring $\partial_\alpha J=0$ everywhere, prescribe bounds depending on energy, pitch angle and flux surface.

### A concrete research plan

| Stage | Deliverable |
|---|---|
| A | Classify one-dimensional magnetic wells with prescribed partial omnigeneity using Abel inversion. |
| B | Construct explicit analytic and smooth families with independently controllable deeply and shallowly trapped populations, identifying compatibility constraints. |
| C | Impose the maximum-$J$ condition simultaneously on selected populations. |
| D | Derive finite-time radial excursion and loss bounds from the action defects. |
| E | Connect these bounds to simplified ambipolarity and thermal transport equations. |
| F | Investigate which resulting well families can be realized by Euclidean magnetic fields. |

Stages A–D are comparatively well structured. The repository already has considerable machinery for Abel inversion, quantitative stability and finite-time confinement.

Stage F is the genuine research frontier. An abstractly admissible collection of magnetic wells need not arise from a divergence-free Euclidean magnetic field with the desired topology.

I would expect useful results even if realization remains incomplete.

[Helander assessment](theory/helander-positive-er-assessment.md) · [Existing inverse theory](../PlasmaLean/Theory/Kinetic/MirrorSublevelInverse.lean)

## 4. Geometric optimization — more exploratory

The Goodman papers provide several geometrically meaningful objectives.

- Approximate quasi-isodynamicity.
- Maximum-$J$ behaviour.
- Reduced flux-surface compression.
- Favourable magnetic curvature.
- Controlled magnetic shear.
- MHD stability.
- Coil feasibility.

A systematic mathematical project would derive the first and second variations of these quantities under deformations of a magnetic configuration.

One could then investigate whether their gradients admit a common improving direction. A separation theorem could provide either such a direction or an obstruction expressed as a positive combination of the competing objectives.

This would produce a useful **local theory of simultaneous stellarator optimization**.

The global problem remains difficult because the constraints are nonlinear, some objectives depend on complicated kinetic equations, and the feasible region may be disconnected.

## 5. Inverse design — manageable after restricting the target

There is a classical mathematical route through harmonic approximation, potential theory and the Biot–Savart operator.

A plausible programme would proceed as follows.

1. Start with a prescribed vacuum field on a solid torus.
2. Represent it using a current distribution on an enclosing surface.
3. Approximate that distribution by finitely many closed coils.
4. Obtain explicit $C^k$ bounds on the field error.
5. Transfer magnetic surfaces, rotational transform and confinement estimates using perturbation theory.
6. Bound coil complexity, separation and current requirements.

The repository already contains machinery for coil perturbations, polygonal coils, thick coils and KAM certificates.

The first four stages look manageable in restricted geometries. The interesting difficulty is preserving the required physics with a **practical number of geometrically reasonable coils**.

## 6. My recommendation

I would pursue three coordinated projects in parallel.

| Project | Objective | Approach |
|---|---|---|
| **A. Rigidity** | Determine what is impossible | Quantitative exterior rigidity and compactness |
| **B. Construction** | Determine which confinement properties are sufficient | Selective omnigeneity, Abel inversion and finite-time transport |
| **C. Realization** | Determine which mathematical constructions can be built | Surface currents, harmonic approximation and discrete coils |

Geometric optimization would connect these projects once we have suitable candidate families.

The particularly attractive possibility is to develop a mathematical theory that answers three successive questions.

$$
\boxed{
\text{Which wells suffice?}
\;\longrightarrow\;
\text{Which fields realize them?}
\;\longrightarrow\;
\text{Which coils generate those fields?}
}
$$

**For a modest, relatively predictable research effort, I would start with A and B simultaneously.** A offers the strongest prospect of a rigorous theorem on a short timescale. B offers the strongest prospect of discovering genuinely new stellarator constructions.
