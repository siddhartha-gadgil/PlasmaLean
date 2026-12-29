# A starting motion that passes every first-order test

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-529` |
| Title | A starting motion that passes every first-order test |
| Kind | proof |
| Addresses | `G-4`, `G-8`, `Q-28` |
| Depends on | [N-521](circular-launch-compatibility.md) |
| Dependency requirement | The fixed-wall ideal geometry, smooth angular coordinates, positive pressure weight and the regularity and positivity hypotheses specified below |
| Produces | A unique scalar divergence correction on the outer sheet and local realizations for similarities |
| Difficulty | Research. Differentiating a moving minimizing field against low-regularity boundary tests. |
| Status | Lean checks the finite-test obstruction, representation and corrected nonzero launches. Prove higher compatibility and existence on a time interval. |
| Lean evidence | [`LaunchTest.finite_obstruction`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOmission.lean), [`LaunchTest.representation_five`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier.lean), [`LaunchTest.reaction_five`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormalDensity.lean), [`LaunchTest.all_modes_one`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAllModes.lean), [`LaunchTest.complete_jet`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRealized.lean), [`LaunchTest.affine_jet`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNonzero.lean), [`LaunchTest.field_five`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace.lean), [`LaunchTest.stretch_five`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace.lean), [`LaunchTest.period_criterion`](../../PlasmaLean/Design/CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellHodge.lean) |
| Audit evidence | Circular and full audits at [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f27910) for 69,871 and 134,452 project declarations respectively. |
| Last updated | 2026-12-29 |

## Claims and evidence

The following results are compiled Lean theorems in the default library. The model assumptions and remaining questions are given with each result.

## What a finite family misses

[N-521](circular-launch-compatibility.md) shows that testing the initial motion against itself can miss a first-order obstruction. Even adjoining a preassigned finite collection of $C^2$ independent tests is insufficient. Under the wall hypotheses, $\mu>0$, ordered pressures, positive densities, $\gamma>1$ and positive strain weight, one can prescribe the surface motion, satisfy those tests, the exact diagonal condition and all the scalar inequalities, and fail a further test. No solution on a connected nontrivial interval through zero then reproduces both that surface velocity and that surface divergence.

The construction takes the span of the finitely many normal traces, including the given motion. Choose a smooth normal speed outside their span. There is a continuous linear test of the enlarged finite-dimensional space vanishing on the first span but detecting the extra speed. A localized change to the transverse derivative of the initial velocity supplies the missing freedom.

## Representing the vacuum term

Pull the moving gap back to the fixed gap and vary both the material chart and an angular relabeling. Differentiating the translated test itself would ask for derivatives beyond those available. Instead, keep its gradient fixed and differentiate the bounded linear functional acting on that gradient. The exterior work varies $C^{13}$ for the joint $C^{14}$ charts used here. Taking the derivative in the material parameter leaves twelve angular derivatives. A bounded lift of a scalar angular test costs only its value and first derivative.

Applying the translated functional to Fourier modes gives enough summability for a $C^5$ density. Approximation extends the identity to every $C^2$ periodic test. Componentwise reconstruction gives a vector density, and projection gives the normal density. The proof also controls the equilibrium pressure weight even though the ambient field was only assumed $C^1$.

## Recovering the shell field

The local magnetic stretching term needs the vector field itself on the interface. The normal pressure alone determines only its squared magnitude. A second application of the angular argument works in the shell. Period preservation gives a fixed pairing of the transported fields in the pulled-back metric, even when the two fields come from different parameter values. In the resulting closed space of differences the metric equation controls the volume field in $L^2$. Stokes' formula represents its tangential boundary value by a volume integral against a curl. Applying the same Fourier argument to that functional gives a $C^5$ trace of the middle field. Hence every $C^{14}$ reference velocity supplies a $C^5$ magnetic stretching term.

## What to prescribe

Fix a $C^{14}$ reference velocity $V$. Let $R$ be the resulting density of the vacuum contribution, $N$ the local load of the reference velocity, and $A$ the area density. The necessary change in divergence on the sheet is
$$
 f=\frac{R-N}{A(\lVert G\rVert^2+\mu q\gamma)} .
$$
Here $G$ is the middle field and $q$ the pressure on its side of the sheet. A positive denominator gives a unique $C^1$ profile. The same argument gives regularity through order five whenever the scalar magnetic stretching has that regularity. From order two onward a local extension realizes the profile with the prescribed velocity values in any chosen open collar. Within this trace class the entire first derivative holds exactly when the divergence changes by $f$.

Translations, rotations and dilations satisfy the stretching requirement. For a nonzero combination of translation and dilation, the normal budget is positive, the correction is nonzero and its weighted pairing with normal speed is positive. This corrects the obstruction to simply continuing the same affine velocity into the shell. The construction solves the launch equations at the singleton time and satisfies their stated first boundary variation. It gives no positive lifespan yet.

**Follow-up, 29 December 2026.** [N-533](circular-launch-hulls.md).
