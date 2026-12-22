# Checked mathematical steps

The [flow](../../../PlasmaLean/Design/CircularFlow.lean) solves the nonlinear equation and has uniform first variation on a fixed compact angular interval. [Isolation](../../../PlasmaLean/Design/CircularIsolation.lean) uses a Lipschitz bound and compactness of the unit sphere. The [action](../../../PlasmaLean/Design/CircularAction.lean) uses the full angular interval. The perturbation quotient is dominated by an integrable inverse square root at the two unperturbed mirrors. Persistence of simple roots identifies the clipped integral with the one-pass action.

The moving-mirror tail estimate and two-trajectory Grönwall comparison were added to the dependency audit. The targeted build now covers 59 modules and the audit passes for 1,460 project declarations. Deriving the polynomial residual and comparing the action in the interior remain open.

The two-field comparison now reaches actual actions for the entire assembled polynomial. The launch change of frame is bijective. See [the proof map](../../theory/circular-formalization.md) for the tensor, forced trajectory and moving-mirror steps.

The absolute seed expansion is quadratic by polarization. The corrected action has coefficient −(x²+y²) in the transported launch frame. A converging family of directions has the same limiting coefficient as its limit direction. Compactness gives a strict local maximum and two-sided quadratic bounds. The finite-return bound is conditional on the map estimates described in the proof map.

### 21 December 2026 — Magnetic return difference

The [family theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMagneticFamily.lean) preserves a strict action maximum for every quartic amplitude and quintic program. The normalized ellipse average of the paired cubic change of the full-turn map equals the quartic amplitude times the predicted slope. A [coordinate obstruction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMagneticObstruction.lean) excludes continuous solutions of the cubic coboundary equation for nonzero amplitude. The individual twist, invariant curves and finite coil realization remain open.

### 21 December 2026 — Mean angular coefficient of one magnetic return

The [construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAngular.lean) gives one vacuum field with a strict local action maximum and a nonzero mean angular coefficient of the full-turn magnetic return. The [signed phase proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPhase.lean) bounds the absolute mean of the directional phase coefficients below by 300π/11 in normalized ellipse coordinates. The limit along each launch ray comes before the average. The fifth-degree program remains free to prescribe the quartic bounce integral. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) details the remaining normal form, confinement and finite coil obligations.

### 21 December 2026 — Cubic magnetic normal form

Lean now verifies a [single vacuum field](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMagneticTwist.lean) with a strict local action maximum and nonzero magnetic twist. The [one-turn expansion in local coordinates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNormalForm.lean) has a purely tangential cubic term. Its phase coefficient has absolute value at least 300π/11 in the specified normalization. The same coefficient works in every direction. Magnetic flux conservation rules out the radial term. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains the remaining invariant-curve, particle and coil obligations.

### 21 December 2026 — Finite-turn magnetic confinement

For every fixed $K>0$, [Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFiniteTurns.lean) that sufficiently small magnetic field-line launches of transverse size $r>0$ stay between fixed positive multiples of $r$ throughout each turn with index $n\le K/r^2$. The admissible radius can shrink with $K$. This gives no duration in seconds for thermal ions or electrons.

The [rescaled return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAnnulus.lean) has a quadratic phase correction and cubic errors in phase and ellipse energy. On each compact annulus Lean bounds the errors after division by the cube of the scale, including derivatives through any prescribed finite order. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains the remaining invariant-curve, particle and finite coil questions.

The targeted Lean 4.36.0 build covered 170 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,276 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Magnetic intersection and the linear circle equation

Lean proves that the boundary of every sufficiently small connected compact section neighbourhood of the axis with connected boundary [meets its return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIntersection.lean). The [periodic angle and action lift](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSmallTwist.lean) has a perturbation that tends to zero through any prescribed finite derivative order after factoring out the twist scale.

Lean also [selects a rotation frequency](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGoodFrequency.lean) and [solves the linear equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLinearSeries.lean) for summable Fourier data with the required weights. [Stability through every forward turn](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularConjugacy.lean) remains conditional on solving the nonlinear equation. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) separately explains how Ortega’s external theorem gives magnetic section curves. Particle trapping and a common finite coil field remain open.

The targeted Lean 4.36.0 build covered 197 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,414 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Correcting the magnetic circle

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFirstStep.lean) that the magnetic return admits a first correction to a candidate invariant circle at every sufficiently small nonzero scale. The proof uses the sign of the twist to solve the two mean equations, even when the normal multiplier equals one.

The [quadratic error estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNewtonEstimate.lean) and [Fourier cutoff bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCutBound.lean) describe how the defect changes. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains what remains to bound the corrections over infinitely many steps. The nonlinear existence proof, particle trapping and common finite coil field remain open in Lean.

The targeted Lean 4.36.0 build covered 231 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,710 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Convergence of smoothed magnetic circle corrections

[Lean proves convergence](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAdvance.lean) if every admissible graph admits a correction with uniform bounds. The proof chooses the Fourier cutoff, starts with a flat circle and controls the error and graph derivatives at every subsequent step.

The [axis stability criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStageReduction.lean) combines this result with magnetic intersection. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) specifies the outstanding estimates. A first correction is known. Uniform bounds for later corrections, particle trapping and a common finite coil field remain open.

The targeted Lean 4.36.0 build covered 244 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,868 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Periodic corrections on every admissible magnetic circle

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCorrections.lean) that each admissible graph for the magnetic return has a periodic correction. The proof also supplies a starting circle for arbitrarily large initial cutoffs at sufficiently small scales.

The [scaled residual estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularResidualBounds.lean) hold through derivative order 300, with stronger smallness through order six. The [remaining hypothesis](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStepBounds.lean) requires uniform bounds on the size of a chosen correction and high derivatives of the correction and its linear image. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) describes the steps. Convergence for the actual field, particle trapping and common finite coils remain open.

The targeted Lean 4.36.0 build covered 254 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 2,932 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — A stable circular magnetic axis through every forward turn

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStableConstruction.lean) that one harmonic vacuum field has a stable circular magnetic axis, nonzero magnetic twist and a strict local maximum of the one-pass action at a fixed mirror threshold. For any requested distance from the axis in section coordinates, one sufficiently small launch neighbourhood works for **every forward turn**, including the arcs between returns.

The [small-twist circle theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCircleTheorem.lean) now follows from uniform estimates on chosen Fourier corrections. The magnetic return acts by rotation on [arbitrarily small simple closed curves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotatingSections.lean). Lean also constructs [nested regions](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNested.lean) with invariant boundaries shrinking to the axis.

The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) distinguishes magnetic field lines from drifting particles. The result gives no numerical confinement radius. A stable particle island, its persistence for a finite coil field and the broader plasma performance requirements remain open.

The targeted Lean 4.36.0 build covered 284 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 3,114 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — A band of energies with periodic longitudinal bounces

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularEnergyBand.lean) that a single harmonic vacuum field has a stable magnetic axis and an open interval of energies with periodic longitudinal bounces at zero drift. Energy and launch position can vary independently. The action maximum moves with energy and has a [uniform quadratic bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPeakBand.lean).

For smooth return maps satisfying [two action identities](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Theory/Circular/PrimitiveTangent.lean), Lean proves [confinement at returns](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Theory/Circular/ActionPulse.lean) for $n\epsilon^2\le T$ with $T>0$. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains how the moving mirror singularities cancel and what remains to prove for drifting particles. The nonzero-drift return, physical duration, finite coils and plasma performance remain open.

The targeted Lean 4.36.0 build covered 310 project modules with warnings treated as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 3,248 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Confinement throughout reduced drift cycles

[Lean constructs](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularReducedDrift.lean) the nonzero-drift return of an explicit reduced phase equation for the same stable vacuum field. At each fixed nearby launch away from the moving action maximum, the return changes the launch label for all sufficiently small nonzero drift scales.

The [confinement estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Theory/Circular/DriftHorizon.lean) covers every phase of every cycle with $n\epsilon^2\le T$ for some $T>0$. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) gives the signed flux convention, the first variation and the precise scope. Identifying the physical guiding-centre two-form and proving a positive clock remain open. No time in seconds, thermal confinement fraction or finite coil system follows yet.

The targeted Lean 4.36.0 dependency closure covers 321 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 3,356 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — An open set of confined Littlejohn births

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBirthConstruction.lean) that one stable harmonic vacuum field admits an open set of positive volume in position, parallel velocity and magnetic moment. For every positive mass and tube radius, the set works for all sufficiently small nonzero inverse charges $\epsilon$ of either sign. The set and constants may depend on the mass, field and tube radius.

A [Littlejohn orbit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularContractOrbit.lean) exists through normalized time $C/\epsilon^2$ with $C>0$. Every partial solution remains inside the tube through that horizon. The [proof map](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explains the coordinate change, the positive clock at both mirrors and the exact scaling in moment. No numerical duration for a specified species, thermal coverage fraction, all-time island or finite coil system has been certified.

The targeted Lean 4.36.0 dependency closure covers 368 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 4,306 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Two local thermal bands in one vacuum field

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularThermalConstruction.lean) simultaneous confinement for two species in a local window around a mirror of the stable circular field. Choose any finite number of reference bounce periods and fixed nonzero charges. All sufficiently large amplitudes work for that horizon.

The [window](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) uses a spatial ball, energy interval and normalized pitch interval. Every birth in it qualifies and stays within the allowed radial excursion. Its thermal mass is positive and finite. The widths and field threshold are existential. Whole-plasma coverage, comparison with orbit width and minor radius, and finite coils remain open.

The targeted Lean 4.36.0 dependency closure covers 401 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 4,553 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Orbit widths relative to a magnetic boundary

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWidthConstruction.lean) that a swept return-invariant magnetic boundary has a positive inner radius. Choose an excursion allowance equal to any fraction of that radius. Within sufficiently small local thermal windows the full radial spread of each drifting orbit is bounded by any prescribed fraction of the allowance.

The [proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) covers both species and every partial solution through any finite number of reference periods at sufficiently large field amplitude. The launch windows may shrink with tighter requirements. The physical edge, effective widths and field strengths, broader coverage and coils remain open.

The targeted Lean 4.36.0 dependency closure covers 407 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 4,576 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Two disjoint irrational field tori and two thermal bands

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTorusConstruction.lean) two topologically embedded field tori with irrational slopes for the circular vacuum family. Every point of the inner torus is closer to the axis than half the minimum radius of the outer one. The minimum radius of the inner torus sets the scale for the two-species thermal bounds.

The [proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) joins successive field-line turns and verifies the field equation across the seam. Smooth embedding, the physical poloidal winding convention and the full C1 certificate remain open for this family. The thermal results still require sufficiently large field strength and small launch windows.

The targeted Lean 4.36.0 dependency closure covers 426 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,238 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Two embedded magnetic tori with injective differentials

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIrrationalTorus.lean) the full EmbeddedTorus predicate on both surfaces of the separated circular construction. Uniform derivative estimates pass through the circle iteration, inverse coordinate change and angular seam. A vanishing poloidal tangent would propagate under irrational rotation and contradict section injectivity.

The [proof notes](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) distinguish this embedding result from the winding and current requirements that remain open for C1. Both local thermal contracts still apply to the same geometry at sufficiently large amplitude.

The targeted Lean 4.36.0 dependency closure covers 434 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,430 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Embedded C1 and two thermal bands on the same field

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJointConstruction.lean) two separated embedded tori with zero net current and absolute rotational transform at least 1/3. The poloidal angles use the same unit-circle reference. The two current loops can be taken at arbitrary toroidal angles.

The [joint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) also supplies both thermal band contracts for any positive integer number of reference periods at sufficiently large field amplitude. The launch windows are local and have existential width. Device-scale thermal coverage, finite-pressure stability, operating temperature and coils remain open.

The targeted Lean 4.36.0 dependency closure covers 440 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,455 project declarations using only standard Lean axioms. A separate build checked the 65 project modules leading to RegularTorusJordan after extracting the shared angle lemmas. The full library was not rebuilt.

### 21 December 2026 — All-time magnetic confinement in two nested open regions

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularConfinedConstruction.lean) that every point in either of two nested open regions has a unique field line defined for all positive and negative times. The inner region has compact closure inside the outer region. The two embedded tori carry zero loop current and absolute transform at least 1/3.

The [proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) follows the winding of the section around a moving point, excludes crossing by ODE uniqueness and extends solutions by compactness. Every partial guiding-centre solution from either selected thermal band stays in the inner region for the requested finite duration at sufficiently large amplitude. The construction remains a vacuum result. Finite-pressure stability and operating temperature remain open.

The targeted Lean 4.36.0 dependency closure covers 449 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,501 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — First-order pressure matching on both bounding tori

[Lean constructs](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureTrace.lean) a periodic tangent correction on each of the two tori of the vacuum confinement theorem. Its dot product with the unit-amplitude field is one and its poloidal circulation vanishes. For amplitude L and desired squared-field change 2δ, the corrected trace overshoots by at most M(δ/L)² everywhere on the torus.

The [proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) uses the magnetic travel time for one turn to solve a periodic difference equation. The potential gains a positive constant per toroidal circuit. Its surface gradient is single valued. Exact nonlinear pressure matching, extension to the adjacent volume and finite-pressure stability remain open.

The targeted Lean 4.36.0 dependency closure covers 457 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,536 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Exact two-sided pressure balance and a core obstruction

[Lean proves exact pressure balance](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBalancedTraces.lean) on each selected torus when both traces may change. Opposite tangent corrections preserve the mean and cancel the quadratic error. Both traces have zero loop current. At every point their tangent derivatives can be completed to a derivative with zero curl and divergence.

[The obstruction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoreObstruction.lean) limits this construction. Under weak zero-flux conditions, if an inner extension differs from a constant multiple of the original field by a single-valued gradient on the core, it equals that multiple. The prescribed mean would then force both traces to be constant rescalings, impossible for a nonzero jump on the selected tori. [Proof details](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) distinguish surface data from a finite-pressure volume equilibrium. The fixed-inner-field nonlinear problem remains open.

The targeted Lean 4.36.0 dependency closure covers 465 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,560 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Fifth-order pressure error with the interior field fixed

[Lean constructs](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularExteriorPressure.lean) an exterior trace on each bounding torus while retaining the confined interior vacuum field. Four signed return equations cancel the pressure mismatch through degree four. At fixed physical jump the uniform error is bounded by a constant times the inverse eighth power of field amplitude. The exterior trace has zero poloidal current and compatible vacuum first derivatives.

[Period comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureLaw.lean) forces a strictly increasing, strictly concave relation wherever the corresponding exact positive-period traces exist. For small positive jumps their relative period error against the quartic prediction is at most fifth order. [The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) does not establish exact one-sided matching or extension to a volume.

The targeted Lean 4.36.0 dependency closure covers 473 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,601 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Exact pressure balance almost everywhere with the interior fixed

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureAE.lean) exact one-sided pressure balance almost everywhere on either bounding torus for any positive amplitude and positive pressure drop. The exterior surface field comes from a Lipschitz potential. Its loop current vanishes on almost every poloidal section.

[The maximal toroidal period](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCriticalExpansion.lean) is attained, exceeds the original period and agrees with the quartic prediction to fifth order at small positive jumps. Every classical solution in this class must use the maximal period. At the original period almost-everywhere solutions exist but a twice continuously differentiable potential is impossible. [Proof notes](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) explain why classical matching at the maximal period and extension into a volume remain open.

The targeted Lean 4.36.0 dependency closure covers 490 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,655 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — The exterior field has a common first variation in mean square

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAngularResponse.lean) that all selections of maximal-period exterior traces on either bounding torus have the same first-order response in angular mean square. For any fixed positive threshold, the angular area where the normalized field direction changes by at least that threshold is little-o of the squared normalized pressure jump.

[The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) combines an exact energy identity with a signed return equation and integration by parts for Lipschitz potentials. Large deviations can still occur on narrow sets. Uniform regularity and extension to an exterior volume remain open.

The targeted Lean 4.36.0 dependency closure covers 500 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,727 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Viscosity pressure matching and uniform field control

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularViscosityPressure.lean) the pressure equation in the viscosity sense everywhere on either bounding torus for any positive pressure drop. At unit amplitude, [the surface field](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularUniformPressure.lean) approaches the seed uniformly wherever the potential is differentiable as the drop tends to zero. For sufficiently small drops their inner product is strictly positive there.

[The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) selects an anchor where no maximizing potential has local slack, then combines cone comparison with irrational winding. Small corners are still possible. Classical regularity and extension into the exterior remain open.

The targeted Lean 4.36.0 dependency closure covers 522 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,800 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — The pressure potential gives a global angular coordinate

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureChart.lean) that for sufficiently small positive pressure jumps the selected potential increases at a uniform positive rate along every seed line, including lines through possible corners. After normalization by its period it is the second coordinate of a bi-Lipschitz change of angles respecting both periods.

[The argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) transfers an almost-everywhere derivative bound to every line and constructs the inverse by matching levels. This gives global control of potential levels. Classical smoothness and exterior extension remain open.

The targeted Lean 4.36.0 dependency closure covers 526 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,811 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — All maximal pressure potentials agree to first order at critical anchors

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureRegularity.lean) that at unit amplitude and normalized pressure jumps between zero and one, every maximal-period dominated potential has the same derivative on a nonempty closed set of critical anchors. The resulting surface field is continuous there and satisfies exact pressure balance.

[The selected viscosity solution](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) has a continuous surface gradient on its differentiability set. It is continuously differentiable everywhere exactly when its negative also solves the viscosity equation. Establishing this reverse equation and extending the field into the exterior remain open.

The targeted Lean 4.36.0 dependency closure covers 535 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,846 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Critical anchors meet every toroidal section

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPhaseRamp.lean) that every Lipschitz phase with one toroidal turn and zero poloidal increment takes every value on the critical anchor set. All maximal-period lifts give the same field at these anchors.

[For every angular resolution](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAnchorDensity.lean) a single pressure threshold works for the entire torus. At every smaller positive jump, each point is within that resolution of an anchor. The threshold depends on the resolution. Holes at fixed positive jump, classical regularity and exterior extension remain open.

The targeted Lean 4.36.0 dependency closure covers 541 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,866 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — One pressure field gives the correct integral on every path

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPathPressure.lean) pointwise pressure balance for one tangent representative on either torus at every positive pressure drop. Its integral on every Lipschitz path on the angular cover is the potential difference. The current vanishes on every poloidal section.

[At a corner](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) the construction chooses a limit of nearby gradients. The choice may be nonunique. The field is continuous at every differentiability point and converges uniformly everywhere to the seed at small normalized jumps. Classical regularity at corners and exterior extension remain open.

The targeted Lean 4.36.0 dependency closure covers 546 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,889 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Every poloidal section has at most countably many pressure corners

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCornerGraphs.lean) that for each positive slope tolerance and all sufficiently small positive normalized jumps, possible corners of the selected pressure potential lie in countably many Lipschitz graphs within that tolerance of the seed winding. Restricting to a poloidal section detects every corner on that section.

[The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) uses the equal length of the limiting surface fields to identify the possible directions of a singularity. Whether any singularities occur at a fixed small jump remains open, as does exterior extension.

The targeted Lean 4.36.0 dependency closure covers 551 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,915 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Bounding the total size of poloidal derivative jumps

For each fixed nonnegative normalized pressure drop, [Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureQuadratic.lean) a quadratic upper bound on the symmetric second difference of every viscosity period lift on either torus. The same constant B works on every section.

[The sum of absolute gaps](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLoopJumps.lean) between any two limiting poloidal slopes at each point of a finite subset of one period is at most 2πB. This bounds the number of large jumps. Whether corners occur and whether a classical exterior field exists remain open.

The targeted Lean 4.36.0 dependency closure covers 557 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,933 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Distance from anchors controls pressure derivatives

[Lean proves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPressureDifferential.lean) that every limiting differential of a viscosity period lift differs from the common derivative at any critical anchor by at most a constant times the distance to that anchor. A gap of size g between limiting differentials forces a ball of radius g/(2M) free of anchors.

[Two-sided quadratic estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAnchorQuadratic.lean) hold at anchors for every dominated period lift. Solving the reverse equation for the same potential would give a globally Lipschitz derivative. This leaves both reversibility and exterior extension open.

The targeted Lean 4.36.0 dependency closure covers 560 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 5,941 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Analytic pressure matching on the circular tori

[The paper](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/circular-stellarator.pdf) gives an analytic construction for a set of normalized pressure drops of density one at zero. It keeps the inside field fixed, obtains zero poloidal circulation and matches the normal stress to a vacuum annulus. A second sheet can terminate the field on an exterior magnetic torus if supported externally.

[The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/analytic-pressure.tex) lets both potential increments vary before solving for zero poloidal current. Ordering the resulting graphs by winding and estimating the exceptional pressure drops avoids assuming that all windings are available. Taking the outer plasma interface and scaling the amplitude combines a prescribed pressure difference with the existing finite-time local particle bounds. Stability, device-scale transport, discrete coils and power balance remain open.

These are manuscript results awaiting independent scientific review and Lean formalization. The previous audit of 5,941 declarations in 560 modules covers only the earlier formal results.

### 21 December 2026 — Ideal MHD energy at a small allowed current

[The paper](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/circular-stellarator.pdf) now gives a separate family for any positive pressure difference against vacuum and any positive net toroidal current tolerance. At every sufficiently large amplitude, the exterior winding can be chosen to make the fields independent at every interface point. The net toroidal plasma current is nonzero and tends to zero with increasing amplitude. The original particle bounds still apply.

[A sufficiently close fixed perfectly conducting wall](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/wall-stability.tex) gives nonnegative ideal MHD second variation for smooth displacements at fixed cut fluxes. The [potential energy comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/wall-energy.tex) also controls small finite graph displacements of bounded slope. The estimate leaves stability at exactly zero net current, practical wall clearance, dynamical control of the graph, discrete coils and thermal performance open.

These are manuscript results awaiting independent scientific review and Lean formalization. The previous audit of 5,941 declarations in 560 modules covers only the earlier formal results.

### 21 December 2026 — Checking the two-volume heat balance

[The paper](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/circular-stellarator.pdf) adds a full Lorentz first-contact estimate for spatially uniform collisionless populations of all pitches. A separate bound on thermal bounce drift enters an assumed heat model. A core and a thin edge at different temperatures have exactly the same pressure as the small-current equilibrium.

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSteadyHeat.lean) the steady heat equations and the power and cooling margins given the stated inputs, including inverse-square losses and the supplied reactivity. The model permits unbounded field strength and omits synchrotron radiation. First contact, deposition, actual transport and device feasibility remain outside the audit.

The targeted Lean 4.36.0 dependency closure covers 563 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,068 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Finite coils and a lower bound on the required field

The [free-boundary argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/finite-coils.tex) gives finitely many external coils for exact pressure balance on a nearby interface. Shape variation and independent current controls remove the force error. The proof on paper retains the plasma sheet and supplies no engineering bounds on currents or clearances.

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularEdgeFloor.lean) a limitation of the two-volume thermal example. The prescribed thin edge and transport scaling require more than 8,000 tesla at the outer face. With the same auxiliary cap a net loss fraction of even 1.3 parts per billion of the stated core cyclotron power is too large. This excludes the optically thin loss model for this example. Geometry and radiation inputs are assumptions in the scalar check.

The targeted Lean 4.36.0 dependency closure covers 564 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,072 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Cancelling the current across two pressure steps

The [two-step manuscript proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/pressure-stack.tex) gives two pressure sheets with opposite small toroidal currents, zero total current outside the plasma and finite external coils. The [ideal energy estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/stack-energy.tex) controls both interface displacements for a sufficiently close fixed conducting wall. The gaps are chosen successively and have no engineering lower bound.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularEdgeRatio.lean) a necessary power condition under the supplied drift-based diffusivity model. Even when the edge volume fraction and pressure are varied, less than 2.7 percent of gross core cyclotron emission may be lost. This constrains the heat model and leaves actual transport open.

The targeted Lean 4.36.0 dependency closure covers 565 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,074 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — A steady two-pressure heat balance under dilation

The [manuscript](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/dilation.tex) dilates one two-interface equilibrium at fixed temperatures. The prescribed conduction powers stay constant while fusion power grows in proportion to the length scale. Under the [radiation assumptions](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/ray-balance.tex) absorption makes the signed net cyclotron loss in each cell a vanishing fraction of fusion power.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledLosses.lean) the cutoff implication and eventual positive auxiliary inputs within the power and cooling limits given the model estimates. The transfer and slowing arguments are on paper. There is no useful size bound. Absolute current between the sheets grows even though total toroidal plasma current remains zero.

The targeted Lean 4.36.0 dependency closure covers 567 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,097 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Driving the finite coils with two thermoelectric legs

The [winding argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/windings.tex) selects finite-width circular conductors before solving the two pressure jumps. Opposite Seebeck coefficients in two legs allow a steady current with no external electrical leads. At large size the ideal [clamped conductors](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/winding-support.tex) have small stress and small temperature differences.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWinding.lean) the angular equations and junction balances. Under the heat model assumptions, fusion power eventually exceeds 23 times the plasma auxiliary and hot junction inputs combined. The estimate omits the plant electrical budget. Ideal thermal contacts, rigid supports and arbitrarily large size remain assumptions.

The targeted Lean 4.36.0 dependency closure covers 568 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,123 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Thermal confinement with velocity diffusion

The [collisional calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/collision-contact.tex) controls first contact for all pitches and Maxwellian speeds in a [fixed thermal bath](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/landau-bath.tex). The number and energy fractions vanish for physical times growing more slowly than $s^3/(1+\log s)$. The [alpha calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/alpha-scatter.tex) allows angular scattering during prescribed slowing.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPassage.lean) the conversion from stopped sums to a stationary rate and the power comparison with extra losses from completed passages. The kinetic estimates are on paper. Separate fixed baths leave open the heat exchanged by repeated shallow returns and the self-consistent electric field.

The targeted Lean 4.36.0 dependency closure covers 569 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,137 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Heat exchange across the pressure sheet

The [coupled diffusion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/crossing-law.tex) follows thermal particles through both prescribed baths. The [energy calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/crossing-energy.tex) includes every return across the shared sheet. The [stationary model](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/coupled-baths.tex) bounds the net transfer and retains the thermal power comparison even if all remaining kinetic energy is discarded at replacement.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRenewal.lean) finite telescoping, conservation and the steady power comparison under the aggregate bounds. The stochastic estimates are on paper. The bath pressures are maintained externally in the model. Self-consistent electric fields and local charge balance remain open.

The targeted Lean 4.36.0 dependency closure covers 570 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,146 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Balancing thermal charge transport with two voltages

Two smooth [voltage layers](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/ambipolar.tex) give zero mean thermal charge current through both pressure sheets in the prescribed transport model. A [short flight estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/downhill.tex) gives the signs needed on the boundary of the voltage rectangle. The heat comparison includes work on the thermal tags.

[Lean selects the same voltages for both currents and the heat budgets](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAmbipolar.lean) from the continuity, sign and uniform power hypotheses. The stochastic estimates are on paper. Local neutrality, electric stress and fast alpha charge transport remain open.

The targeted Lean 4.36.0 dependency closure covers 572 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,173 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Balancing thermal and fast alpha currents

The [combined construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/alpha-current.tex) balances the sum of thermal and fast alpha currents through each face. The [alpha law](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/alpha-voltage-law.tex) includes acceleration by the two voltages, angular scattering and drag with a fixed removal age.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAlphaCurrent.lean) simultaneous selection and heat balances given the sign and power estimates. The core can be charged up to 175 keV per fusion for handling. Physical supply costs, local neutrality, electric stress and the mechanical effect of fast particles remain open.

The targeted Lean 4.36.0 dependency closure covers 573 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,193 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Linear ideal MHD evolution with two pressure sheets

The [linear dynamics proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/linear-dynamics.tex) gives a unique global evolution with fixed conducting wall. It controls velocity, magnetic and pressure variations and the normal displacement of each interface. The [form domain](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/linear-domain.tex) allows tangential slip. The [pressure conditions](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/linear-traction.tex) hold weakly after testing in time.

[Lean checks](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLinearEnergy.lean) the forced estimate and observable bounds under the form and approximation hypotheses. The operator construction is on paper. Tangential displacement can grow linearly. Nonlinear stability and pointwise clearance remain open.

The targeted Lean 4.36.0 dependency closure covers 574 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,198 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Formalizing first contact for Maxwellian particles

The [Lean theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMaxwellian.lean) bounds the number and energy integrals of Maxwellian launches reaching a magnetic surface. The proof includes [weighted phase-volume preservation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLiouville.lean), a [residence-time estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTraversal.lean) and summation over unbounded speeds.

The [manuscript audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) separates this result from construction of the global differentiable flow, verification of the collar hypotheses for the stellarator and the fixed-speed sphere specialization. The full existence theorem remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 584 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,287 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Constructing the global Lorentz flow in Lean

The [compact-cell theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCellContact.lean) constructs a bijective flow for every positive field scale. The [variational equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWholeVariation.lean) now follows from the differential equation. The same flow works for all finite time horizons and both Maxwellian weights.

The [paper audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) identifies the remaining geometric inputs. These include a regular collar and a bound on its strip volumes for each stellarator cell. The full existence theorem remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 597 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,510 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Bounding both Maxwellian contact fractions in Lean

The [fraction theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFraction.lean) gives the same upper bound K(1+H)/L for the fractions of initial number and energy reaching the boundary by time H. For nonempty open launch regions the [initial integrals are positive](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPositiveLaunch.lean) and [finite](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFiniteLaunch.lean). Fix the cell and inverse temperature. Then K is independent of the horizon H and field multiplier L.

The proof assumes regular collar data and a linear strip volume bound. Their verification for the proposed tori and the singular fixed-speed distribution remain open in Lean. See the [claim table](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md).

The targeted Lean 4.36.0 dependency closure covers 600 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,515 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Deriving the strip estimate from a regular boundary

The [regular-cell theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRegularFraction.lean) proves the Maxwellian fraction bound from a continuous defining function regular and twice continuously differentiable at its zeros. The magnetic field must be continuously differentiable near the compact cell, tangent and nonzero at the zeros. The proof derives a uniform [distance and strip volume estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRegularStrip.lean) by projecting in local coordinates and extracting a finite cover.

Application to the constructed tori requires defining functions with these properties. The [claim table](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) records the remaining gaps.

The targeted Lean 4.36.0 dependency closure covers 607 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,528 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Maxwellian confinement in the constructed core and shell

The [construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNestedExit.lean) now gives Maxwellian first-exit bounds in both the core and the shell of the same nested vacuum tori as the two-species guiding-centre estimates. Lean constructs the [defining functions](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoreCell.lean) from the embeddings. The [finite-family theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularThermalExit.lean) allows any positive loss tolerance and observation times growing sublinearly with the field multiplier.

This is collisionless vacuum confinement. The [claim table](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) separates this result from the finite-coil pressure equilibrium, collisional transport and stability problems.

The targeted Lean 4.36.0 dependency closure covers 618 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,579 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Correcting the pressure equation with finite sources

The [conditional theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoilPassage.lean) reduces replacement of a sheet to analytic hypotheses on the pressure equation and the source fields. It selects finitely many controls, [separates the curves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoilTranslation.lean) and gives exact solutions under subsequent small changes of the individual fields.

The [paper audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) distinguishes the proved reduction from the moving-boundary estimates and the physical identification of the source fields. Those steps remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 634 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,647 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Realizing the incident field with Biot–Savart filaments

The [filament theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoilFilaments.lean) now uses the actual Biot–Savart law. Lean proves [dipole approximation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoilShrink.lean) with uniform convergence of all derivatives through any prescribed finite order on a compact observation set. Under the pressure and layer hypotheses the corrected field is a finite sum from disjoint smooth regular loops, vacuum everywhere off the wires.

The [paper audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/paper/README.md) records the remaining assumptions, including the moving-boundary estimates, the Neumann and pressure identities and the layer representation. The proof gives no engineering bound on current or wire thickness.

The targeted Lean 4.36.0 dependency closure covers 652 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,867 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Computing the circulation of an external coil on both vacuum tori

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMeridianNested.lean) that one external loop avoids the closed outer core and realizes any common toroidal period with zero poloidal period on the two fixed tori. The proof computes the sign by integral comparison and transports the periods by homotopy. On an entire round tube a matching current can be [subtracted](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMeridianDescent.lean) to leave an exact field. The same conclusion holds on the image of a regular periodic solid torus chart with the prescribed core and angular fibers, assuming a global smooth extension of class C². A chart covering the region in the layer argument remains to be supplied.

The [pressure correction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMeridianFilaments.lean) now uses the computed periods. The moving-boundary estimates, layer representation and trace and pressure identities remain hypotheses. Adding the test field need not preserve the original tori.

The targeted Lean 4.36.0 dependency closure covers 667 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 6,960 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Smooth finite-width currents with exactly the same exterior field

[Smooth replacement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWireRealization.lean) is now verified for disjoint admissible loops. For all sufficiently small positive radii Lean constructs smooth currents supported in disjoint closed neighbourhoods, proves current conservation and Maxwell’s equations everywhere, and preserves the field exactly outside those neighbourhoods.

[The pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWirePressure.lean) keeps the same shape and current coefficients for every such radius. It assumes the pressure derivative, Fredholm property, layer representation and trace and pairing identities. Current density limits and the specific thermoelectric profile remain separate questions.

The targeted Lean 4.36.0 dependency closure covers 679 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,017 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Circular windings with azimuthal currents

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWireSelection.lean) that the conditional pressure correction can select disjoint circles for arbitrary input dipole frames. The [smoothed currents](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWireRound.lean) flow in the azimuthal direction at every point for all sufficiently small positive thicknesses.

The pressure derivative, Fredholm property, layer representation and trace and pairing identities remain hypotheses. The specific inverse-radius current profile for thermoelectric conductors is a separate problem.

The targeted Lean 4.36.0 dependency closure covers 686 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,051 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Inverse-radius windings in the pressure equation

[The winding construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBundlePressure.lean) uses the prescribed inverse-radius current. In conductor coordinates Lean checks the [cut current, weak conservation and field integral](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBundleCurrent.lean), the Jacobian factor, and the convergence of all fixed finite jets. For every sufficiently small positive cross-section radius the shape and current coefficients can be retuned to keep the residual exactly zero.

This conclusion assumes the pressure derivative, Fredholm property, layer representation and trace and pairing identities. Cartesian change of variables and application to the full two-interface system remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 702 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,163 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Cartesian winding currents and a global magnetic field bound

[The Cartesian pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCartesianPressure.lean) now uses the full volume integral of a bounded, weakly conserved winding current. [Change of variables](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCartesianTransfer.lean) preserves the incident field outside the tubes and all its derivatives on the observation set. The [field bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCartesianEstimate.lean) applies even inside the conductor.

The bounds can depend on the chosen configuration. The pressure derivative, Fredholm property, layer representation and trace and pairing identities are still assumptions. Application to both interfaces remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 714 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,244 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — One-sided vacuum uniqueness and simultaneous pressure correction

[Lean verifies](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStackContinuation.lean) one-sided Cauchy uniqueness at an immersed face with a twice continuously differentiable extension. This propagates vanishing of the middle vacuum variation from the outer face through the annulus. The middle longitude control then removes the remaining inner obstruction.

[The conditional pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStackPressure.lean) gives two simultaneous residual zeros with bounded inverse-radius windings. The physical base equilibrium, symmetric Fredholm operator of index zero, trace and pairing identities and layer representation remain inputs. Stability is a separate problem.

The targeted Lean 4.36.0 dependency closure covers 735 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,569 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Trace rigidity and simultaneous selection of two windings

[The trace comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGapRigidity.lean) proves equality of equally long traces with equal straightened winding under the marked potential hypotheses. It also orders the poloidal periods for distinct windings.

[The selection theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGapSelection.lean) gives exact period cancellation for nearby Diophantine pairs on both sides, starting from the pressure jump identities and analytic data. Constructing the total zero-period solution, the analytic family with the required estimates and the separated interfaces remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 753 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,706 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Density one for zero-period pressure drops

[Lean selects a measurable family of pressure drops](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDropSelection.lean) with density one at zero. Each has a retained irrational winding with exactly zero poloidal period, given the scalar period hypotheses.

[A finite difference argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDropDifference.lean) transfers the seed derivative estimate to the required band using a common higher derivative bound. The analytic family, order bounds and interpolation still require proofs in Lean.

The targeted Lean 4.36.0 dependency closure covers 766 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,812 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Pressure selection from a bounded holomorphic family

[The selection theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBridgeSelection.lean) starts on retained windings and returns zero real poloidal period there for a measurable density-one family of pressure drops. Lean now constructs the interpolation and proves the seed dichotomy and the uniform derivative bounds.

The hypotheses include a common bounded holomorphic period family and two-sided order bounds on the retained frequencies. The physical field construction is still required.

The targeted Lean 4.36.0 dependency closure covers 776 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 7,918 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Ordering the poloidal periods by extrema

[The extremum proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTiltDistinct.lean) gives explicit two-sided period slopes for Hamilton–Jacobi graphs from convexity and bounds on the inverse angular label. A second test excludes equal periods for unequal windings. No flow averaging is needed.

[The graph selection theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTiltSelection.lean) now derives measurable density-one pressure selection with these bounds. The bounded holomorphic period family and the straightened real graphs remain inputs.

The targeted Lean 4.36.0 dependency closure covers 783 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 8,002 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Convergence of the pressure iteration and exact limiting graphs

[The convergence theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNewtonSelection.lean) produces an exact straightened graph at zero poloidal period for a measurable density-one set of pressure drops. It starts with approximate graphs and holomorphic period approximants satisfying uniform estimates. It proves convergence, inverse label existence and the limiting equations.

[First variations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularNewtonVariation.lean) and centering are verified separately. Constructing the sequences and deriving the analytic bounds remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 796 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 8,293 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Analytic inversion of angular transport on the torus

[Lean constructs the zero-mean solution](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularModeCohomology.lean) of the angular transport equation for bounded periodic holomorphic data with zero mean at a retained frequency. The proof gives explicit strip estimates for the solution and its derivative and preserves real values.

[Fourier reconstruction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularModeExpand.lean) follows from the function hypotheses. The analytic estimates for the nonlinear pressure iteration remain to be derived.

The targeted Lean 4.36.0 dependency closure covers 816 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 8,413 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — A quadratic Newton step for the pressure equations

[Lean verifies the nonlinear step](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTransportNext.lean) with the predicted strip loss of order 24. The two corrections preserve reality and holomorphic pressure dependence. The new bounds cover energy, winding and winding divided by the angular Jacobian.

The proof requires consistent analytic data, nondegeneracy, smallness and common local bounds. Propagating these hypotheses from the physical seed through the iteration remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 838 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 8,719 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Constructing the pressure iteration from local estimates

[Lean constructs the iterates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLiftIteration.lean) from a local preparation hypothesis. It verifies the five corrected entries, preserves the strip and state margins and fixes the balanced zero-pressure seed.

[Density-one selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLiftSelection.lean) follows with the seed and real compatibility hypotheses. Deriving the local input data from the physical Hamiltonian remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 859 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,036 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Pressure selection from a balanced seed and fixed neighborhood estimates

[The seed theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPrepareExistence.lean) constructs the schedule, verifies the initial tolerance by shrinking the pressure and winding ranges, and [derives all local Newton data](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPrepareData.lean) from pointwise assumptions at the seed winding.

It gives a straightened graph of class C¹ at zero poloidal period for a density-one set of pressure drops. The physical seed, complex neighborhood bounds and real compatibility remain inputs.

The targeted Lean 4.36.0 dependency closure covers 882 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,258 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Real analytic graphs at density-one pressure drops

[The strengthened seed theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPowerSelection.lean) proves real analyticity of both graph functions in the angular variables at each selected pressure. [Absolute convergence of the Fourier and Taylor sums](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPowerSum.lean) and [analytic inversion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPowerInverse.lean) connect the complex limit to the straightened coordinates.

The hypotheses still include a balanced seed, fixed complex bounds and compatibility with a real Hamiltonian. Constructing the physical input and extending the graph to a vacuum collar remain open.

The targeted Lean 4.36.0 dependency closure covers 895 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,331 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Analytic pressure graphs on the positive azimuthal branch

[Metric selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMetricSelection.lean) now derives the real domain and curvature estimates for a periodic inverse metric. The selected [analytic potential](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMetricTrace.lean) satisfies the metric pressure equation and its field has positive azimuthal speed and a straightening coordinate.

The proof assumes a uniform seed speed margin, bounded momentum, continuity estimates and a matching balanced complex seed with tube estimates on a sufficiently small neighbourhood. The geometric construction of these inputs and the vacuum extension remain open.

The targeted Lean 4.36.0 dependency closure covers 906 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,486 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Pressure selection from surface equations and periodic analytic extensions

[Surface selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSlitSelection.lean) constructs the balanced seed, the complex neighbourhood estimates and the real domain from [surface data](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSlitSurface.lean) with a Diophantine winding. The estimates are uniform over all angles by compactness and periodicity.

The real seed equations and periodic analytic extensions still need to be supplied for the physical torus. The vacuum extension remains open.

The targeted Lean 4.36.0 dependency closure covers 928 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,617 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Two Diophantine interfaces and common pressure drops

[One circular field](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGermConstruction.lean) now carries two Diophantine interfaces with nested cores and two-species width estimates. If the two angular parametrizations are real analytic, their [analytic tangent fields](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGermTrace.lean) realize a common density-one set of normalized pressure drops. Lean constructs the complex extensions and all iteration bounds.

The analytic regularity of the constructed parametrizations and passage from traces to vacuum collars remain open. The finite-time thermal estimates are for the scaled seed field.

The targeted Lean 4.36.0 dependency closure covers 952 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,812 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 21 December 2026 — Rigidity of the rotating sections and analytic suspension

[The common construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRigidConstruction.lean) retains both section charts. When an analytic comparison curve with increasing angle exists at the same rotation, [two successive angle matches](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRigidPhase.lean), twist and density identify the original section with it up to translation. [Suspension](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRigidSweep.lean) transfers this regularity across the angular seam under joint analytic dependence of the flow.

The differential equation is analytic along the selected trajectories. Analytic dependence of solutions, the comparison curves and the vacuum continuation still require proof.

The targeted Lean 4.36.0 dependency closure covers 968 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 9,985 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic magnetic flow and the full return map

[The revised construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardConstruction.lean) proves analytic dependence on launch and time. Add the clock to the state and solve $g(t)=y+h\int_0^t V(g(u))\,du$ on continuous paths. The [power series](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardSeries.lean) acts pointwise with no increase in coefficient norms. [Integration](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardIntegral.lean) is bounded linear. At $h=0$ the path derivative of the residual is the identity, so [analytic inversion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardInverse.lean) gives a [local analytic step](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardSolution.lean).

[Uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardMatch.lean) identifies this step with the prescribed trajectory for either sign of the increment. [Propagation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardJoint.lean) covers the interior. A [final short step](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardEndpoint.lean) reaches the endpoint. The [return map extends holomorphically](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPicardComplex.lean) near each launch in the open domain.

The common pressure result still requires analytic comparison curves for both sections. Vacuum continuation remains open.

The targeted Lean 4.36.0 dependency closure covers 981 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,021 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic twist errors and transfer of translated circles

[The two-section reduction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCircleReduction.lean) produces the exact twist errors and rotation labels used for both tori. Each equation has a translated $C^{17}$ solution. The [chart construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotatingSections.lean) applies the graph estimate to constant actions to cover the entire closed real strip. The inverse chart is analytic there at the scaled polar points. The [normalized error](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStripAnalytic.lean) is real analytic for $1<I<5$ by [local recovery of the angle and action](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPolarUnwrap.lean).

For any analytic solution with strictly increasing angular lift and the stated action bound, [graph intersection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTranslatedAnalytic.lean) eliminates the action translation. [Transfer in the retained chart](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCircleTransfer.lean) gives an analytic physical comparison curve. Two such solutions imply analytic parametrizations of both original tori and common pressure drops.

The finite solutions have yet to be upgraded or replaced by analytic ones. Pointwise real analyticity alone gives no uniform complex estimates as the scale tends to zero. Vacuum continuation remains open.

The targeted Lean 4.36.0 dependency closure covers 988 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,046 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — One analytic germ per invariant graph

[The graph reduction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphGerm.lean) gives exact invariant graphs for both sections. The [stage limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStageLimit.lean) retains the half-Lipschitz angular correction and half-unit action displacement. Thus $1/2\le H'\le3/2$ and $3/2\le I\le9/2$. [The divisor estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGoodDivisors.lean) holds at exponent two for all nonzero signed modes.

[The shear integral](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphShear.lean) is nonzero for every positive continuous weight. [The graph frame](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphFrame.lean) has the claimed triangular derivative provided the linearized return preserves the corresponding weighted area along the graph. This preservation in the lifted coordinates still needs proof.

[Propagation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphPropagation.lean) carries one analytic germ forward by the analytic return. For any target parameter, the backward irrational orbit meets that open set of germs modulo a period. The resulting global analyticity gives both analytic interfaces and the common pressure conclusion if one germ exists on each graph.

Theorem 50 of [González-Enríquez and de la Llave](https://empslocal.ex.ac.uk/people/staff/mag208/publications/GdlL07.pdf) motivates looking for a regularity upgrade at fixed scale. The arithmetic and slope estimates alone do not establish its geometric and analytic hypotheses. Existence of the germs and vacuum continuation remain open.

The targeted Lean 4.36.0 dependency closure covers 996 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,112 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A preserved analytic density for both lifted return maps

[The joint construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDensityGerm.lean) now provides positive analytic densities periodic in angle on $1<I<5$. Each satisfies $\rho(Tx)\det DT(x)=\rho(x)$ whenever both points belong to the strip.

Write $C$ for the section coordinates and $w$ for the magnetic section weight. The [signed density](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularLiftDensity.lean) is $D=(w\circ C)\det DC$. The [polar Jacobian](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPolarDet.lean) is $AB/2$ and [the chart Jacobian](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSectionDet.lean) never vanishes. Differentiating the local conjugacy transfers the magnetic flux identity. [Connectedness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDensitySign.lean) makes $D(0,3)D(x)$ positive everywhere on the strip.

Both graphs lie in the interior and map to themselves. The [weighted frame equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDensityFrame.lean) follows there with nonzero integrated shear. A proof of exactness on a cylinder neighbourhood and the analytic regularity upgrade remain open, as does vacuum continuation.

The targeted Lean 4.36.0 dependency closure covers 1,004 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,159 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exactness on both invariant graph collars

[The two-interface reduction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularExactGerm.lean) proves exactness on the cylinder $5/4<I<19/4$ in each set of lifted coordinates. The [scale bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphCollar.lean) $s^2|\tau|<1/4$ keeps the image in $1<I<5$. Both invariant graphs lie in $3/2\le I\le9/2$.

Integrating the density vertically from $I=3$ gives a [differentiable periodic function](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularDensityPrimitive.lean) $B$. For $\beta=B\,dx$, we have $d\beta=-\rho\,dx\wedge dI$. The determinant law implies that $T^*\beta-\beta$ is [closed](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPullForm.lean). The [Poincaré lemma on the lifted collar](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarExact.lean) gives a potential. Its increment after one turn is [constant](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPeriodicPotential.lean) and [vanishes on the graph](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGraphPeriod.lean) by translation invariance of the period integral.

The potential therefore descends to the cylinder. Analytic regularity of the graphs and vacuum continuation remain open.

The targeted Lean 4.36.0 dependency closure covers 1,011 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,191 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic corrections for the discrete rotation equation

For the selected shift $\Omega$ put $\gamma=s^2|\tau|/(4\pi)$. The [signed divisor estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotationDivisor.lean) and [summable majorants](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotationMajor.lean) give a [zero-mean inverse](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotationInverse.lean) of $v(z+\Omega)-v(z)=f(z)$ for centred periodic data. For a strip loss $\sigma$ the respective bounds on $v$ and its derivative are $48\|f\|/(\gamma\sigma^2)$ and $384\|f\|/(\gamma\sigma^3)$.

[The triangular system](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotationPair.lean) first removes the mean of the normal forcing, then chooses the free normal constant so that the tangential equation is solvable. [The scaled estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularRotationScaled.lean) assumes forcing bounded by $\gamma e$, shear bounded by $\gamma K$ and absolute mean shear at least $\gamma/K$. The normal and tangential corrections cost two and four powers of the inverse strip loss, respectively. Their derivatives cost one additional power.

The nonlinear defect estimate and convergence to analytic graphs still require proof. The linear solve alone gives no estimate on the omitted normal mean.

The targeted Lean 4.36.0 dependency closure covers 1,025 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,274 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Graph intersection bounds the full corrected defect

[One quadratic correction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionQuadratic.lean) gives a normalized error at most $C_*e^2/\sigma^8$ under explicit assumptions. The argument estimates the normal mean after updating the graph.

[Cancellation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionIdentity.lean) leaves a defect $R=mN+E$, where $m$ is the discarded normal mean and $N$ the vertical frame column. Suppose $\|E\|\le\varepsilon$. At a [graph intersection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionHit.lean), the angular mismatch has size at most $\varepsilon$. If the graph slope is bounded by $L$, the action mismatch there is at most $L\varepsilon$. Consequently $\|mN\|$ there is at most $(1+L)\varepsilon$. If the normal column on the strip is bounded by $W$ times its norm at any real point, the [full error](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionMean.lean) is bounded by $(1+W(1+L))\varepsilon$.

[The real graph criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionTrace.lean) uses agreement of the return maps, periodicity, action bounds and derivative inequalities. [The step estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCorrectionEstimate.lean) requires control of the two frame columns and Taylor remainder. Establishing these hypotheses at every step and proving convergence to analytic graphs remain open.

The targeted Lean 4.36.0 dependency closure covers 1,032 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,312 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A quadratic step from bounds on the analytic return

[The improvement theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameImprove.lean) constructs the next real periodic lift on a narrower strip. The inputs include [geometric bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameGeometry.lean) on the curve and reciprocal density, the complex determinant law, a second derivative estimate throughout a tube and [bounds on the shear and residual](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameBands.lean).

[Cauchy estimates and the area identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameColumns.lean) control both frame columns. The [quadratic Taylor bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameRemainder.lean) follows on each correction segment. [Derivative control](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameClose.lean) on a smaller strip keeps the real trace close to the [reference graph](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularFrameReference.lean). A margin of one quarter suffices for the intersection argument. The normalized next error is bounded by a constant times $e^2/\sigma^8$.

The step requires an initial analytic approximation and uniform geometric bounds along the iteration. Neither their existence nor convergence to the analytic circles follows from this single step.

The targeted Lean 4.36.0 dependency closure covers 1,051 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,496 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Convergence on a common analytic strip

[The two-interface theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIterationReduction.lean) reduces analytic parametrization and joint pressure traces to [preparation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIterationPrepared.lean) of the two finite graphs. Preparation asks for uniform bounds near each graph and analytic approximations on arbitrarily narrow strips of width parameter 7σ with residual at most Cσ⁹ and room for the corrections in both position and slope.

[The startup estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIterationStartup.lean) supplies the initial smallness inequalities. [Successive corrections](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIterationRun.lean) halve the excess strip width and reduce the allowed residual by a factor of 1,024 per step. [Convergence](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularIterationConverge.lean) on the common strip of width parameter σ yields the exact analytic circle. The neighbourhood estimates, approximations and subsequent vacuum matching remain open.

The targeted Lean 4.36.0 dependency closure covers 1,063 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,563 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — The real twist controls average shear

[The new reduction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShearReduction.lean) removes separate shear and reality hypotheses for both return maps. On a compact fundamental rectangle the maximum derivative norm of the error is strictly below the absolute twist parameter. [Periodicity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShearTwist.lean) extends the resulting positive signed derivative bound c to the entire closed collar.

For a nearby real graph the angular derivative is positive. The vertical derivative enters the shear multiplied by the positive reciprocal density and divided by two angular derivatives. With geometric bound M the [signed shear](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShearSign.lean) is at least c/M³ on the real axis, so its average cannot vanish. [One constant](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShearUniform.lean) controls every trial for these fixed data.

[The remaining inputs](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShearLocal.lean) include complex extensions with uniform geometric tube bounds and approximations with ninth-order residual. Vacuum matching remains open.

The targeted Lean 4.36.0 dependency closure covers 1,073 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,594 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform complex tubes for both selected graphs

[The reduction for both pressure interfaces](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTubeReduction.lean) supplies periodic complex extensions and positive approximation tolerances for the two selected graphs. [Power series and uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTubeScalar.lean) give the extensions locally at each real point of analyticity. [The determinant identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTubeLaw.lean) follows by continuing the real density law.

[One radius and one set of bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTubeBounds.lean) work along the entire graph by compactness modulo its period. The exact graph equation puts the return and shifted trial curve in a common ball where the derivative of the reciprocal density controls its variation.

[The remaining approximation condition](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularTubeApproximation.lean) asks for analytic lifts on arbitrarily narrow strips of width parameter 7σ. They must stay within the given tolerance in position and derivative and have defect at most Cσ⁹. Subsequent vacuum matching remains open.

The targeted Lean 4.36.0 dependency closure covers 1,091 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,661 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic tori and common pressure drops for one vacuum field

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSmoothConstruction.lean) gives two analytic tori for the same harmonic vacuum seed for every tolerance between zero and one. [JointDrops](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGermPair.lean) supplies a common measurable set of positive normalized drops of right density one at zero. For each such t, each surface carries a tangent analytic field X with squared norm equal to the seed squared norm plus 2t and an irrational winding in its retained patch.

[Fourier truncation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSmoothScalar.lean) at n modes with σ = 1/(n+1) gives real error of order σ¹². The series and its derivative approximate the real graph uniformly on strips of width parameter 32σ. [Hadamard interpolation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSmoothStrip.lean) transfers the twelfth-order residual on the real axis and a uniform bound on the wider strip to a ninth-order bound on the strip of width parameter 7σ. [The analytic circle theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSmoothCircle.lean) now applies to both sections without any approximation hypothesis.

Each trace uses the original vacuum field on its own surface. The theorem leaves open continuation and the compatibility of the two faces of an intervening vacuum annulus.

The targeted Lean 4.36.0 dependency closure covers 1,103 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,731 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Local vacuum extension at every point of both pressure interfaces

[The local vacuum theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCauchyConstruction.lean) gives a vacuum germ at every point of both tori for every selected drop. Its restriction to the nearby surface agrees with the full analytic trace. [The immersion theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCauchyImmersion.lean) applies more generally to an analytic surface with a locally exact tangential one-form.

In graph coordinates two curl equations and the divergence equation determine the derivative across the surface. [The Cauchy series](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCauchySolve.lean) converges by shrinking the tangential domain in equal steps for each coefficient. A geometric bound permits termwise differentiation. [The real equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCauchyReal.lean) follows by extending the analytic data and coefficients and taking real parts.

[The third curl component](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCauchyVacuum.lean) vanishes on the graph by symmetry of second derivatives and stays constant along vertical segments. This proves all vacuum equations locally. Gluing around a torus and matching across an annulus remain separate steps.

The targeted Lean 4.36.0 dependency closure covers 1,132 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,897 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Unique analytic vacuum fields around both tori

[The collar theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarConstruction.lean) extends each analytic trace to a vacuum field on a positive metric thickening of its entire embedded torus. The field is analytic there and unique among vacuum fields on that neighbourhood with the same trace. Both surfaces use the same set of normalized drops of density one at zero.

[Descent through the torus quotient](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarDescent.lean) ensures agreement with every representative of each nearby surface point. [Local uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarUnique.lean) propagates equality from a surface patch to a connected intersection. When [two half-radius balls overlap](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarBalls.lean), one centre lies inside both original balls. The two local fields therefore agree on the overlap. [Compactness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCollarTorus.lean) supplies a positive radius after gluing.

The two continuations use separate traces against the original seed. Their radii may depend on the drop. A single field satisfying both faces of a plasma annulus requires additional matching.

The targeted Lean 4.36.0 dependency closure covers 1,139 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 10,910 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Weak force balance for prescribed pressure jumps

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressConstruction.lean) takes any three strictly decreasing pressures and a positive permeability. It gives separate single-sheet equilibria for the two successive pressure differences using one arbitrarily large amplitude. Each is defined throughout its core and an open collar. [Poloidal circulation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressPeriod.lean) vanishes on both sides of each sheet.

A compactly supported vector field tangent to the torus [preserves its core](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressInvariant.lean) under the flow. [Differentiation of the enclosed volume](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressIntegral.lean) then gives zero integral of its divergence. Applying this fact to a localized difference of fluxes proves [the weak jump formula](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressWeak.lean). Both the magnetic field jump and each stress row jump are tangent, so [both distributional equations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressBalance.lean) hold for compactly supported continuously differentiable tests.

[Positive dilation and intersection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressPair.lean) preserve right density one at zero and permit a common amplitude. Each construction still uses the original seed inside its own interface. A two-sheet equilibrium needs the field continued across the first sheet to serve as the inside field at the second.

The targeted Lean 4.36.0 dependency closure covers 1,157 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,043 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Nonzero circulation and three-region force balance

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWindingConstruction.lean) gives a branch on each of two analytic seed tori. For every sufficiently small \(u>0\), the normalized pressure drop is \(u^3\). The winding moves by between \(u^2\) and \(2u^2\) in the direction of the original winding. The poloidal period coefficient \(b\) has that same sign and satisfies \(cu^2<|b|<Cu^2\) for fixed positive constants. Scaling the field by \(L\) gives circulation \(2\pi Lb\). Each trace has a unique vacuum continuation on a collar whose thickness may depend on \(u\).

[The three-region theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStressStack.lean) proves weak magnetic and stress balance given a common vacuum field on a neighborhood of the closed middle shell, tangency and the two jump laws. The branches above start independently from the seed field. Constructing a second interface for the continued field and cancelling the current remain open.

The targeted Lean 4.36.0 dependency closure covers 1,165 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,125 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A prescribed pressure jump with arbitrarily small nonzero current

[The first sheet](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCurrentConstruction.lean) is a weak equilibrium at the outer seed torus for any prescribed pressures \(P>Q\) and \(\mu>0\). Given a current tolerance \(\tau>0\) and amplitude threshold \(M\), the construction gives \(L>M\), \(L>0\), zero inner circulation and \(0<|2\pi L\beta/\mu|<\tau\) on the outer side. The weak equilibrium extends through the core and a vacuum collar.

[The scaling proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCurrentScale.lean) takes \(u=v^2\), \(L=\sqrt{\mu(P-Q)}/v^3\). Then \(L^2u^3=\mu(P-Q)\) and \(|\beta|<Cv^4\), so the physical current tends to zero with \(v\). This first sheet still needs a compatible second interface for the continued field to cancel the current.

The targeted Lean 4.36.0 dependency closure covers 1,167 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,130 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact current cancellation on a common torus

[The coincident construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoincidentConstruction.lean) realizes the two pressure laws for \(P>Q>H\) at an arbitrarily large common amplitude. On the outer seed torus the two meridional circulation jumps are exactly opposite at every azimuth, each nonzero and below any prescribed positive tolerance after division by \(\mu\). Both intermediate and total traces have analytic vacuum extensions.

Write \(u^3=\mu(P-Q)/L^2\) and \(t=\mu(P-H)/L^2\). The total winding moves by less than \(Kt\) from the seed, and the two trace windings differ by between \(u^2/2\) and \(3u^2\). The [two laws](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularCoincidentJump.lean) hold on one torus. Separate weak equilibria share the seed field. A positive-width shell and pointwise angle separation still require proof.

The targeted Lean 4.36.0 dependency closure covers 1,172 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,146 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A common vacuum collar from uniform analytic data

[The uniform extension theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularUniformWinding.lean) takes an embedded analytic torus \(K\), a vacuum seed \(B\) with immersed seed data, winding traces \(X_i\) and nonzero scales \(s_i\). Assume the normalized differences \((X_i-B\circ K)/s_i\) have [common bounded complex lifts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularUniformCauchyReal.lean) locally around each parameter point. Then all traces extend to vacuum fields \(V_i\) on the same positive metric thickening of the whole torus. Both \(\|V_i-B\|\) and \(\|D V_i-D B\|\) are bounded there by \(C|s_i|\), with one constant independent of the index.

The proof controls the analytic evolution and its derivatives, passes through [fixed immersion charts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularUniformImmersion.lean) and [glues the whole family](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularUniformCollar.lean). Applying it at the winding separation scale still requires deriving the normalized complex bounds from the Newton traces. The existence of a distinct second sheet remains open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,182 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,168 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform vacuum control for the constructed intermediate field

[The combined theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledConstruction.lean) fixes a positive collar radius and a constant \(N\) before choosing pressures, current tolerance or amplitude threshold. At the coincident interfaces write \(u^3=\mu(P-Q)/L^2\). On that entire collar the normalized intermediate vacuum field \(V\) satisfies \(\|V-B\|,\|DV-DB\|\le Nu^2\) relative to the seed \(B\). The two circulation jumps cancel exactly and the windings remain separated on the same torus.

[Rescaling the Newton schedule](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledBudget.lean) multiplies step \(n\) by \(a^{2^n}\), preserving the strip widths. [Period uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledUnique.lean) lets the smaller iteration realize the selected period. Taking \(a\) proportional to \(u^2\), the [analytic inverse](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledInverse.lean) and [normalized potentials](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledNormalized.lean) supply the uniform surface data for [the common collar](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularScaledCollar.lean). The proof still needs a distinct invariant second surface with exact cancellation and a pointwise angle estimate.

The targeted Lean 4.36.0 dependency closure covers 1,203 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,267 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Pointwise separation of both pairs of traces

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAngleConstruction.lean) gives a constant \(g>0\) before the pressures or amplitude are chosen. At every point of the common torus, the normalized middle field \(V\) satisfies \(\|V-lB\|,\|V-lW\|\ge gu^2\) for every real \(l\), where \(B\) is the seed and \(W\) the total-jump field. Here \(u^3=\mu(P-Q)/L^2\). The [total branch](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAngleTotal.lean) has its own fixed collar with field and derivative errors bounded by a constant times \(\mu(P-H)/L^2\).

The proof uses [irrational averaging](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAngleAverage.lean). The normalized potential difference has small derivative along the seed flow by the pressure law. Horizontal finite differences change little along a fixed finite segment of that flow. Uniform density of those segments and a Lipschitz bound give [pointwise control](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularAnglePointwise.lean) of the poloidal derivative by its period. Projecting perpendicular to the seed gives the first separation estimate. The total branch is close enough to the seed to preserve the second estimate. This argument does not require the sharper Taylor expansion in the paper. Moving the second sheet to enclose a positive-width shell remains open.

The targeted Lean 4.36.0 dependency closure covers 1,212 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,289 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform control of the magnetic return and its derivative

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistConstruction.lean) retains a section witness for the outer seed torus. On a fixed closed neighborhood of its full section curve, the magnetic return and its first derivative vary uniformly with the vacuum field in the real C¹ topology on the smaller of the two physical collars. The neighborhood is chosen before the error tolerance. The nearby returns are real analytic and their trajectories stay inside the collar with positive angular speed through both ends of the turn.

[The flow argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistJoint.lean) translates each seed orbit to zero, uses a bounded auxiliary equation to construct nearby paths and proves that they solve the original equation. The variational equation gives a limiting derivative. Applying the same proof to the constant family identifies that limit with the seed derivative. [Compactness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistUniform.lean) gives uniform estimates.

The theorem gives a field tolerance and separately retains the two pressure branch bounds. For fixed pressures the bounds tend to zero with increasing field scale. No quantitative return rate or common complex strip follows here. Transferring twist and constructing a distinct second interface remain open.

The targeted Lean 4.36.0 dependency closure covers 1,232 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,358 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Strict twist for both normalized pressure branches

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistTwisting.lean) fixes an open set in the lifted section chart whose image covers the entire outer seed section curve. It chooses a sign and a strictly positive lower bound for the signed angular derivative with respect to the action. For any prescribed pressure drops and arbitrarily large minimum amplitude, the selected scale makes both normalized vacuum returns satisfy this same bound there. [BranchTwist](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistApply.lean) applies to every vacuum field satisfying the respective collar estimates in SeparatedTraces.

[The lifted section](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistGraph.lean) lies strictly inside the action strip before and after return. Local analytic inverses transfer the angular derivative by the chain rule and joint dependence on field and launch. [Uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistGlue.lean) within one radian of the seed lift gives a single degree-one lift analytic on the chosen open set. Compactness makes the field tolerance uniform.

These estimates concern real coordinates. A fixed complex domain with uniform analytic bounds, a displaced invariant torus and period matching on that torus still require proofs.

The targeted Lean 4.36.0 dependency closure covers 1,245 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,392 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Invariant magnetic area on a fixed periodic band

[The simultaneous construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistAnnulus.lean) supplies a continuous periodic graph whose section image is the whole outer seed curve. A single radius chosen before the pressure drops gives the open band |I − f(x)| < r. Both normalized branches have analytic, degree-one, strictly twisting lifts on this band. Each lift is injective with positive Jacobian and has an analytic inverse on its open image.

[The physical flux identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistConserve.lean) follows from the variational equation and cylindrical divergence along each orbit. In lifted coordinates the density is the azimuthal component times the chart determinant, multiplied by the determinant at one reference point to fix the sign. [The area theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistPreserve.lean) proves positivity and analyticity on the band and its image, periodicity and the exact weighted Jacobian identity.

The theorem does not require the image to equal the band. Its width measures action in a section chart. The pressure sheets still coincide in physical space. Establishing a displaced invariant torus with the required periods remains open.

The targeted Lean 4.36.0 dependency closure covers 1,261 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,444 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Prescribed irrational rotations on the central graph

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistDynamics.lean) connects the actual returns to the two prescribed irrational winding labels. For each normalized field satisfying its collar bounds and trace identity, [CentralBranch](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistCentral.lean) gives a regular analytic parametrization of the full outer section curve, injective modulo one turn. The physical return adds 2π times the prescribed winding to this parameter.

[Inverting the winding label](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistLabels.lean) gives a global analytic change of coordinates on the torus. The straight lines in these coordinates [solve the field-line equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistMotion.lean), so the conjugacy follows from uniqueness over the full turn. In the section chart each lifted map sends the central graph onto itself by an increasing degree-one homeomorphism.

The two parametrizations may differ. The lift integer and the orientation relating the physical winding label to the chart angle need separate accounting. Neither the central graph nor the common section band supplies a distinct second pressure interface.

The targeted Lean 4.36.0 dependency closure covers 1,273 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,478 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact angular shifts for the two analytic graph parametrizations

[The simultaneous construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistExact.lean) selects both physical windings within a quarter turn of the outer seed winding. In the seed chart each angular translation is exactly 2π(k − x) for its physical winding x and the original integer k. The normalized translation satisfies the same Diophantine bound as x. The periodic graph height is analytic.

[The orientation calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistReversed.lean) uses the meridional slice at azimuth zero. Its section parameter is the negative of the poloidal label. Reversing the inverse winding label and composing with the phased seed graph gives an increasing analytic degree-one coordinate L with analytic inverse and 1/4 ≤ L′ ≤ 3. [The lift bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistBound.lean) adds the seed distortion of at most π, the perturbation of less than one radian and a shift difference of less than π/2. This puts the error strictly inside one turn, allowing the integer ambiguity to be removed.

[The exact conjugacy](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistMarked.lean) holds on the central graph. The estimates do not yet construct a nearby invariant graph at a different winding or show period matching on a displaced torus.

The targeted Lean 4.36.0 dependency closure covers 1,283 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,504 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Complex estimates for nearby rotations of each selected field

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistComplex.lean) gives [complex trial data](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistPrepared.lean) for each matching normalized field on either pressure branch. The analytic lift, the reciprocal magnetic density and the parametrization extend near the central graph. The exact return identity holds on a complex strip. Changing the target angular shift introduces an error bounded by a constant times the absolute change, on that same strip.

[Uniform estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistPrepare.lean) cover nearby trial curves satisfying the stated derivative, position and residual bounds. They include the complex weighted Jacobian law, derivative bounds for the return and density, and a positive lower bound on the norm of the mean shear. Each strip and its constants may depend on the chosen field. The theorem fixes them before varying the target shift.

These are hypotheses for a correction step. The graph intersection argument, correction estimates for the required frequencies, convergence to a displaced graph and the pressure matching on the displaced torus remain to be verified.

The targeted Lean 4.36.0 dependency closure covers 1,299 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,552 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Intersection of nearby trial curves with their magnetic returns

[The two-branch result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistIntersection.lean) supplies an intersection estimate for each fixed normalized magnetic return. The radius and slope bound work for every real analytic trial in the specified neighbourhood and every target shift. They can depend on the field.

[Action preservation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistHomotopy.lean) uses a vertical primitive of magnetic area based at the invariant graph. Integrating along a homotopy from that graph to the trial cancels the two periodic edges. The determinant law identifies the two area integrals, and both base actions vanish. [Equal actions force intersection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistMeet.lean) because two disjoint increasing graphs would be strictly ordered in the primitive coordinate.

[The trace estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularPersistData.lean) controls angular monotonicity before and after return and converts one intersection into the graph bound for the correction step. This leaves the iteration for the required frequencies, separation of a displaced graph, suspension and pressure matching open.

The targeted Lean 4.36.0 dependency closure covers 1,317 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,599 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — One quadratic correction for rotations of exponent six

[The correction theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixStep.lean) uses the local intersection property to remove the mean obstruction after updating a trial. It assumes the trial, analytic frame, reality and size bounds stated there. The rotation divided by two pi must satisfy the retained inequalities of exponent six.

[Fourier division](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixInverse.lean) costs seven inverse powers of the strip loss for the solution and eight for its derivative. [Two successive solves](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixPair.lean) give the normal and tangential corrections. With strip loss $3\sigma$ and $D=\sigma^4/10000$, the new normalized error is bounded by a fixed coefficient times $e^2/D^8$. The position and tangent estimates cost at most a constant times $e/D^5$.

Iteration requires a schedule controlling both losses and a limit inside the magnetic chart. Displacement, suspension and pressure matching remain separate steps.

The targeted Lean 4.36.0 dependency closure covers 1,328 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,637 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic invariant curves at nearby retained rotations

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixConstruction.lean) gives local persistence for both normalized pressure returns. For each fixed admissible field and positive arithmetic constant, [the precise statement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixLocal.lean) covers every sufficiently close shift whose ratio to two pi obeys the retained inequalities of exponent six. It supplies a common complex strip and a real position and tangent bound proportional to the change from the central shift.

[The iteration](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixRun.lean) halves the strip losses at each step and reduces the error allowance by a factor of $2^{34}$. The proof tracks the complex neighbourhood and the real displacement separately. [The limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixLimit.lean) solves the return equation exactly. A late iterate has a tube containing each limiting point, so the return is continuous there.

The estimate compares each solution with the central curve. Pairwise dependence on parameters, the side of displacement, suspension to a spatial torus and pressure matching remain open.

The targeted Lean 4.36.0 dependency closure covers 1,337 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,661 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Ordered invariant curves on both sides of the section graph

[The two pressure branches](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixOrdered.lean) now have [strictly ordered nearby lifts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixFlanks.lean) for central rotations satisfying the exponent-three condition. [Retained shifts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixSides.lean) of exponent six approach the central shift from both directions. Each curve is analytic with angular derivative at least one eighth.

[Distinct shifts cannot share a point](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixDisjoint.lean) because the angular discrepancy on a shared orbit would grow linearly while the two corrections to the identity stay bounded. [Strict twist](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixOrder.lean) determines the sign of the vertical gap from the sign of the rotation change and the twist orientation.

The result concerns section curves for each fixed normalized magnetic field. Spatial suspension, estimates across parameters and pressure matching remain open.

The targeted Lean 4.36.0 dependency closure covers 1,344 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,679 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Embedded analytic field tori disjoint from the original surface

[The combined construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepConstruction.lean) supplies embedded analytic field tori in the vacuum collar for each fixed admissible field on either branch. Every sufficiently close distinct retained shift gives an irrational field torus. Its straight-line winding is the section marking integer minus the shift divided by two pi.

[Analyticity across the seam](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepLaunch.lean) follows from uniqueness of the magnetic trajectories and joint analyticity in the launch point and time. [The embedded torus theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepTorus.lean) proves injectivity modulo periods and verifies field tangency for every positive rescaling.

[Separation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepFlanks.lean) uses disjointness on the physical launch section, positive cylindrical radius and uniqueness at each azimuth. [The original torus](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepCover.lean) is covered by the trajectories from its central section. This compares trajectories of one fixed field. Identifying the exterior side, controlling the periods and solving the new pressure jump on the moved surface remain open.

The targeted Lean 4.36.0 dependency closure covers 1,361 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,738 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Poloidal circulation on the displaced surfaces

[The two-branch construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepConserved.lean) preserves poloidal circulation between the original and displaced tori for each fixed vacuum field. [The equality](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepCirculation.lean) holds at any pair of toroidal angles.

[The central lift](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepBase.lean) recovers the marked launch loop with its original phase. [A smooth deformation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepDeform.lean) interpolates lifted angles and signed distances in the vertical direction from the section graph. The entire deformation stays in the launch band. [The vacuum homotopy argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepLoop.lean) then preserves circulation. Both launch loops use the negative poloidal parameter, fixing the orientation in the comparison.

The result controls one period for a single field at a time. Exterior orientation and the pressure jump on the displaced torus remain open.

The targeted Lean 4.36.0 dependency closure covers 1,368 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,758 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior analytic tori for the two realized pressure fields

[The combined theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepConstructionOuter.lean) applies the exterior construction to [the same two fields](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepRealized.lean) realizing the pressure traces. For each field there are arbitrarily close distinct retained shifts whose embedded analytic field tori avoid the entire closure of the central core.

[The sign test](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepExterior.lean) starts at a highest point of the original section. A local inverse gives a point of the launch band strictly above that height. The upward ray misses the torus and cannot lie in the bounded core. Path connectedness propagates this conclusion along the selected side of the band and [around each displaced torus](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepOutside.lean).

[Physical circulation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSweepFamily.lean) equals $L(2\pi\beta)$ on the intermediate family and zero on the total-jump family. These are separate families. The new pressure jump must still be solved on the displaced intermediate surface.

The targeted Lean 4.36.0 dependency closure covers 1,376 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,777 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Closed shell containment for both realized fields

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellConstruction.lean) now supplies exterior tori with nested cores and [the geometric conditions for the three-region balance theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellThreshold.lean). The closure of the original core lies inside the displaced core. The closure of the displaced core minus the original open core lies entirely in the collar where the selected field is vacuum.

[The swept parametrizations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellClose.lean) approach the central parametrization in position and first derivative for each fixed field. [The central image](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellOriginal.lean) agrees with the original surface. A compactness argument converts small changes in parameter coordinates to small Lipschitz displacements in physical space.

[An ambient homeomorphism](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellAmbient.lean) realizes that displacement while fixing the axis base point and every point outside the collar. [Transport of the path components](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellHomeo.lean) gives the required containment. The second jump with a new exterior field on the moved surface remains open.

The targeted Lean 4.36.0 dependency closure covers 1,397 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,849 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Arbitrarily small errors at a distinct second interface

[The new theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellTrialConstruction.lean) keeps the scale and both vacuum continuations fixed. For any positive tolerance there are exterior magnetic tori of the intermediate field arbitrarily close in frequency to the central torus. On each selected surface the physical exterior field is within that tolerance of a tangent vector at every point. Its squared norm differs from the prescribed second pressure level by less than the same tolerance uniformly. The first interface stays exact. The shell may shrink to zero thickness.

[The potential](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellMarked.lean) of each swept field is real analytic on the angular cover. Its two increments are constant. For poloidal and toroidal coefficients b and c and straight winding ω, [the action](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellAction.lean) satisfies bω+c > 0. The zero poloidal period branch recovers the original immersed seed hypotheses. [The error estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellDefect.lean) uses compactness of the central torus and its tangent data. An exact second jump at positive separation and the subsequent coil and stability conclusions remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,409 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,901 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact magnetic balance across two distinct interfaces

[The combined theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellBalanceConstruction.lean) constructs three vacuum regions with distinct interfaces. The first pressure jump is exact. The physical intermediate field is unchanged across the shell. On each selected outer surface the new exterior field is exactly tangent, with zero meridional circulation. The two current increments therefore cancel. The assembled magnetic field has zero distributional divergence. Its outer squared-norm jump misses the required value by less than any prescribed positive tolerance, uniformly on the selected surface.

[Period transport](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellFlux.lean) uses a change of parametrization and a homotopy within the original exterior collar. [Orthogonal projection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellProject.lean) preserves the pulled-back one-form and subtracts precisely the squared normal component from the squared norm. [Vacuum continuation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellCorrected.lean) realizes this projected trace in a new collar. [The balance theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularShellTwoFaces.lean) gives weak force equilibrium if the outer jump is exact. Neither the shell thickness nor the exterior collar width has a uniform positive lower bound in this construction. Exact matching, exterior straightening, finite coils and stability remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,418 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,924 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Pairwise Lipschitz control of invariant curves on a common complex strip

[The combined theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixDependenceConstruction.lean) now supplies a Lipschitz family of section curves for each fixed pressure continuation. On a common complex strip the difference of any two normalized lifts is bounded by a constant times the difference of their retained angular shifts.

[Restarting the iteration](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixRestart.lean) at a solved curve makes the initial residual proportional to the change in target rotation. [Uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixUnique.lean) follows by matching angular coordinates at two consecutive iterates, using twist to identify the point and then using density of the irrational orbit. The equality up to phase continues holomorphically. [Fixing the phase](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixPin.lean) at angular coordinate zero gives [the pairwise estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularSixLipschitz.lean). The constants can depend on the chosen field and arithmetic cutoff. The analogous pressure iteration and uniform estimates as the pressure scale changes are still needed for the separated exact jump.

The targeted Lean 4.36.0 dependency closure covers 1,431 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 11,968 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact weak equilibrium for a small additional pressure drop

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpConstruction.lean) now gives [two families](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpTraces.lean) of separated, distributionally balanced pressure interfaces. Start with either vacuum continuation as the intermediate field. Choose one of the exterior tori and a tolerance on the exterior period coefficient. There is then a positive interval of additional pressure drops on which both jumps are exact. The new exterior field is vacuum in a collar, tangent and straightened with the same irrational winding as the intermediate field on that torus. Its period coefficient lies within the chosen tolerance of the intermediate value. Starting with the zero-period continuation makes the final circulation arbitrarily small.

[Arithmetic accumulation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpSides.lean) uses rational spacing and a dyadic sum to retain exponent three on both sides. [The analytic iteration](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpOrbitControl.lean) controls changes from an arbitrary initial meridional period. [The exact stack](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpStack.lean) obeys distributional magnetic and force balance. This additional drop is selected after separation. The construction does not impose an independently prescribed second drop or exact cancellation of the final current.

The targeted Lean 4.36.0 dependency closure covers 1,452 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,086 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact separated equilibria with zero meridional periods

[The theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadConstruction.lean) starts from any first pressure drop and arbitrarily large amplitude threshold. It gives exterior magnetic tori of the zero-period continuation accumulating at the original torus. For each such shell a density-one set of positive normalized second drops gives [exact distributional equilibria](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadStacks.lean) with zero meridional circulation in all three regions. Both sheets have zero net current individually.

[The arithmetic argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadSides.lean) perturbs coprime one-sided rational approximants by the signed quantity √2/(8q²). [The quadratic norm](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadQuadratic.lean) gives a point-dependent exponent-one bound. Simultaneously [the exponent-three constant](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadNear.lean) stays uniform for the return-map theorem. This enables [zero-period selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadWindow.lean) on the displaced surface itself. Independent prescription of both drops, opposite nonzero currents, the required angular separation, coils and stability remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,460 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,112 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Prescribed central and exterior pressures with zero sheet currents

[The new theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadEndpoints.lean) fixes any central and exterior pressures P > H, permeability and amplitude threshold. It supplies separated shells with irrational field lines at the interfaces. After choosing the surfaces, the intermediate pressure Q can be selected strictly between the endpoints and arbitrarily close to H. All meridional circulations vanish. The exterior field is defined on a vacuum collar. Both magnetic divergence and force balance hold distributionally.

[The normalization](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadNormalize.lean) selects a positive second drop s from the density-one set, with first normalized drop t. The new amplitude satisfies L² = μ(P−H)/(t+s). As s tends to zero the amplitude approaches its original value and Q approaches H. [Rescaling](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadRescale.lean) preserves both jump equations with this single amplitude. The intermediate pressure is selected, and the theorem leaves opposite nonzero currents, angular separation, coils and stability open.

The targeted Lean 4.36.0 dependency closure covers 1,464 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,118 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Forced alignment at both zero-current interfaces

[The alignment theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularBadAlignment.lean) uses the very same exterior field that gives distributional equilibrium. At a point on each sheet the inward trace is a scalar multiple of the outward trace with absolute multiplier strictly below one. The points are on distinct surfaces.

The vanishing meridional periods allow a linear combination of the two potentials to be periodic in both angles. At an extremum its differential vanishes. Tangency makes the corresponding combination of the fields zero, and the strict pressure drop gives the norm inequality. This rules out everywhere independent traces on either zero-current sheet. It leaves open a shell carrying a nonzero intermediate period and opposite sheet currents.

The targeted Lean 4.36.0 dependency closure covers 1,469 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,125 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Opposing currents on separated pressure sheets

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpOpposedConstruction.lean) prescribes the first pressure drop and an upper bound on the first current. On a fixed displaced interface the second sheet current can be chosen with opposite sign and strictly smaller magnitude for every sufficiently small additional pressure drop. The exterior period remains nonzero.

At equal pressure, the difference of potential gradients satisfies a homogeneous linear equation along the seed trajectories. Contact propagates along one whole trajectory and forces equality of windings. Different windings therefore give uniformly independent traces. Evaluating the difference of potentials at critical points in the two coordinate systems orders the periods strictly. Analytic dependence preserves this sign for small pressure drops. The outer angle estimate for positive drops remains to be proved.

The targeted Lean 4.36.0 dependency closure covers 1,482 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,151 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Independent traces across both pressure drops

[The theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpAngleConstruction.lean) gives independent traces on both interfaces of the same distributional equilibrium for every sufficiently small positive second pressure drop. Each distance from the opposite field line is bounded below uniformly in position. The bounds may depend on the chosen equilibrium.

In the coordinates straightening the exterior winding, alignment is equivalent to one scalar directional derivative equalling the intermediate winding. This derivative depends jointly continuously on pressure and the angles, by uniform convergence of the label derivatives in the Newton iteration. Compactness and periodicity propagate avoidance of that value from zero pressure jump to a short interval. The two sheet currents have opposite signs with a nonzero residual. Neither exact cancellation nor a stability theorem follows from this result.

The targeted Lean 4.36.0 dependency closure covers 1,491 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,186 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A pressure interval at prescribed endpoints

[The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularJumpEndpoints.lean) allows any central pressure P above an exterior pressure H. On the same two distinct sheets, every intermediate pressure Q in a nonempty interval immediately above H gives a weak equilibrium with independent traces. The field scale varies with Q and stays above a prescribed threshold. In particular one may take H = 0.

The proof starts with a first drop P − H and a variable auxiliary exterior pressure below H. Rescaling all fields together and adjusting the constant pressure offset gives the desired endpoints. The two sheet currents are nonzero with opposite signs. The outer magnitude and the magnitude of the residual are each strictly smaller than the inner magnitude, which is below the given tolerance. Exact cancellation and unrestricted intermediate pressures remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,495 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,194 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic frames for the stability argument

[The frame theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallEndpoints.lean) supplies analytic components in the two angle coordinates for the actual traces on both sheets, retaining the exterior equilibrium witness. The frame determinant never vanishes. On a compact angle cell, the sum of the absolute values of a covector on the two directions controls its norm.

The inverse coefficients are analytic and inherit the periods. The product rule now expresses a weak derivative test in any fixed direction as two tests along the fields and a term without derivatives of the test function. Estimating these tests by the magnetic energy, controlling low frequencies and establishing the full stability statement remain to be done.

The targeted Lean 4.36.0 dependency closure covers 1,503 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,211 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A conditional energy estimate for two moving sheets

[The Fourier criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallEnergy.lean) derives an energy lower bound and controls the two squared half-derivative norms from two weighted derivative tests, finitely many estimates along irrational windings, a separate mean test on each surface and a lower bound on the second variation. Weighted duality bounds the high frequencies. The finite tests for the inner sheet are chosen first. The estimate tolerates a finite coupling cost multiplying the outer displacement, since the outer tests can then be made more stringent.

These are sufficient conditions on Fourier data. The geometric test estimates for the actual plasma, the energy variation formula and stability under perturbations still require proof.

The targeted Lean 4.36.0 dependency closure covers 1,510 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,251 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Analytic Fourier extension into a flat collar

[The cylinder extension](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCylinder.lean) realizes a finite Fourier polynomial as the boundary value of an analytic function. Parseval on each angular face and explicit differentiation bound the integrated squared first-order norm by the squared half-order norm of the polynomial. The squared first-order norm on the opposite face is bounded by the same quantity divided by the height.

These are actual integrals with normalized angular measure on a flat cylinder. The opposite-face estimate gives a way to handle a moving second boundary after the first spacing is fixed. Coordinate changes, the geometric flux inequalities and the physical second variation remain to be verified.

The targeted Lean 4.36.0 dependency closure covers 1,517 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,310 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Weighted tests for the inverse frame

[The weighted extension theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFrameExtension.lean) applies to the analytic frames of the two pressure sheets. For either coefficient expressing a fixed coordinate direction in the frame, multiply a trigonometric polynomial by that coefficient. Its analytic periodic extension has squared first-order bulk norm at most a fixed multiple of the original polynomial’s squared half-order norm. The opposite-face estimate has the additional inverse-height factor.

The product estimate uses a uniform bound on the coefficient and its first derivatives. The geometry of the actual plasma regions still enters through the transfer of these flat tests to volume flux estimates.

The targeted Lean 4.36.0 dependency closure covers 1,524 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,337 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A collar test criterion for the two-sheet energy

[The criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCriterion.lean) controls the energy and both half-order norms assuming directional flux bounds on analytic collar tests, a squared-integrable density with Parseval control, finitely many tests in an irrational direction, the two mean bounds and the lower bound on the second variation. The proof estimates the two terms produced by the inverse frame using the weighted extensions. The derivative of the coefficients contributes a bounded term of order zero.

This removes the separate Fourier derivative estimates from the hypotheses. Relating the irrational directions to the actual angular coordinates, deriving the bulk inequalities and verifying the second variation are further steps.

The targeted Lean 4.36.0 dependency closure covers 1,531 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,385 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Straight directions for both pressure sheets

[The straight-face result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallStraightEndpoints.lean) reparametrizes each sheet by its exterior winding coordinate. The image is unchanged. The inverse label preserves embeddedness, the tangent frame and analyticity. In these coordinates the exterior field is the image of the constant winding direction multiplied by a positive analytic speed.

The two test faces come from the same equilibrium, with the inner coordinate system fixed first. Multiplying the surface density by the speed converts the finite directional tests into the tests of the exterior field. The corresponding high-frequency estimates and physical stability hypotheses remain to be established.

The targeted Lean 4.36.0 dependency closure covers 1,537 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,402 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — The exterior clock in the energy criterion

[The clock-weighted energy theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallClockEnergy.lean) uses the Fourier coefficients of the surface density multiplied by the exterior speed. The positive lower bound on speed controls division by it in the dual estimate. For the derivative tests, multiply the two inverse frame coefficients by the speed before extending the test functions. This keeps the original field directions in the flux hypotheses.

Both straight faces of the equilibrium provide the required coordinates. The result is conditional on the collar and finite tests, the density assumptions and the second variation bound.

The targeted Lean 4.36.0 dependency closure covers 1,543 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,438 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Eliminating the finite directional test hypotheses

[The thin collar criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallThinEnergy.lean) derives all finite directional tests by extending each Fourier character constantly in the normal coordinate. The first thickness threshold is chosen before the second sheet. The threshold for the wall may then depend on the chosen sheet and spacing.

The inward flux estimate may use a separate fixed collar. Only the outward estimate is used for the small low modes. The mean pairing, the density hypotheses, the bulk flux bounds and the lower bound on the second variation remain inputs.

The targeted Lean 4.36.0 dependency closure covers 1,546 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,451 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — The energy criterion for continuous densities

[The density theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDensityEnergy.lean) replaces the abstract assumptions on the Fourier coefficients and dual norm by proofs for continuous complex densities. Parseval in each variable, with dominated summation across the other integral, yields the exact squared norm on the angular cell. Cauchy–Schwarz supplies the dual estimate. Only the restriction of the linear functional to continuous tests is used for flux.

The remaining inputs are integral flux estimates in collar coordinates, the separate mean estimates and the lower bound for the physical second variation.

The targeted Lean 4.36.0 dependency closure covers 1,551 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,472 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Energy control from volume and boundary pairings

[The pairing criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPairingEnergy.lean) takes continuous volume and boundary coefficients in a collar chart. It bounds the integrated pairings against derivatives of a test function and the value term used for a cutoff. The far face takes only values and tangential derivatives. The toroidal pairing against one bounds the missing mean. These calculations give the directional and mean inequalities with a common factor of 32.

Deriving these identities and coefficient costs from the physical domains, bounding the signed curvature term and proving the second variation formula remain open.

The targeted Lean 4.36.0 dependency closure covers 1,557 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,529 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Signed curvature on both moving interfaces

[Both equilibrium faces](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCurvedEndpoints.lean) now have a positive area density, a choice of periodic unit normal and the two tangential velocities on the same surface. The normal may be chosen with either sign. In the convention of the paper, use the negative of the outward normal in the normal component of the second derivative.

[The energy estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCurvedEnergy.lean) uses the difference of these two normal components integrated against squared displacement and surface area. The flux tests use displacement times area density. The first thickness threshold only needs the first curvature bound. After the outer face is fixed its own curvature cost is absorbed by taking the wall sufficiently close. This removes a uniform outer curvature hypothesis from the conditional estimate.

The component pairing identities and their costs are still hypotheses. Identification with the physical second variation, including normalization and orientation, and the geometric estimates for the volume collars remain open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,568 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,602 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Second variation along a fixed motion

[Pressure balance](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBalanced.lean) now links the two faces to the unscaled vacuum fields in the constructed equilibrium. Along the negative of the chosen normal, the derivative of the exterior minus interior total pressure gives the signed curvature difference. A moving normal segment has the corresponding quadratic pressure work, even when its endpoint changes sign.

[The integrated surface limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMotion.lean) and [the bulk calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBulkLimit.lean) use dominated convergence under stated integrability hypotheses. The magnetic and adiabatic terms require only first derivatives of the field difference and volume change.

[The two-interface result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMotionEnergy.lean) starts with the bulk limit and adds both moving surface integrals. Under the component pairing hypotheses it controls the weighted half derivatives and gives a positive quadratic lower bound along each fixed motion with positive bulk coefficient. The interval can depend on the motion. Still needed are the physical reduction to this subtracted expression, the geometric identification and bounds of the pairings, and the corresponding regularity and domination results. This does not establish general nonlinear stability.

The targeted Lean 4.36.0 dependency closure covers 1,581 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,682 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Finite energy comparison for three regions

[Regional subtraction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallRegion.lean) starts with the original change in magnetic and adiabatic energy in reference coordinates, scaled by twice the permeability. It uses the fixed pairing with the equilibrium field to complete the square. Adding the linear volume term to compression leaves a change in integrated total pressure.

[The three-region comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallComparison.lean) combines the core, shell and vacuum contributions. Given their signed swept volumes weighted by total pressure, the excess is exactly the normalized bulk change plus the two moving surface terms. The factors of field amplitude and angular area are included.

[Pathwise energy growth](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPathEnergy.lean) now applies to this original normalized energy change assuming the three sweep identities, conservation of the pairings, the bulk limit, domination of the surface quotients and the component estimates. The geometric derivation of these hypotheses from physical deformations and the cut flux constraints remains open in Lean. The result gives no uniform neighbourhood over all paths.

The targeted Lean 4.36.0 dependency closure covers 1,586 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,768 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Conserved magnetic pairings in both plasma regions

[The plasma pairing theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFrozen.lean) applies to the scaled fields in the curved stack with its inner frame. The core and shell each admit a displacement radius. For any locally continuously differentiable displacement smaller than this radius, the frozen field law implies the pairing used in the energy subtraction. The radius keeps the straight interpolation inside the vacuum extension.

[Weak tangency](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTangent.lean) follows by localizing a scalar test times the reference field and using the divergence theorem for fields tangent to a torus. In the shell one subtracts the two core integrals. [Transport](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTransport.lean) uses curl symmetry to express the interpolation derivative as an exact differential and integrates it by Fubini.

The outer vacuum requires a different argument because the transported field may vary with fixed cuts. The signed volume changes, component controls and physical realization of the paths are also still open in Lean.

The targeted Lean 4.36.0 dependency closure covers 1,594 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,802 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Vacuum pairing from two conserved cut fluxes

[Vacuum transport](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallVacuumCuts.lean) compares two product charts by contracting each to the same equilibrium surface inside the vacuum extension. Curl symmetry converts the derivative to a periodic gradient. For continuous fluxes annihilating such gradients, the surface potential leaves only its two periods. Fubini identifies their coefficients with integrated cut fluxes.

[Reference coordinates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallVacuumPair.lean) recover the magnetic cross pairing for the exterior branch of the curved stack under the stated flux pullback equations and injectivity of the reference chart on the open cell. The parameter seams and their images have zero volume. This step includes the Jacobian and uses the same exterior field as the equilibrium.

The admissible charts, their flux regularity, signed sweep identities and uniform component estimates must still be realized. The argument currently uses continuous fluxes in the charts and makes no assertion about arbitrary square-integrable vacuum variations.

The targeted Lean 4.36.0 dependency closure covers 1,606 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,859 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Normal collars and signed volume integrals

[Normal coordinates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTubeInjective.lean) are injective away from the angular seams for a common positive thickness on each fixed face. A continuous unit normal is automatically analytic here. [The volume factor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTubeFactor.lean) divided by surface density equals one at height zero and stays between one half and two on a thinner collar.

[The pressure sweep](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSweepRadius.lean) equals the integral over the positive layer minus the integral over the negative layer in physical space. This applies to every sufficiently small continuous height using the computed volume factor, with pressure continuous in a neighbourhood. [Nearby charts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTubeChart.lean) satisfy the straight homotopy requirement in the same surface coordinates.

One still needs to match the surface parametrizations, fix the outward orientation and prove that the signed layers represent changes of the three regions under the admissible deformations. Flux estimates and regularity of these motions also remain open.

The targeted Lean 4.36.0 dependency closure covers 1,617 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,941 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Matched straight angles and variable wall heights

[The matched face](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMatched.lean) has both the straight exterior field direction and a winding trace for the same field and jump. The inverse label preserves both periods of the potential.

[The graph chart](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallGraphChart.lean) stretches each radial interval to its own positive height. Injectivity, the positive Jacobian and the comparison homotopies hold for every sufficiently small continuously differentiable periodic height. [The vacuum theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallGraphPair.lean) constructs the two continuous flux pullbacks by inversion of the chart differentials. The physical pairing follows if these fluxes annihilate periodic gradients and have the same cuts, with the fixed field evaluated at the moved points.

The arbitrary height need not describe a magnetic wall. Its existence and orientation, the test identities for the chosen fields and the physical domain comparison are further requirements.

The targeted Lean 4.36.0 dependency closure covers 1,625 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,973 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Outward normal coordinates on the nested equilibrium

[The choice of side](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSideChoice.lean) uses the bounded nonempty core, its definition as a path component and the two connected collar sides. The inverse function theorem gives a neighbourhood of the entire surface. Both sides cannot be outside the closed core or both inside the core. Reversing the normal if necessary therefore provides the correct sign on a uniform interval.

[The oriented construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallOrientedEndpoints.lean) chooses the first orientation before the shell and carries the second through the matched vacuum pairing for the same equilibrium. The positive ray points outwards, so the stored normal used for the normal component of the surface acceleration points inwards.

A magnetic wall at a suitable height is still required. The result also leaves the physical weak tests, changes of domains and uniform energy estimates to be proved.

The targeted Lean 4.36.0 dependency closure covers 1,631 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 12,995 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Pressure changes from the moved domains

[The changed core](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallChanged.lean) gains the positive layer and loses the negative layer up to sets of zero volume. The deformation is a uniformly small ambient homeomorphism carrying the original boundary onto a small continuously differentiable normal graph. It need not preserve the normal rays. Outside a fixed strip a short segment to the preimage misses the torus. Within the strip, follow the normal ray to an endpoint without crossing the moved boundary.

[The volume calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallRegionMap.lean) converts reference pressure changes into physical integrals. For the shell the common interior cancels before integrating, avoiding any need to extend the shell field through the entire core.

[The three-region comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDomainComparison.lean) proves all three signed sweep identities for nested mapped regions inside a fixed wall. It uses the two boundary graphs, the computed volume factors, and the reference map and field hypotheses. Selecting the magnetic wall and proving the physical flux and variation estimates remain open.

The targeted Lean 4.36.0 dependency closure covers 1,642 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,119 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Simultaneous deformations of the two graph cores

[The extension](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallExtendGraph.lean) moves each point along its normal ray. The displacement decreases linearly to zero at the ends of a smaller interval. Strict monotonicity on each ray and uniqueness across the angular seams give a homeomorphism. Its maximum displacement is controlled by height alone.

[Simultaneous extension](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallNestedGraphs.lean) uses disjoint neighbourhoods of the two surfaces avoiding the reference point and the wall. Consequently the path components bounded by the two graphs are nested automatically.

[Graph comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallGraphComparison.lean) gives the three sweep identities and the finite energy formula without assuming ambient topological maps. The material maps in each region still require differentiability and the stated reference data. The topological extension is used only to determine the new regions. The magnetic wall and physical stability hypotheses remain open.

The targeted Lean 4.36.0 dependency closure covers 1,650 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,140 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior graph selection without a twist assumption

[The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallOrientedEndpoints.lean) now retains the exponent-three Diophantine bound for the final winding. Inspired by [Fayad and Krikorian](https://numdam.org/articles/10.24033/asens.2093/), [the selection argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTranslations.lean) assumes a family of translated curves and an intersection for each with its image. If the tangential error at the upper height vanishes at the central frequency, use that curve. Otherwise a nearby retained frequency makes the error at zero height have the opposite sign. Continuity in height gives a positive root. Intersection then cancels vertical translation. A meeting with the central circle would propagate along a dense orbit, contradicting the positive pinned height. The translated family and its suspension for the actual exterior return remain open.

The targeted Lean 4.36.0 dependency closure covers 1,653 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,168 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — One translated correction with a fixed launch point

[The translated step](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTranslatedStep.lean) controls the new defect by the frame column errors times the correction size plus the Taylor remainder. In canonical area coordinates the two shifted slopes have means one and zero. A vertical translation first removes the normal mean. The horizontal translation changes both equations. Its normal response solves a rotation equation with value zero at the origin. Bounding this response on a fixed narrower strip makes the tangential denominator at least one half, independently of the strip loss used for the current step. [The two pinned equations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTranslatedPair.lean) thus admit analytic corrections even for zero shear. The estimates assume the stated strip, slope, divisor and frame bounds. Iteration, parameter dependence and the physical exterior wall remain open.

The targeted Lean 4.36.0 dependency closure covers 1,659 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,191 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Convergence of the translated return iteration

[The translated solver](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSolve.lean) produces an exact analytic curve for a fixed rotation and launch point under uniform canonical return estimates and explicit initial smallness. [One correction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCanonicalStep.lean) costs at most a constant times the error divided by the strip loss to power 21. The next error is quadratic with loss to power 42. Halving the strip loss and reducing the target error by a factor of two to power 44 per step leaves room to control one derivative. [The limit proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTrialLimit.lean) preserves the pin and both periodicity and reality conditions. The return still includes two constant translations. To use exterior selection we need parameter dependence, intersection and estimates for the actual physical return.

The targeted Lean 4.36.0 dependency closure covers 1,669 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,255 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Local uniqueness of the translated curve

[Local uniqueness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallUnique.lean) holds for sufficiently close analytic solutions with the same launch point and Diophantine frequency in the canonical return chart. First [the homogeneous linear problem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallKernel.lean) has only the zero solution by averaging, irrational rotation density and analytic continuation. Thus the correction bounds hold for every pinned solution. In the exact frame of one curve the other gives [a difference equation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDifference.lean) forced by the Taylor remainder. [The resulting distance estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDistance.lean) is quadratic in the initial separation. Iterating on shrinking strips proves equality on a positive strip and equality of both translations. Parameter dependence and verification of the physical hypotheses remain open.

The targeted Lean 4.36.0 dependency closure covers 1,679 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,283 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior invariant curves from canonical return bounds

[The invariant curve theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallInvariant.lean) now constructs the translated family and removes both translations. It assumes [uniform bounds on a canonical return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBand.lean), explicit smallness inequalities and intersection of each translated curve with its image. [Restarting the iteration](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCompare.lean) at an existing solution displaced by the change of launch height gives a nearby solution. Local uniqueness identifies it with the chosen solution and yields [joint continuity of the translation vector](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallWindowContinuous.lean). The selected exact analytic curve has strictly positive minimum height. Applying this theorem to the final physical return and suspending the curve to a magnetic wall remain open.

The targeted Lean 4.36.0 dependency closure covers 1,691 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,343 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior accumulation on a common analytic strip

[The accumulation theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallAccumulation.lean) gives an invariant analytic curve above the central circle for every positive tolerance. The frequency, parametrization and first derivative approach the central data on a strip whose width is independent of the tolerance. The minimum height is strictly positive for each curve. [Uniform trial estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTubeBand.lean) follow from a single canonical complex tube. [The intersection argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallActionBand.lean) uses preserved action on a real band. All smallness choices are internal. The hypotheses still require an analytic area preserving return in canonical coordinates with the stated complex extension and real band conditions. The physical application remains open.

The targeted Lean 4.36.0 dependency closure covers 1,699 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,369 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A real analytic invariant curve theorem without twist

[The real analytic theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallAnalyticAccumulation.lean) assumes a degree-one annular lift, analytic with determinant one on a central band and acting on its central circle by a rotation retained at exponent three. For every positive tolerance there is an irrational rotation within that tolerance and an analytic conjugate curve with a strictly positive minimum height. Its parametrization and derivative are uniformly close to those of the central circle. The frequency may equal the original rotation. [Local injectivity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallLocalInjective.lean) follows on a smaller band by compactness and periodicity. [Complexification](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCanonicalExtension.lean) carries the determinant law to a uniform tube. The physical application requires normalizing the magnetic flux density, identifying the return and suspending the curves.

The targeted Lean 4.36.0 dependency closure covers 1,704 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,376 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior accumulation for a variable flux density

[The weighted theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallWeightedAccumulation.lean) allows a positive periodic analytic density in place of constant area. The proof integrates the density vertically from the central circle. [Analyticity of this primitive](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallAnalyticPrimitive.lean) near the circle gives a uniform chart by periodicity. [The conjugated return](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallNormalize.lean) has determinant one. Pulling back the invariant curves preserves positive height and the angular coordinate. A compactness estimate controls the derivatives uniformly. This removes the density normalization assumption from the return theorem. The physical section and suspension remain open.

The targeted Lean 4.36.0 dependency closure covers 1,712 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,398 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Physical magnetic barriers outside the second pressure interface

[The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBarrierEndpoints.lean) now attaches analytic magnetic barriers to the same exterior field as the weak equilibrium. They occur in every open neighbourhood of the outer interface inside the vacuum collar. A lifted physical return preserves the cylindrical flux density times the section Jacobian. We choose a transverse side at the highest point of the section and [suspend a nearby invariant curve](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallClockExterior.lean). Flow uniqueness separates the surfaces. A vertical ray and connectedness exclude the entire closed plasma core. [The new path component](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBarrierStack.lean) containing the reference point contains that closed core. Boundedness of this component and control of the full intervening shell still need proof. This branch retains the small second pressure drop and nonzero residual current restrictions.

The targeted Lean 4.36.0 dependency closure covers 1,731 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,457 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Magnetic walls enclosing controlled vacuum shells

[The endpoint construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallShellEndpoints.lean) encloses the plasma core by a magnetic torus of the same exterior field. [The shell estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallThinShell.lean) keeps the whole closed intervening region inside a prescribed open neighbourhood and gives spatial C¹ control after angular reflection. The normal graph description used for stability remains separate.

The targeted Lean 4.36.0 dependency closure covers 1,737 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,481 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Positive normal graphs for the enclosing magnetic wall

[The graph theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallNormalGraph.lean) turns spatial C¹ closeness and disjointness from the closed core into a periodic normal graph of arbitrarily small positive height. [The endpoint construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallGraphShellEndpoints.lean) applies it to the magnetic wall of the same equilibrium. This gives the height hypothesis for the vacuum chart. Identifying the chart image with the physical shell and establishing the remaining energy hypotheses are separate steps.

The targeted Lean 4.36.0 dependency closure covers 1,751 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,516 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact coverage of the physical vacuum region

[The coverage theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoverWall.lean) uses radial membership and the ambient homeomorphism to identify the chart image exactly with the physical closed shell. [The endpoint construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoveredShellEndpoints.lean) supplies this chart together with a positive Jacobian, injectivity on the open cell and the [physical pairing implication](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPhysicalPair.lean). The weak flux tests and the two cut constraints are still hypotheses.

The targeted Lean 4.36.0 dependency closure covers 1,758 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,531 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Small slopes and positive clearance of magnetic walls

The [normal graph theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallNormalGraph.lean) now makes the derivative of the height smaller than the prescribed tolerance. [The physical chart](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoveredShellStack.lean) retains this bound. [Compactness](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallClearance.lean) supplies positive clearance for each selected wall. The clearance can depend on the wall and the proof gives no uniform ratio of maximum to minimum thickness.

The targeted Lean 4.36.0 dependency closure covers 1,759 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,533 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Reference flux tests from tangency and zero divergence

[The seam construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTestDescent.lean) and [extension lemma](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTestExtension.lean) transfer periodic tests to the physical shell. [The divergence integral](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallShellDiv.lean) vanishes by tangency. [The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallReferenceShellEndpoints.lean) now supplies the reference weak flux tests. The deformed tests, cut and evaluation identities remain hypotheses.

The targeted Lean 4.36.0 dependency closure covers 1,770 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,552 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Vacuum pairing under a physical displacement

[The displaced chart](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMovedShell.lean) pulls weak solenoidality, including the boundary condition, back to the box and obtains the evaluation identity by composition. [The divergence lemma](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMovedDiv.lean) supplies the physical weak law for smooth tangent fields on suitably identified embedded toroidal regions. [The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMovedShellEndpoints.lean) still requires cut conservation for the pairing.

The targeted Lean 4.36.0 dependency closure covers 1,775 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,565 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Two scalar cut fluxes suffice for vacuum pairing

[The cut theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTwoCuts.lean) combines periodic primitives with a weighted variance argument to prove constancy up to the angular endpoints. [The vacuum pairing](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTwoCutPair.lean) therefore needs just two scalar flux equalities. Preserving those two values remains a constraint on the displacement and field.

The targeted Lean 4.36.0 dependency closure covers 1,781 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,580 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A mapped vacuum region for the energy comparison

[The region constructor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMakeRegion.lean) and [the shell theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMappedShell.lean) supply the vacuum region for [the same equilibrium](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMappedShellEndpoints.lean). The homeomorphism fixes the chosen base point and preserves the wall, with small displacement and regular derivative on the closed shell. The displaced field must be continuous, satisfy the boundary-inclusive weak law and preserve the two cut values.

The targeted Lean 4.36.0 dependency closure covers 1,786 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,592 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Flux-preserving competitors on displaced shells

[The transported field](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPushField.lean) is continuous on the image of the closed shell. [The weak law](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFrozenDiv.lean) and [two cut identities](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFrozenCuts.lean) give [an explicit competitor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTrialShellEndpoints.lean) for the permitted global C¹ displacements. A transported field can have nonzero curl. Energy minimization and regularity are separate issues.

The targeted Lean 4.36.0 dependency closure covers 1,792 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,607 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Weak vacuum minimization on displaced physical shells

[The Hilbert minimization](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallLeastShell.lean) fixes the pairings against all C¹ closed one-forms on neighbourhoods of the displaced region. [Weak vacuum equations](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallWeakShell.lean), [uniqueness and the physical pairing](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallLeastPair.lean) hold for [the constructed shells](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallHodgeShellEndpoints.lean). This formulation avoids taking traces of L² fields on cuts. Equivalence to a cut formulation, classical boundary regularity and differentiability in the displacement remain separate.

The targeted Lean 4.36.0 dependency closure covers 1,801 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,639 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — The weak vacuum minimum in the mapped energy

[The weak region constructor](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallWeakRegion.lean) requires no continuity of the minimizing field. [The excess identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallLeastExcess.lean) compares the energy relative to any closed test with the transported competitor. [The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMinimumShellEndpoints.lean) constructs mapped data and at zero exterior pressure identifies the difference in magnetic bulk with the squared L² distance on the displaced shell. This is a fixed-displacement statement.

The targeted Lean 4.36.0 dependency closure covers 1,807 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,656 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Two cut constraints imply all closed test moments

[The radial primitive](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallRadialExact.lean) uses local exactness on a convex slab. [The decomposition](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSplitForm.lean) gives an angularly periodic test plus two constant coefficients. [The comparison theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCutMoments.lean) shows that continuous competitors with weak chart fluxes and the same two scalar cuts have the same closed-form moments and satisfy the exact energy comparison. This implication does not require traces of the minimum on cuts.

The targeted Lean 4.36.0 dependency closure covers 1,815 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,674 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Closed tests recover the two scalar cut fluxes

[Smooth angular approximants](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSmoothAngle.lean) and [a periodic phase correction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDetect.lean) give [two physical closed tests](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCutTests.lean). [The equivalence](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCutEquivalence.lean) holds under the regular chart, seam, Piola and weak flux hypotheses. The volume integrals for the L² minimum recover the two prescribed cut values without assigning a classical surface trace.

The targeted Lean 4.36.0 dependency closure covers 1,821 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,692 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Quadratic limit of the minimized vacuum energy

[The projection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallShellProjection.lean) acts in the fixed reference region. [Transport bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCostBounds.lean) in both directions squeeze [the minimum bulk limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallMinimumBulkLimit.lean) to the squared norm of the projected first derivative. The theorem assumes C² diffeomorphisms, distortion tending to one and L² convergence of the reference difference quotient. No derivative of the minimizing field is assumed.

The targeted Lean 4.36.0 dependency closure covers 1,832 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,735 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Vacuum bulk limits for smooth wall-preserving paths

[The strong slope lemma](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallStrongSlope.lean) and [uniform distortion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallUniformStretch.lean) prove the hypotheses of [the smooth path limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSmoothLimit.lean). [The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPathShellEndpoints.lean) supplies actual mapped weak minimizers and their zero-pressure bulk energy limit along jointly C² paths with jointly C² inverses, starting at identity and eventually fixing the base point and preserving the wall. The two plasma bulk terms and interface estimates are separate.

The targeted Lean 4.36.0 dependency closure covers 1,839 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,767 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Quadratic bulk limits in all three physical regions

[The frozen plasma steps](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPlasmaStep.lean) and [their limits](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPlasmaLimit.lean) use no assumed pointwise domination. [The assembled limit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBulkShell.lean) and [the endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallBulkShellEndpoints.lean) allow independent smooth paths. The vacuum step uses zero exterior pressure. Compatibility of the moved interfaces, their swept energy and the surface coercivity estimates require additional arguments.

The targeted Lean 4.36.0 dependency closure covers 1,850 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,800 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — The energy expansion for compatible graph motions

[The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallEnergyShellEndpoints.lean) now includes the total energy expansion when the exterior pressure vanishes. The two plasma pressures obey the existing small outer pressure restriction. The three deformations must carry each shared core to the same prescribed graph domain on its two sides.

[The interface calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallGraphEnergy.lean) derives the bounds needed to pass to the limit from joint C¹ regularity and single-valuedness. Its coefficient adds the two signed surface terms to the quadratic bulk limit. Establishing graph representations for arbitrary compatible paths and bounding the signed terms for stability remain separate steps.

The targeted Lean 4.36.0 dependency closure covers 1,860 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,832 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Matching interface images suffice for the energy expansion

[The endpoint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCompatibleShellEndpoints.lean) now constructs both interface graphs. The neighboring paths need only carry the shared torus to the same set. The vacuum path still preserves the wall as a set and fixes the reference point on the axis. The total energy formula applies at zero exterior pressure.

[The graph proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallAutomaticGraph.lean) selects the closest intersection of a normal line with the moved face. Local uniqueness from the implicit function theorem makes this selector jointly C¹ near time zero. Compactness and periodicity give a common interval and exclude additional parts of the moved surface outside the graph. Openness of each core identifies its image without fixing an interior point for the two plasma paths. The sign of the resulting quadratic form remains open.

The targeted Lean 4.36.0 dependency closure covers 1,871 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,864 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Physical normal speeds and the energy coefficient

[The endpoint formula](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallRateShellEndpoints.lean) uses actual normal velocities. Differentiating in a local tube inverse removes angular drift, since the height vanishes identically at time zero. The two neighboring paths yield equal normal velocities on their common moving interface. The magnetic and compressive bulk contributions are separately nonnegative.

[The conditional estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPhysicalCoercivity.lean) yields strict energy growth for a fixed path if the two collar pairing bounds hold at the prescribed scales and at least one magnetic, compressive or interface cost is positive. Deriving these bounds for physical fields remains open. The expansion itself requires no such bounds.

The targeted Lean 4.36.0 dependency closure covers 1,878 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,887 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Closed tests on all three moving regions

[The joint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallStackFlux.lean) proves all three flux identities with independent closed tests on neighborhoods of the respective closures. The core contributes the negative of the inner face rate. The plasma annulus contributes the inner rate minus the outer rate. The fixed wall leaves just the positive outer rate for the vacuum. These rates use matching physical normal speeds.

[The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFluxShellEndpoints.lean) verifies weak tangency and the remaining geometric hypotheses on the constructed equilibrium. The vacuum identity uses the projected response in L². No differentiability of the moving minimizer or boundary trace of this response is required. Uniform estimates for the test fields in thin regions remain open.

The targeted Lean 4.36.0 dependency closure covers 1,894 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,929 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform finite Fourier tests on a thin vacuum shell

[The endpoint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSampleShellEndpoints.lean) allows a prescribed finite set of outer Fourier modes and an arbitrary positive tolerance. One wall works for all compatible paths. The squared response of each directional test and of the weighted mean is at most the tolerance times the normalized projected vacuum energy.

[The proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSampling.lean) extends the real and imaginary parts of Fourier waves and uses the closed angular form for the mean. The surface has zero volume, so each fixed test has arbitrarily small squared integral throughout a sufficiently small vacuum neighborhood. The same functional satisfies Parseval and the weighted Cauchy estimate. Bounds uniform over all frequencies and the inner interface estimates remain open.

The targeted Lean 4.36.0 dependency closure covers 1,908 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 13,985 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A uniform bound in the vacuum field direction

[The endpoint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallDirectionShellEndpoints.lean) now gives the vacuum directional estimate for the same walls and physical paths as the finite Fourier bounds. The constant and upper radius are fixed before the tolerance, test family, wall and motion. The cylinder can have any height between the wall height bound and the upper radius.

[The extension argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallProbeCost.lean) uses a uniform lower bound on the tube differential and an upper bound on its Jacobian. Pulling back the two real gradient probes costs at most a fixed multiple of the cylinder first derivative budget. The projection controls their action without a trace of the vacuum response. The direction on the plasma side and the inner interface estimates remain open.

The targeted Lean 4.36.0 dependency closure covers 1,921 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,015 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Outer surface control for every compatible motion

[The endpoint result](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallOuterShellEndpoints.lean) controls the outer displacement in the weighted half derivative norm. For every positive tolerance the outer weighted mass is at most that tolerance times the normalized magnetic cost. The signed surface term is bounded below by the negative of that same amount. The bound holds simultaneously for all compatible paths on the chosen wall.

[The inward tests](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallInwardCost.lean) vanish at the other interface. The cost of the cutoff may depend on the separation of the two plasma boundaries. The outer vacuum estimates and finite clock tests now yield [the spectral bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallSampleMass.lean). A separate argument is needed for the inner surface before concluding stability.

The targeted Lean 4.36.0 dependency closure covers 1,936 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,059 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Compactness with a moving neighboring surface

[The inner estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallInnerControl.lean) separates a local bound that may depend on the fixed first gap from an estimate on a wider collar. The latter allows an arbitrary finite loss coefficient for each individual test, multiplied by the mass of the neighboring face. The finite set of low modes is chosen before the local bound and these losses.

[The proof by contradiction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallTwinGap.lean) normalizes the inner mass to one. A uniform tail estimate keeps that mass in the limit and convergence against each continuous test removes its individual loss. Irrational winding and the finite tests exclude unit mass. Applying this criterion to the physical annulus remains a separate step.

The targeted Lean 4.36.0 dependency closure covers 1,944 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,087 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Coercivity on the constructed two-interface equilibrium

[The inner estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallInnerEstimate.lean) uses the actual annular flux law and bounds the loss at the neighboring surface. [The endpoint theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoerciveShellEndpoints.lean) chooses the middle shell after the requested mass tolerance. For zero exterior pressure and every sufficiently small positive middle pressure, one can then place a magnetic wall in any allowed neighborhood. The same wall works for every compatible smooth path and every adiabatic exponent above one.

[The energy statement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoerciveShell.lean) gives a quadratic coefficient at least E/2 + P, where E and P denote normalized magnetic and compression costs. The sum of weighted interface masses is at most the requested multiple of E. Growth is strict along each path with positive magnetic, compression or interface Fourier cost. The vacuum uses the projected flux class and its motion fixes the reference point and preserves the wall as a set. The total current may be arbitrarily small and remains nonzero. Arbitrary middle pressure, exact cancellation and nonlinear stability remain separate questions.

The targeted Lean 4.36.0 dependency closure covers 1,961 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,147 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Strict energy growth for normal motion of either sheet

[Preservation of the wall core](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFreePath.lean) follows because the inverse image of the reference point stays in the same open component near time zero. The vacuum motion need only carry the conducting surface onto itself. [The vacuum flux identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallFreeFlux.lean) uses the same argument.

[The positivity proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallPositiveMass.lean) moves a point with nonzero speed into a periodic cell. Continuity and positive weights give a strictly positive integral. [The common wall theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularWallCoerciveShell.lean) now concludes directly that either sheet moving normally to first order forces a positive quadratic coefficient and strict energy growth along the path. This concerns the projected vacuum minimum at zero exterior pressure in the small residual current family. It leaves motions of zero measured cost and dynamical stability open.

The targeted Lean 4.36.0 dependency closure covers 1,965 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,155 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Selecting exact current zeros by separate slope bounds

[The selection theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGapSeparate.lean) extends a scalar contraction in the sum and difference of the two windings. Each winding along the root curve has a Lipschitz inverse, so excluded frequencies remove a negligible fraction of each side near the central zero. This yields simultaneous retained pairs with exact cancellation.

[The application](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGapPencilMatch.lean) requires a holomorphic comparison family at fixed outer winding with a quadratic remainder and convex straightened graphs at fixed surface. The proof avoids differentiating Fourier inverses in the winding. [A second comparison](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCritical.lean) uses a critical point of the label difference. Neither calculation supplies the required families for the moving physical surfaces. The unconditional separated equilibrium with independent traces still has residual current.

The targeted Lean 4.36.0 dependency closure covers 1,974 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,214 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Matching with the exponent-three pressure solver

[The matching theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingMatch.lean) uses exponent three for both selected windings and subsequent barriers. [The simultaneous selection](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularGapTwoThree.lean) shrinks the divisor constant according to the two inverse Lipschitz bounds.

[The pair calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPair.lean) derives the holomorphic period estimate from the prepared pressure solver, initial source bounds and compatibility with two real graphs. Convexity fixes the periods at both real slices. [The remainder bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTail.lean) sums all corrections after the first. Application to the actual moving surfaces requires constructing the solver data uniformly and identifying the central zero.

The targeted Lean 4.36.0 dependency closure covers 1,983 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,266 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Constructing the relative period graphs

[The relative-period theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTarget.lean) obtains analytic graphs for the full retained product and selects separated windings on either side of the central pair. It requires a central graph with period −β. This offset accounts for the intermediate circulation β removed in the straight coordinates.

[The pair construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingRealization.lean) derives both graphs from a common analytic iteration. [The endpoint estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingGaugePair.lean) control its initial error by interpolating Hamiltonian values and derivatives. The physical family still needs uniform endpoint estimates, analytic tube bounds, real compatibility and identification of the central graph.

The targeted Lean 4.36.0 dependency closure covers 1,991 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,387 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Returning to zero absolute period in the metric equation

[The metric theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingMetricMatch.lean) returns graphs in the original variables. The required central graph has zero absolute period. Translating its potential by the intermediate potential changes the target to −β. The inverse translation restores the absolute period and preserves analyticity and membership in the momentum domain.

[The coefficient estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCoefficients.lean) use exact differences of square roots for the pressure increment and its velocity. The balanced anchor removes a constant and a linear momentum term without changing the curvature. Application to the stellarator still requires a family of surfaces and uniform estimates for the three metric coefficients, the analytic tube and real momentum margins.

The targeted Lean 4.36.0 dependency closure covers 2,000 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,561 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact exterior cancellation and a separated outer trace

[The physical theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingStack.lean) selects a separated second surface on a prescribed side and proves weak equilibrium along with the two period formulas. The hypothesis supplies the inner jump, the family of moving metrics, their physical realizations and the quantitative analytic estimates. The outer pressure jump, vacuum continuation, zero exterior period and angular gap follow together.

[The momentum bound](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingMomentum.lean) compares the derivative and period at the first correction and sums the two remaining errors. [The separation argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingSeparation.lean) uses convexity and an explicit bound on the velocity error. This result is conditional. It does not yet supply the required metric family or prove stability for the exactly cancelling equilibrium.

The targeted Lean 4.36.0 dependency closure covers 2,010 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,587 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Recovering the central graph from the two pressure traces

[The theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingDrop.lean) constructs the two original pressure traces for prescribed P > Q > H and arbitrary lower bound on scale. Passing to the inverse first label gives a derivative between one quarter and four. The convexity argument identifies the second trace with the moving solver at the centre and recovers the required relative period. ReturnGeometry still requires quantitative analytic comparisons on the retained windows and physical realization on one side. The full existence claim remains open.

The targeted Lean 4.36.0 dependency closure covers 2,016 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,660 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Central current from the winding gap

[The scale estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingLarge.lean) chooses D² equal to the remaining pressure increment in normalized units. The gap between the windings is at least half the square of the small parameter. For fixed comparison constants the resulting error is smaller than the gap at large scale. [QuadraticGeometry.prepare](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingAuto.lean) then obtains both current margins from the central period. Uniform comparison constants for actual moving sheets remain to be constructed.

The targeted Lean 4.36.0 dependency closure covers 2,020 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,676 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Physical shells on the retained winding set

[The physical return construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingActual.lean) gives a simultaneous selection near the intermediate winding with marked traces and exterior shells converging in the first derivative. It reduces exact cancellation to MetricWindow for that selection. The central suspension is identified by [a change of phase](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingAlign.lean). The real selection still needs comparison with the normalized analytic family to obtain the required uniform estimates.

The targeted Lean 4.36.0 dependency closure covers 2,024 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,691 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Normalized strip curves for the actual physical shells

[The pinned return theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPinned.lean) uses the physical suspension of a single family of analytic curves, with no phase matching left between the two constructions. [The strip control](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingStripPin.lean) is pairwise Lipschitz on the retained frequencies at fixed scale. The width and bound can depend on scale. Uniform control of the induced complex metrics is still required.

The targeted Lean 4.36.0 dependency closure covers 2,029 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,707 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Choosing the divisor bound before the Newton cost

[The tuned return theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTuned.lean) chooses the divisor threshold before the strip settings and the scale. [Uniform iteration costs](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTune.lean) apply throughout the frequency window. [AnalyticWindow](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingWindow.lean) still requires complex extensions of the actual metrics with the stated strip, comparison, tube, curvature and momentum margins. Exact cancellation is conditional on those geometric estimates.

The targeted Lean 4.36.0 dependency closure covers 2,033 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,732 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Comparing marked metrics on compact sets

[The real metric bounds](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingReal.lean) give explicit curvature and momentum margins and a metric sheet constructor. [Complex straightening](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingStraight.lean) propagates the marked identities from the real torus. [The comparison theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCompare.lean) uses compact containment and Lipschitz control of the metric and the angular momentum. Those uniform inputs, the mean and the full complex tube estimates still need to be supplied together for the selected family.

The targeted Lean 4.36.0 dependency closure covers 2,037 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,804 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform coefficient bounds and local sweep estimates

[The uniform return construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingUniformReturn.lean) reduces the pressure step to [UniformWindow](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingUniform.lean). The twist average, compactness of the coefficient range and scalar iteration margins follow in Lean. [Local sweep estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingSweepGuard.lean) give analytic metric coefficients near a real fundamental box from common complex charts. Passing to a uniform periodic strip, controlling the momentum, supplying the charts uniformly across scale and verifying the complex tube remain open.

The targeted Lean 4.36.0 dependency closure covers 2,048 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,880 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A common strip for the field and metric data

[Complex flow charts](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTravelChart.lean) are obtained at a fixed scale from vacuum travel on a compact set. [The angular components](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCovector.lean) use the differential of the same complex sweep. [The common strip theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPeriodicData.lean) extends all six quantities once the local agreements and Lipschitz bounds hold. The selected family still needs to be inserted, and the strip width and constants need control across scales.

The targeted Lean 4.36.0 dependency closure covers 2,058 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,961 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Holomorphic data for the physical return family

[The periodic return theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPeriodicReturn.lean) constructs marked physical shells and their common periodic data. [The integration proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPeriodicLaunch.lean) uses compact central travel, analytic sweep estimates and the real field potential. The achieved strip width and Lipschitz constant may depend on scale. A uniform comparison window and the full tube estimates are still required for exact cancellation.

The targeted Lean 4.36.0 dependency closure covers 2,062 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 14,971 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Complex tube estimates for the pressure iteration

[The full tube theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingFullTube.lean) supplies joint regularity, periodicity, the real identities and quantitative bounds for the Newton iteration. [The compact neighborhood](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingSample.lean) controls perturbed momentum and Jacobian values. [Narrowing the strip](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingNarrow.lean) keeps the discriminants positive in real part. Choosing the constants compatibly with the physical strip and maintaining control across scales remain open.

The targeted Lean 4.36.0 dependency closure covers 2,077 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,096 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Attained and prescribed comparison windows

[The comparison return construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingComparisonReturn.lean) gives an [achieved window](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingAchieved.lean) for the selected pressure family and an implication from a window fixed before the amplitude to exact cancellation. [The parameter choice](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingChooseWindow.lean) verifies the complex tube without further geometric hypotheses once those bounds hold. The obtained constants may still deteriorate with the amplitude, so the implication cannot yet be applied unconditionally.

The targeted Lean 4.36.0 dependency closure covers 2,084 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,127 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A common central radius before scaling

[The radius construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingRadius.lean) preserves the radius supplied by the total jump solver. [The strengthened comparison theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingComparisonReturn.lean) chooses this radius, the collar width and the normalized vacuum deviation constant before the comparison data and scale. This removes a quantifier obstruction for the central graph. Uniform analytic estimates for the moving family remain open.

The targeted Lean 4.36.0 dependency closure covers 2,085 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,130 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Common rotation strips and vacuum extension estimates

[The rotation theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCommonSixFamily.lean) chooses strip width and slope control before the return map and rotation vary. It requires a common complex patch, a central complex lift with slope control, a signed twist bound and the real hypotheses. The frequency neighborhood may shrink.

[The collar estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCommonField.lean) extends the difference of two vacuum fields from a real collar of width δ to complex balls of radius δ/2000 about every point in the half collar. The real bound u²N becomes 2u²N. The underlying [harmonic estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingHarmonicVector.lean) uses Taylor coefficients on balls. Uniform control of the return charts, central lifts and induced coefficients across pressure scales is still needed for exact cancellation.

The targeted Lean 4.36.0 dependency closure covers 2,096 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,186 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Real comparison bounds before the pressure scale

[The physical theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingRealReturn.lean) now selects the same ρ, B and r for the attained window and the cancellation implication before choosing the divisor cutoff or pressure scale. The central relabeling and both winding speed floors are retained. [The real estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingRealCentral.lean) control the discriminant by the second angular speed. Nearby frequencies retain half the lower bound and the upper bound plus one on a possibly smaller window.

[Common launches](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCommonLaunchBranch.lean) also follow under quantitative complex patch and central extension hypotheses. Four analytic constants in the physical theorem still depend on the chosen field. Exact cancellation remains conditional.

The targeted Lean 4.36.0 dependency closure covers 2,102 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,202 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Six complex coefficient estimates suffice for cancellation

[The new reduction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingControlledReturn.lean) provides six coefficient estimates for the actual selected family at some positive width and finite bound. To infer exact cancellation it suffices to obtain them at the preassigned width and bound on any smaller positive frequency window. [The estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingControlledData.lean) concern a, b, c, e and the two derivatives of the marked potential. Each norm and each Lipschitz constant in frequency uses the same bound.

[The controlled window theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingControlledAchieved.lean) chooses the complex margin and output strip before the family is selected. Uniform input bounds as the pressure scale varies remain open.

The targeted Lean 4.36.0 dependency closure covers 2,108 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,220 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Uniform short flows and complex sweep neighborhoods

[The short flow theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingFlowShort.lean) selects the radius, displacement bound and field tolerance uniformly on compact input sets mapping into the half collar with positive reference angular speed. [The transport argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingFlowMatch.lean) identifies the analytic step along real solution curves staying inside the ball.

[The sweep domain](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingBoundedSweep.lean) uses a common strip, slope bound, frequency bound and travel chart clearance. [The sweep estimate](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingSweep.lean) exposes its norm and frequency Lipschitz constant. Extending the local step across a full turn and proving common chart and launch bounds remain necessary in this approach.

The targeted Lean 4.36.0 dependency closure covers 2,114 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,256 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Finite flow intervals and coefficient control from travel charts

[The finite interval theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingFlowFinite.lean) doubles the permitted travel time, with loss of complex radius controlled by the prescribed duration and the speed and step bounds. The short step hypotheses must hold along the reference trajectory.

[The pinned family theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPinnedControl.lean) controls all six complex coefficients from uniform chart clearance, chart and pinned bounds, bounded frequency, real agreement, marked seeds and a central determinant upper bound. [The abstract sweep criterion](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingControlledSweepAchieved.lean) supplies an achieved comparison window under the corresponding sweep and central real estimates. Establishing common input bounds for the actual pressure family remains open.

The targeted Lean 4.36.0 dependency closure covers 2,123 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,309 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Common central lifts and travel charts

[The strengthened branch](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCenterTrace.lean) retains the first angular inverse with complex derivative bounded by two. [The exact phase formula](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCenterFormula.lean) and [central lift theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCenterControl.lean) turn this into a common strip and derivative bound for the central graph, independently of real translations.

[The travel chart theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingFlowSection.lean) works on compact central launch sets for times of absolute value at most π and all sufficiently close vacuum fields. The return map at 2π requires its own estimates. The physical selection still needs to carry these data through to the comparison.

The targeted Lean 4.36.0 dependency closure covers 2,135 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,340 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact exterior period cancellation for prescribed pressure levels

[The construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCancellation.lean) gives an arbitrarily large field scale, a nonzero middle period with current magnitude below any prescribed positive tolerance and an exactly vanishing exterior meridional period. The result applies to every prescribed P > Q > H, including H = 0. The outer field lives in a vacuum collar. The proof does not supply finite coils or a stability theorem for this family.

[Physical control](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPhysicalControl.lean) supplies the common coefficient strip and bound after selecting the divisor cutoff. [The comparison estimates](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingMetricBudget.lean) then fix all costs before the pressure scale is selected. The pressure selection retains the same inverse estimate and the final period matching uses that very family.

The targeted Lean 4.36.0 dependency closure covers 2,150 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,382 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exact cancellation with two-interface wall coercivity

[The wall theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCoercive.lean) applies the coercivity argument to exact cancellation for every prescribed P > Q > 0 at zero exterior pressure. The first face is fixed before the requested wall tolerance. The second face and the wall may vary. The energy conclusion concerns compatible smooth paths with fixed wall and the specified flux constraints. The curved and coercive stack predicates each quantify their own exterior witness.

[The strengthened equilibrium](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCancellation.lean) permits restricting the middle domain to any open neighborhood of the first interface. [The return statement](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingReturn.lean) exports strict nesting, disjointness, the middle field torus, a marked seed and retained frequencies. Realization with finitely many exterior coils remains separate.

The targeted Lean 4.36.0 dependency closure covers 2,154 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,390 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Two analytic interior tori in the cancelling equilibrium

[The strengthened wall theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCoercive.lean) retains two strictly nested analytic magnetic tori in the core. Both are field tori of the piecewise equilibrium for every choice of the field outside the core. [The interior construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingInterior.lean) retains arbitrarily small section curves of the same polynomial seed. [The nesting argument](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingInteriorPair.lean) places a further torus inside the smaller of the original two seed surfaces.

The result applies before any coil correction that changes the field in the core. Persistence under such a correction requires additional estimates.

The targeted Lean 4.36.0 dependency closure covers 2,156 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,396 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — A magnetic termination beyond the conducting wall

[The theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingTermination.lean) chooses the farther torus first, then restricts the wall neighborhood to its open core. The wall shell inclusion controls the entire closed wall core. The two retained frequencies can have different positive constants. The result keeps the energy estimates for the inner wall and concerns the original collar field. Persistence after coil correction remains open.

The targeted Lean 4.36.0 dependency closure covers 2,157 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,397 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Testing the pressure obstruction with actual dipoles

[The surface calculation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingDipoleStack.lean) uses the speed times the area Jacobian and distinguishes the intermediate and exterior windings on the same surface. [The conditional pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStackSmoothDipole.lean) tests the dipole responses and one linked response. Periodic integration by parts supplies a mean-zero density. Remaining inputs include the Green identities, physical variation formulas, Fredholm and differentiability hypotheses, and the incident layer representation.

The targeted Lean 4.36.0 dependency closure covers 2,171 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,531 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — An observation region between the wall and the sheet

[The observation theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingObservation.lean) at zero exterior pressure retains the exterior field of the equilibrium. It chooses a temporary sheet and an intermediate torus, then restricts the wall neighborhood to the intermediate core. [The equilibrium construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingCoercive.lean) now keeps the closed plasma core in the open unit tube. The intermediate closed core stays there too, so the linked circle is admissible.

The targeted Lean 4.36.0 dependency closure covers 2,172 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,534 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Annular pressure correction and harmonic matching

[The pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingAnnularPressure.lean) derives the annular geometry and the pairing in the two charts. [The energy proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStackEnergyMatch.lean) truncates the scalar potential near zero so decay makes the test compactly supported. Matching cancels the surface term, forcing the interior gradient to vanish. Existence of matched solutions for annihilating densities, the incident layer, physical response and operator assumptions are still required.

The targeted Lean 4.36.0 dependency closure covers 2,183 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,609 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Detecting pressure obstructions on an open patch

[The exterior proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingExterior.lean) propagates vanishing of a vacuum field from an open patch outside the observation region to the entire exterior and then to the surface along normal rays. [The resulting pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingExteriorPressure.lean) uses this route in place of interior matching. Its recovery identity, layer, operator and physical response data remain assumptions.

The targeted Lean 4.36.0 dependency closure covers 2,185 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,626 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — From pointwise layers to coil jets

[The layer theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingLayerDipole.lean) derives smoothness and uniform derivative identities on the observation set from a pointwise formula on its open neighborhood. [The pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingLayerPressure.lean) extends the labels by all admissible frames with zero added measure. The temporary sheet still needs the pointwise representation. The physical operator and response assumptions remain.

The targeted Lean 4.36.0 dependency closure covers 2,188 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,642 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior reciprocity for corrected dipoles

[The corrected pairing](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularStackReciprocalPair.lean) is a consequence of the exterior divergence theorem applied with a cutoff depending on the potentials. [The source identity](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingPotential.lean) allows integrable divergence. [The regularization](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingNewton.lean) gives a kernel with explicit Laplacian. The limit at the source and its derivative still require proof.

The targeted Lean 4.36.0 dependency closure covers 2,199 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,775 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Exterior recovery from finite energy Neumann solutions

[The representation](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingNewtonRepresentation.lean) follows from the Green identity, the scaled source and its limit. [The pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingNeumannPressure.lean) now uses exterior Neumann solutions in place of a recovery axiom. Its extension regularity for all continuously differentiable data is a strong assumption. The physical operator, incident layer, Neumann existence and pressure responses remain to be constructed.

The targeted Lean 4.36.0 dependency closure covers 2,208 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,828 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — Neumann solvability at the regularity of the kernel

[The new endpoint](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingKernelPressure.lean) assumes solvability for twice continuously differentiable periodic data. [The kernel proof](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingKernelTest.lean) uses a single differentiated weight for each kernel displacement. The dipole pressure pairing is required for every kernel element and correction. The layer formula, physical response, Fredholm and boundary problem hypotheses remain.

The targeted Lean 4.36.0 dependency closure covers 2,212 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,839 project declarations using only standard Lean axioms. The full library was not rebuilt.

### 22 December 2026 — From a vacuum field to an incident dipole layer

[The pressure theorem](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingChartPressure.lean) now takes the jet of an incident vacuum field. It uses a regular periodic solid chart, an enclosing torus and Neumann solvability. [The layer construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Design/CircularMovingGradientLayer.lean) subtracts the two boundary formulas and differentiates the result. The auxiliary tangent fields used to orient an analytic torus have no physical role. Chart existence, the physical incident field and the moving boundary hypotheses remain open.

The targeted Lean 4.36.0 dependency closure covers 2,222 project modules. The incremental build treated warnings as errors. The [audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/scripts/check_circular.lean) accepted 15,865 project declarations using only standard Lean axioms. The full library was not rebuilt.
