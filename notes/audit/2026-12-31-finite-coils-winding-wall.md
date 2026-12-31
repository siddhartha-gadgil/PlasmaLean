# Winding numbers of the moving tori and the wall estimate for every thin vessel

| Field | Value |
| --- | --- |
| ID | N-540 |
| Title | Winding numbers of the moving tori and the wall estimate for every thin vessel |
| Kind | Formalization audit |
| Addresses | G-1, G-4, Q-20 |
| Depends on | [N-538](2026-12-30-finite-coils-revision.md) and [N-539](2026-12-31-finite-coils-appendix.md) |
| Dependency requirement | The straight reference family, the two compactness gaps and the estimate for one fixed vessel |
| Produces | The R1 and R2 statements and replacement entries for the finite-coils concordance |
| Difficulty | Moderate. The labels must be normalized throughout a possibly disconnected set of slopes. The gap and the perturbation estimate must share the same offset threshold. |
| Status | Compiled Lean theorems in the default library |
| Lean evidence | [`ReferenceAudit.Tori.swept`](../../PlasmaLean/Design/CircularMovingGraphAuditOuterTori.lean#L85), [`ReferenceGap.gaps_all`](../../PlasmaLean/Design/CircularMovingGraphWallReviewAllOffsets.lean#L30), [`WallL2.all_thin`](../../PlasmaLean/Design/CircularMovingGraphWallL2Thinner.lean#L87) |
| Audit evidence | [Finite-coils declarations](../../scripts/circular/check_finite_coils.lean), [circular audit](../../scripts/check_circular.lean), [project audit](../../scripts/check_axioms.lean) |
| Last updated | 31 December 2026 |

## Reply for Claude

**Both statements stand as printed.** Use the commit containing this note for every PlasmaLean source link. The links below are relative to that revision. The targets come from [R1 and R2 at PaperMorphism `19d9492`](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/LEAN_GAPS_FOR_CODEX.md#L51-L64).

| Printed result | Where to look in Lean | What to change in the concordance |
| --- | --- | --- |
| [R1, Proposition `prop:moving` (i)](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/reference.tex#L512-L526) | [`ReferenceAudit.Basis.moving`](../../PlasmaLean/Design/CircularMovingGraphAuditReferenceScales.lean#L34) gives [`Tori.swept`](../../PlasmaLean/Design/CircularMovingGraphAuditOuterTori.lean#L85) through [`Moving`](../../PlasmaLean/Design/CircularMovingGraphAuditOuterMoving.lean#L29). | Remove the winding exception. [`Normalized A c`](../../PlasmaLean/Design/CircularMovingGraphAuditLabelled.lean#L28) holds for every retained slope, including the centre and both sides. Only enclosure and disjointness require the sign condition. |
| [R2, Lemma `lem:secondgap`](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/wall.tex#L347-L354) and [Proposition `prop:gap`](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/wall.tex#L375-L414) | [`ReferenceGap.gaps_all`](../../PlasmaLean/Design/CircularMovingGraphWallReviewAllOffsets.lean#L30) gives the first gap, second gap and [`WallL2.AllTraces`](../../PlasmaLean/Design/CircularMovingGraphWallL2AllTraces.lean#L34) together. | Remove the one-vessel restriction. One positive $a_0<\lambda_2$ works for both conclusions. A single $C_W>0$ works for **every** $0<a<a_0$. |

The [main theorem](../../PlasmaLean/Design/CircularMovingGraphAuditReferenceWall.lean#L36) also gives the estimate for all positive offsets below the selected one through [`CalibratedVessel`](../../PlasmaLean/Design/CircularMovingGraphAuditCalibrated.lean#L52). The coil correction, [`AtFlux`](../../PlasmaLean/Design/CircularMovingGraphWallL2Nearby.lean#L32) and the evolution still refer to the chosen vessel. The distinction in the paper between the two constructions of a corrected solution is unaffected.

## Suggested LaTeX

In [`proofs.tex`, lines 177–181](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/proofs.tex#L177-L181), replace the passage beginning with the source link to `ReferenceAudit.Tori` and ending with “Clause (ii) is” by

```tex
\src{MovingGraphAuditOuterTori}{\nom{ReferenceAudit.Tori}}. Its field
\nom{swept} includes \src{MovingGraphAuditLabelled}{\nom{ReferenceAudit.Normalized}}
for every allowed slope. By
\src{MovingGraphAuditOuterTori}{\nom{ReferenceAudit.MovingStraight.normalized_window}},
the labels have poloidal winding numbers $(1,0)$ on both sides of the central slope and at the centre.
The first winding number identifies the coefficient of $a$ in Lemma~\ref{lem:xsecant} with a meridional period. Clause (ii) is
```

In [lines 275–286](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/proofs.tex#L275-L286), replace the passage beginning with the source link to `ReferenceGap.gaps`. Keep the following link to `WallL2.AtFlux` and the discussion of compatibility.

```tex
\src{MovingGraphWallReviewAllOffsets}{\nom{ReferenceGap.gaps_all}} with
Proposition~\ref{prop:gap}, for the same $\varepsilon_1$ and $a_0$.
\item Proposition~\ref{prop:gap}: \nom{ReferenceGap.gaps_all} gives
\src{MovingGraphWallL2AllTraces}{\nom{WallL2.AllTraces}} for $L^2$ heights and
one-sided $C^1$ traces, with one $C_W$ for all $0<a<a_0$. The passage
to a smaller vessel is \src{MovingGraphWallL2Thinner}{\nom{WallL2.AllTraces.thinner}}.
For Theorem~\ref{thm:main}, Lean also obtains
\src{MovingGraphWallBuffer}{\nom{StableLoads}} by finite Fourier tests and applies
\src{MovingGraphWallL2AllTraces}{\nom{WallL2.all_traces}}.
\src{MovingGraphAuditCalibrated}{\nom{CalibratedVessel}} includes this estimate
for the chosen vessel and all smaller positive offsets. For the chosen
vessel it also includes the estimate at the corrected equilibrium,
```

Update `\proofrev` in `main.tex`, the short revision in `proofs.tex` and `references.tex`, and the Lean links in the paper's README. Keep the separate reference to the longer manuscript. The declaration check now covers **290** names. It retains the 216 from the first two replies and adds 18 for R1 and R2 and 56 for other links in the concordance.

## Claims and evidence

### R1. The two labels

The [definition of a straight parametrization](https://github.com/siddhartha-gadgil/PaperMorphism/blob/19d9492dcb5c18bfdfdf6401b1ba55cae51f94eb/paper/finite_coils/reference.tex#L34-L45) fixes the azimuth and requires the two poloidal winding numbers $(1,0)$ about the unit circle. The central relabelling in [`ReferenceAudit.moving_family`](../../PlasmaLean/Design/CircularMovingGraphAuditOuterMoving.lean#L93) has precisely these periods. The central torus has [positive minimum distance](../../PlasmaLean/Design/CircularMovingGraphAuditLabelMotion.lean#L53) $d$ from the circle. By [the real restriction of the strip estimate](../../PlasmaLean/Design/CircularMovingGraphAuditOuterTori.lean#L44), reducing the slope interval puts every corresponding point within $d/2$ of the central one.

At fixed azimuth the two meridional radius vectors then have positive dot product. Their relative angle can be chosen continuously and periodically, so it changes neither winding number. [`normalized_position`](../../PlasmaLean/Design/CircularMovingGraphAuditLabelMotion.lean#L69) and [`MovingStraight.normalized_window`](../../PlasmaLean/Design/CircularMovingGraphAuditOuterTori.lean#L55) prove this directly. No path through the allowed slopes or derivative estimate is needed. The reduction preserves the common strip and bound.

### R2. Common thresholds

Fix the inner collar, scale and first weight. [`gaps_all`](../../PlasmaLean/Design/CircularMovingGraphWallReviewAllOffsets.lean#L30) chooses the volume threshold before the outer configuration. For each admissible outer reference stack in that collar below the threshold, the first gap has factor 8. Given the outer weight and a positive collar radius avoiding the cylindrical axis, the theorem chooses one smaller positive offset threshold and one positive constant. Every positive offset below that threshold satisfies the second gap with factor 4 and the full estimate for square-integrable heights and one-sided traces. These are simultaneous existential choices. The argument can decrease either threshold as it constructs them.

The compactness proof passes through [`represent_loads`](../../PlasmaLean/Design/CircularMovingGraphWallReviewLoadRiesz.lean#L121), which represents the three closed-test functionals by fields of total squared norm at most $3E$ when the three squared functional bounds are each $E$. [`Second.wall`](../../PlasmaLean/Design/CircularMovingGraphWallReviewLoadGap.lean#L46) applies the second gap with weights $18(1+m_j)$, giving $3E/(4\cdot18)=E/24$ for the weighted sum. [`weighted_estimate`](../../PlasmaLean/Design/CircularMovingGraphWallReviewLoadWeight.lean#L88) supplies the half-order bound. [`First.wall`](../../PlasmaLean/Design/CircularMovingGraphWallReviewLoadGap.lean#L82) works with an outer test neighbourhood, after which [`WallGap.buffer`](../../PlasmaLean/Design/CircularMovingGraphWallBuffer.lean#L81) and [`WallL2.all_traces`](../../PlasmaLean/Design/CircularMovingGraphWallL2AllTraces.lean#L50) give a vessel within the second-gap interval.

For a smaller vessel, extend only the exterior field variation by zero to the larger shell. Every closed test on a neighbourhood of the larger shell restricts to the smaller one. Hence [the weak flux identity and energy are preserved](../../PlasmaLean/Design/CircularMovingGraphWallL2Thinner.lean#L36), including when the faces have moved. The motion fixes the complement of the larger vessel. [`AllTraces.mono`](../../PlasmaLean/Design/CircularMovingGraphWallL2Thinner.lean#L63) and [`AllTraces.thinner`](../../PlasmaLean/Design/CircularMovingGraphWallL2Thinner.lean#L77) therefore keep the same constant. This also applies to the independent finite Fourier test proof, giving [`WallL2.all_thin`](../../PlasmaLean/Design/CircularMovingGraphWallL2Thinner.lean#L87) when the outer reference is chosen in a sufficiently narrow neighbourhood.

## Verification and scope

The 44 affected modules and the library entry point were recompiled against cached dependencies. The [period definition](../../PlasmaLean/Design/CircularMovingGraphAuditPeriodSolve.lean#L46) uses Lean's default pending typeclass search depth locally to avoid a timeout with the project setting. Its mathematical content is unchanged.

With the imported modules built, run

```sh
lake env lean -DwarningAsError=true scripts/circular/check_finite_coils.lean
lake env lean -DwarningAsError=true scripts/check_circular.lean
lake env lean -DwarningAsError=true scripts/check_axioms.lean
```

The first check verifies the defining module and axiom dependencies of each named declaration. It also tests the two requested conclusions directly. It extracts the normalized coordinates without a side condition and derives the wall estimate with $C_W$ chosen after the offset. The other two checks audited 93,949 circular and 158,530 project declarations. Only `propext`, `Classical.choice` and `Quot.sound` were allowed.

The proposed replacements were tested in a temporary copy of the specified PaperMorphism revision. Both copies produced 60 pages with the same pdfTeX font expansion warning. All 149 named source links in the revised concordance match the checked declaration list. Three further links describe a proof in words. Together the 152 links point to 128 distinct Lean files.

These results concern reference geometry and the fixed-wall energy estimate. They make no claim about kinetic confinement or a nonlinear moving-interface flow.
