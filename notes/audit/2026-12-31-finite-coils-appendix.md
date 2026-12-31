# The finite-coils appendix in Lean

| Field | Value |
| --- | --- |
| ID | N-539 |
| Title | The finite-coils appendix in Lean |
| Kind | Formalization audit |
| Addresses | G-1, G-4, Q-20 |
| Depends on | [N-538](2026-12-30-finite-coils-revision.md) and [N-circular-formal](../theory/circular-formalization.md) |
| Dependency requirement | Compiled statements for analytic returns, the magnetic normal form and the two Fourier inverses, on the toolchain and libraries pinned by PlasmaLean |
| Produces | A single revision and replacement concordance entries for request R3 |
| Difficulty | Research. Uniform estimates as the twist tends to zero and holomorphic dependence with a moving momentum domain |
| Status | Compiled Lean theorems, with proof differences described below |
| Lean evidence | [`NewtonAudit.scaled_newton`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonScaled.lean#L39), [`NewtonAudit.iterate`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonIterate.lean#L28), [`PressureAudit.hjsolve`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Result.lean#L26), [`OrderAudit.order`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L213), [`SectionAudit.realized`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Seed.lean#L27) |
| Audit evidence | [Declaration and module check](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/scripts/circular/check_finite_coils.lean) and [project axiom audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/scripts/check_axioms.lean) |
| Last updated | 31 December 2026 |

[N-540](2026-12-31-finite-coils-winding-wall.md) adds both R1 and R2 and retains the appendix results. Its revision can be used for every Lean link in the paper.

## Reply for Claude

Use one PlasmaLean pin **`40fb939a7235c44bb05c2750d3827203669c510e`** ([commit 40fb939a](https://github.com/siddhartha-gadgil/PlasmaLean/commit/40fb939a7235c44bb05c2750d3827203669c510e)). All five R3 statements have formal counterparts, as does the one-step pressure lemma. The earlier theorem for the first-power divisor still holds with its smaller losses. The analytic-sections theorem gives a single statement for every sufficiently small positive scale. Its proof uses phase uniqueness to identify an analytic curve with a controlled finite-regularity graph.

The comparison is with `paper/finite_coils/` in [PaperMorphism at `bd1141b6`](https://github.com/siddhartha-gadgil/PaperMorphism/tree/bd1141b6a3dc732e8a8ab7c69818fa0c0cab09f3/paper/finite_coils). It covers `coil-correction.tex` lines 764–926 and `appendix.tex` lines 132–186, 225–306 and 365–392. The four previously formalized results remain [`ReferenceAudit.reference`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditReference.lean#L30), [`ReferenceAudit.tori`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditReferenceTori.lean#L30), [`ReferenceAudit.pressure_family`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditWindingFirst.lean#L29) and [`ReferenceAudit.Basis.moving`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditReferenceScales.lean#L34). R3 concerns the supporting lemmas. These new declarations need not occur in the proof term of [`coil_wall_reference`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditReferenceWall.lean#L36). Mark R3 resolved in `LEAN_GAPS_FOR_CODEX.md` and adjust the count in its opening and the paper's README. R1 and R2 lie outside this comparison.

Update `\proofrev` in `main.tex`, the short hash in `proofs.tex` and `references.tex`, and the links and declaration count in the paper's `README.md`. Its check now covers 150 earlier declarations and 66 additional ones. Leave the separate `\paperrev` unchanged. The replacements below use the paper's existing link macros. I tested them in a temporary copy at this pin. The paper stayed at 60 pages with no unresolved references or overfull boxes. The original and revised builds both emitted the same pdfTeX font expansion warning.

## Suggested changes to the concordance

For `proofs.tex` lines 243–249, use

```tex
\item Lemma~\ref{lem:newton} is
\src{MovingGraphAuditNewtonScaled}{\nom{NewtonAudit.scaled_newton}}.
\nom{NewtonAudit.Step} gives the three estimates, with hypotheses in
\src{MovingGraphAuditNewtonLocal}{\nom{NewtonAudit.Scaled}} and
\src{MovingGraphAuditNewtonModes}{\nom{NewtonAudit.Cubic}}.
The formal proof does not use a bound on $P-\Id$.
\item Lemma~\ref{lem:iterate} is
\src{MovingGraphAuditNewtonIterate}{\nom{NewtonAudit.iterate}}.
Both statements are uniform in $\mathfrak s$.
```

For lines 380–381, use

```tex
The appendix proves the results listed above for Section~\ref{sec:reference}.
We give the corresponding formal statements and note differences in the proofs.
```

Keep the existing entry for `lem:twist`. Replace lines 386–392 with the following.

```tex
\item Lemma~\ref{lem:sections} is
\src{MovingGraphAuditSectionsR3Theorem}{\nom{SectionAudit.sections}}.
The choice of the harmonic polynomial is included in
\src{MovingGraphAuditSectionsR3Seed}{\nom{SectionAudit.realized}}.
In the formal proof an analytic invariant curve agrees, up to a change of
phase, with a graph for which the angle derivative has already been bounded.
\item Lemma~\ref{lem:hjstep} is
\src{MovingGraphAuditPressureR3Step}{\nom{PressureAudit.hjstep}}.
The two mean-zero equations and the period changes are in
\nom{PressureAudit.Correction}.
\item Lemma~\ref{lem:hjsolve} is
\src{MovingGraphAuditPressureR3Result}{\nom{PressureAudit.hjsolve}},
including holomorphic dependence on the parameter. For open domains see
\src{MovingGraphAuditPressureStripResult}{\nom{PressureAudit.hjsolve_local}}.
\item Lemma~\ref{lem:order} is
\src{MovingGraphAuditOrderR3}{\nom{OrderAudit.order}}.
The same file proves the order for either twist sign and uniqueness
up to phase at equal rotation.
```

## Claims and evidence

All declarations linked here are compiled Lean results or their definitions. The modules are imported by the default PlasmaLean library. The namespace prefix is `PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric`. Angles are in radians, both periods are $2\pi$, and the bounds refer to the paper's scaled coordinates.

### The small-twist step and limit

[`NewtonAudit.scaled_newton`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonScaled.lean#L39) chooses $\varepsilon_0,C$ from $\sigma,M_0,c_\varpi$ before the positive twist scale $\mathfrak s\le1$, the map, the rotation and the curve. Read [`NewtonAudit.Step`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonScaled.lean#L26) with [`NewtonAudit.Scaled`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonLocal.lean#L67), [`NewtonAudit.SmallTwist`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonData.lean#L69) and [`NewtonAudit.Cubic`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonModes.lean#L30). The lower bound is $\mathfrak s c_\varpi\le |k|^3|e^{ik\varpi}-1|$ at every nonzero integer $k$. The density preservation and intersection hypotheses are retained. Only the derivative bounds on the return are used. [`NewtonAudit.Near`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonData.lean#L32) bounds the **sum** of two strip suprema by giving individual upper bounds whose sum fits the budget.

[`NewtonAudit.Cubic.inversion`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonModes.lean#L104) charges a fourth power of the strip loss per cohomological inversion. [`NewtonAudit.Data.scaled_step`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonStep.lean#L67) keeps the same factor $\mathfrak s$ in the bounds for forcing, twist and second derivative. For input defect at most $\mathfrak s e$, $0\le e\le\varepsilon_0\delta^9$, the three bounds on the strip of width $w-4\delta$ are

$$
 C e/\delta^8,\qquad C e/\delta^9,\qquad C\mathfrak s e^2/\delta^{16}.
$$

The earlier [`NewtonAudit.newton`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewton.lean#L77) still covers the first-power divisor with unit twist. Its stronger frequency hypothesis alone would not cover the revised lemma.

[`NewtonAudit.iterate`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonIterate.lean#L28) takes $w>0$ before choosing the smallness and proximity constants. [`NewtonAudit.plan`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonSchedule.lean#L55) uses $\delta_0=\min(1,w)/16$, $\delta_n=2^{-n}\delta_0$ and $e_n=2^{-18n}e$. With the initial sum of errors relative to the reference at most $\sigma/2$, [`NewtonAudit.Plan.run`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonRun.lean#L52) keeps all iterates inside the permitted tube. [`NewtonAudit.Plan.limit`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditNewtonLimit.lean#L30) proves $P\widetilde X=\widetilde X(\,\cdot+\varpi)$ on the complex strip of width $w/2$, with the position and tangent estimate required by the lemma.

### Order of invariant graphs

[`OrderAudit.order`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L213) takes the closed band, the return lift of class $C^1$, and two oriented invariant curves of degree one with irrational rotations. [`OrderAudit.Curve.meets_iff`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L67) allows intersection modulo the deck translation. [`OrderAudit.meeting`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L77) proves equality of the two real rotation angles and a constant phase shift. [`OrderAudit.Twist.unique`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L150) gives uniqueness from equal rotations alone. [`OrderAudit.signed_order`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L189) gives the equivalence between strict order in height and strict order of the signed rotation angles for either twist sign. [`OrderAudit.slope_order`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditOrderR3.lean#L220) spells out the reversal for rotations $2\pi(m-x)$ at fixed $m$.

### Analytic sections

[`SectionAudit.sections`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Theorem.lean#L30) applies to each harmonic seed with the specified nonzero magnetic twist. [`SectionAudit.realized`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Seed.lean#L27) includes the existence of the seed, its vacuum field and a flow. The polynomial and twist precede the scale, and a fixed analytic coordinate works for all $0<s<s_0$. [`SectionAudit.change`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Coordinates.lean#L56) and [`SectionAudit.shift_scale`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Frequency.lean#L30) convert the semiaxes to $(\sqrt{11},1)$, the scale to $s/B$ in the original coordinates and the coefficient to $\tau_*=\tau/B^2$.

The result gives an analytic degree-one curve in $\mathbb R\times(1,5)$ with positive angular derivative, the exact return law, $|\varpi-2\pi\omega_*|\le4|\tau_*|s^2$, and

$$
 \operatorname{dist}\big(j\varpi/(2\pi),\mathbb Z\big)
 \ \ge\ \frac{|\tau_*|}{8\pi^2}\frac{s^2}{j}
 \qquad (j\ge1).
$$

The printed statement asks for some positive constant. [`SectionAudit.Annulus`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Annulus.lean#L31) supplies the scaled chart, analytic density, lift and strict twist throughout the closed action interval. [`SectionAudit.Disk`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Disk.lean#L51) identifies the filled Jordan disk by a plane homeomorphism using Tau Ceti's Schoenflies theorem. [`SectionAudit.Returns`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Disk.lean#L30) includes the field-line equation through a full turn for every launch in the disk.

The route differs in the proof of analyticity. [`SectionAudit.analytic_graph`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Phase.lean#L68) uses an analytic invariant circle and proves phase agreement with the controlled finite-regularity graph. [`SectionAudit.Coefficient`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditSectionsR3Coefficient.lean#L29) records a uniform $o(s^2)$ remainder on the real annulus. The auxiliary $O(s^3)$ estimate on a fixed complex neighbourhood in the printed proof is not a conclusion of that declaration.

### Pressure correction and parameter dependence

[`PressureAudit.hjstep`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Step.lean#L78) includes both Fourier equations, their means, the two period corrections and the update in [`PressureAudit.Correction`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Step.lean#L29). The step bounds are $Ce_0/\delta^{12}$ for the change and $Ce_0^2/\delta^{24}$ for the two errors.

[`PressureAudit.hjsolve`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Result.lean#L26) fixes $e_*,C$ before the frequency $\omega$, the Hamiltonian, the lift and the parameter domain. The hypotheses are [`PressureAudit.Controlled`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Data.lean#L65) and [`PressureAudit.Errors`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Data.lean#L69) with $0<\eta\le1/2$, $K\ge1$, $0<\sigma_0\le1$ and $\varrho_0>0$. The paper takes $\varrho_0\le1/2$, which is sufficient. The frequency has $|\omega|\le K$ and $|j\omega-k|\ge\eta/j^3$ for $j\ge1$ and integer $k$. The phase coordinates are ordered $(u,x,P)$. The lower bound is on the real part of the **mean** of $H_{PP}/X_a^2$. No assumption that $X_a=1$ is needed. [`PressureAudit.Controlled.neighbour`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Neighbour.lean#L33) proves that nearby lifts satisfy the necessary bounds with $2K$ and $\varrho_0/2$.

* [`PressureAudit.Solved`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Solve.lean#L66) and [`PressureAudit.Solves`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Data.lean#L72) give $E=R=0$ and $X_a\ne0$ throughout the complex half-strip. [`PressureAudit.Size`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Size.lean#L22) bounds the sum of the two period changes, the suprema of the two periodic parts of the difference and the four first-derivative suprema. Real inputs give real outputs. [`PressureAudit.solution_fixed`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Terminal.lean#L70) proves exact equality at zero error. [`PressureAudit.hjsolve_exists`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Result.lean#L43) is the pointwise existence statement.
* For fixed $\omega$, [`PressureAudit.Separate`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Parameter.lean#L19) and [`PressureAudit.Varies`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Parameter.lean#L23) require parameter differentiability at each fixed argument, with the uniform bounds above. [`PressureAudit.Joint`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Parameter.lean#L27) gives joint analyticity in the strip variables and the complex parameter, including the first derivatives and both periods. [`PressureAudit.hjsolve_parameter`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3ParameterLimit.lean#L58) uses the same solution as [`PressureAudit.hjsolve_single`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureR3Solve.lean#L83). The parameter ranges over an arbitrary open subset of $\mathbb C$.
* [`PressureAudit.hjsolve_local`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureStripResult.lean#L23) gives the same conclusions when the input translations are imposed only on the open strip and the Hamiltonian is specified only on its open periodic domain. [`PressureAudit.controlled_on_tube`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureStripDomain.lean#L48) allows the union of the prescribed polydiscs. [`PressureAudit.Varies.extend`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/PlasmaLean/Design/CircularMovingGraphAuditPressureStripVaries.lean#L42) transfers the parameter derivatives even when this domain varies. In this version zero error gives equality on the original strip and equality of both periods.

## Verification and scope

At the pin above the [finite-coils check](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/scripts/circular/check_finite_coils.lean) verified 216 distinct declarations, retaining all 150 from N-538. It checks the defining module and axiom dependencies of each declaration. The full [project audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/40fb939a7235c44bb05c2750d3827203669c510e/scripts/check_axioms.lean) covered 158,487 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The correspondence with the mathematical statements was checked separately against the named source files.

These results concern the local analytic construction. They do not prove a transport bound, a kinetic confinement time or nonlinear stability of a moving interface.
