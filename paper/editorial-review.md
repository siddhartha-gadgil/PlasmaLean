# How much of the stellarator paper should stay?

I would keep a complete reference edition and shorten it by about **8–12 pages** on the first pass. A revision near 245–250 pages would still contain the mathematical arguments, including those that have yet to be formalized. I would also give the reader a route through the central existence proof. Moving independent results and technical appendices into companions would shorten the main reading route by roughly **70–80 more pages**. Those pages would still be part of the complete record.

*Editorial assessment of 27 December 2026. The page savings are estimates unless described as a test build.*

The working draft has grown both by proving genuinely different results and by retaining the history of how several proofs were found. The latter is the main opportunity to cut.

## What I checked

Page and line numbers below refer to the 257-page PDF at [`a5aeab71`](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a5aeab71/paper), with the proof snapshot [`644a766d`](https://github.com/siddhartha-gadgil/PlasmaLean/tree/644a766d). Paths are relative to `paper/` unless qualified. I rebuilt a separate copy with pdfLaTeX and checked that its extracted text matched the checked-in PDF. The next paper revision `743b0a3d` adds a Gaussian velocity calculation near the end of §21.33 and is 258 pages. The main recommendations are unchanged. Use the paragraph titles for locating later edits.

I traced the project declarations in the compiled Lean environment imported by `scripts/check_circular.lean`. I followed constants appearing in types and proof bodies, including generated declarations, and compared them with the manuscript's citations by module and declaration name. The snapshot supplied 22,668 project declarations. All 3,124 named Lean citations resolved. Fourteen further links use ordinary prose for their visible text. Counts below measure citation occurrences. A theorem used in a proof can be summarized in a sentence, and an independent theorem can be worth publishing. Dependency counts alone establish neither the necessary page count nor the validity of an informal proof.

## Where the length comes from

§21 begins on p. 73 and §22 begins on p. 221. **About 148 pages, or 58% of the whole paper, sit under one section heading.** It has 33 subsections, 226 paragraph headings and 2,209 Lean links. Most of the section develops the following four problems.

| Pages | Main mathematical work | Reason to keep it |
| --- | --- | --- |
| 73–115 | Exact cancellation on separated interfaces, `cancelverified` | Simultaneously match two prescribed jumps, the periods, small individual currents, independent tangent fields and actual nested surfaces. The constants governing one winding must be chosen before the pressure scale, even though the final winding window may shrink. |
| 115–152 | Reference wall, `stackgap`, `wallcancelverified`, `retainedtermination` | Control two moving boundaries. Independent tangent fields control high frequencies. The low frequencies require the two gaps to be chosen in order. The vacuum minimization, flux constraints, second variation and magnetic surfaces outside the plasma serve distinct purposes. |
| 152–206 | Exact realization by volume currents, `stackcoils`, `coilsexist`, `nestedcoil` | Approximating the incident field leaves a pressure error. The proof solves for both surface displacements, controls the finite-dimensional obstruction, proves differentiability on moving domains, and preserves the meridional periods. Moving the surfaces also changes the core field, so the two invariant tori have to be proved again. |
| 206–221 | Finite-time particle estimates and the ideal form, `coilpulse` | These are further results on the constructed equilibrium. The particle cells are inside the high-pressure core. The ideal work calculation concerns the two pressure regions. The common observation time still leaves feedback outside the model. |

The compiled proof of `coil_equilibrium_exists` reaches 12,063 project declarations in 2,248 modules. The principal steps run through `cancelling_return_construction`, `cancelling_coercive_jumps` and `reference_stack` on one side and `stack_coil_equilibrium` on the other. The reference construction uses the coercive geometry for the nested observation and termination regions. The later `coil_equilibrium_transform` reaches 12,268 declarations. It includes the realized equilibrium and establishes additional properties inside its core.

A few counts illustrate why indiscriminate cutting would be costly.

| Passage | Lean citation occurrences reachable from `coil_equilibrium_exists` |
| --- | ---: |
| §§14–15, analytic seed and pressure | 329 of 368 |
| §21.3, starting both jumps on one surface | 175 of 222 |
| §21.10, separate slopes | 200 of 230 |
| §21.14, low modes, energy and exterior barriers | 187 of 223 |
| §21.27, correction for finite coils | 681 of 848 |
| §§21.28–29, assembly | 22 of 22 |

In particular, **§21.10 is the main verified route**. Its title calls it an alternative. Rename it and make §§21.10–11 the main proof. Keep the shorter period-expansion route in §§21.7–9 and 21.12 visible wherever it is used for strict twist.

## First cuts, in order

The estimates below are editorial estimates allowing for replacement text. They overlap slightly, especially where several cuts would affect the same page.

1. **Replace the closing proof catalogue with a short status table and a linked index.** Low risk, about 5–6 pages. On pp. 250–257 the two paragraphs at `circular-stellarator.tex` lines 723 and 725 contain 215 Lean links. Of these 207 have appeared already. Preserve the eight additional links in the index, the proof snapshot, version, reproduction commands, audit scope, authorship and unresolved assumptions. The existing `paper/README.md` and `notes/theory/circular-formalization.md` provide places for detail. Keep the bibliography. Give the few central declarations direct links next to their theorem statements.
2. **Shorten the abstract and introduction together.** Low risk, about 1–2 pages. The first page contains only title material, followed by an approximately 800-word abstract and another tour in §1. A 200–300 word abstract could fit on the title page. State the finite-coil result, the post-correction wall qualification, and the limited relation to transport. Replace the catalogue of subsidiary results in §1 with a proof outline and a one-page guide to the main theorems. The PDF has bookmarks but no printed contents.
3. **Remove superseded preliminary calculations from the main argument.** Low risk, about 1½–2½ pages. At `pressure-stack.tex` lines 515–543, pp. 86–87, projection gives exact tangency and an arbitrarily small error in the second jump. None of the 16 cited declarations enters the exact finite-coil existence proof. Keep the geometric idea in one paragraph. On p. 115, lines 1510–1525, the direct comparison leaves an uncontrolled derivative and supplies no signed lower slope. Either summarize that limitation or keep the calculation with the research notes. On pp. 198–199, lines 3037–3042, the stronger vector criterion assumes a zero meridional period that the selected shell lacks. Go directly to the mixed-period pressure pairing at lines 3044–3056.
4. **Put examples next to the arguments they illustrate or drop them.** Low risk, about half a page. “Freezing the two fields at one point” and “A concrete trace product” at the very end of §21.33, p. 220, are disconnected from the preceding kinetic calculation. The former illustrates the symbol of §19.1. The latter gives a continuous-function algebra, while the actual argument uses order-18 spectral traces. None of their 12 citations enters the finite-coil proof. A short remark in the appropriate earlier section would suffice.
5. **Condense the successive conditional versions of the coil argument.** Moderate risk, another 1–3 pages after checking the connective text. In §21.27, pp. 154–157, lines 1615–1680, the manuscript tries a Green-operator criterion, classical matching, exterior recovery and several regularity assumptions. State the physical test being proved and follow the version discharged by the later shape-field construction. Retain the common pullback, annulus and exterior recovery arguments. Of the 48 citations in that block, 23 occur in the finished proof. On p. 167 the complex translation calculation at lines 2033–2040 can become motivation for the actual real rotations. On p. 188 the extension hypothesis at lines 2769–2777 is replaced immediately by transporting the reference correction. Keep the reason why continuation is avoidable.

As a diagnostic I replaced each displayed declaration name by the same three-character marker in a scratch layout and rebuilt it twice. That brought 257 pages down to 247. This artificial layout loses identification of individual results and overlaps the savings in the catalogue. It is a reason to keep useful inline links and concentrate on repeated explanations.

## What should move together if the paper is split

* **Weak pressure traces for arbitrary jumps.** §§4–13, pp. 9–21, include an independent Hamilton–Jacobi problem, corner sets and quantitative anchor estimates. The analytic construction uses the pressure equations and the notions of dominance, maximal period and anchor. Keep those definitions from §§4–5, the motivation about varying amplitude and the short maximality argument in §15.4. The general theory could occupy roughly 9–10 pages in a separate appendix. Its arbitrary-jump result is stronger in range and weaker in regularity than §15.
* **Different current constraints.** §§21.4–6, pp. 87–92, include zero net current on each sheet and partial cancellation on a fixed pair, with a free second drop. These give different quantifiers from exact cancellation for prescribed pressures on a moving pair. Preserve the dependence obstruction at lines 640–649, which explains the use of opposite nonzero currents. Preserve the exponent-three accumulation argument at lines 553–559 and state precisely which family supplies any subsequent wall proposition. Roughly 3–4 pages of applications could move.
* **Transport, heat balance and engineering.** §§18, 20 and 22–28 contain roughly 28 pages of additional models. After keeping the spatial winding construction and field bounds in §24.1 and `winding-support.tex` lines 18–22, about 24–26 pages could accompany the article separately. These sections require supplied laws for absorption, cooling, replenishment and collision baths. State the scale differences explicitly. The fixed-pressure pulse of §21.33 and the decreasing-field and decreasing-density dilation of §23 address different questions.
* **Technical details.** Moving the estimates in `pressure-stack.tex` lines 1121–1488, pp. 103–114, and the analytic details of the pressure operator in lines 1898–3058, pp. 163–199, could shorten the main reading route by another 35–40 pages after allowing space for precise lemmas, hypotheses and a proof outline. Keep the proofs available with the article. In particular the proof needs a uniform strip chosen in the correct order, the half-order bounds, recovery of classical fields, order-19 graphs and order-18 traces, and a common neighbourhood for incident increments. Relocation by itself saves no pages in a complete edition.

## A structure that preserves the mathematical distinctions

1. Open with the finite-coil theorem and nested core tori, followed by a one-page map of proved, conditional and manuscript-only statements.
2. Present the circular seed, analytic surfaces, pressure equation, both period branches and cancellation. Give the uniform estimates in a technical appendix.
3. Develop the exterior barriers and reference-wall result. Keep the distinct exterior witnesses explicit, as in `stack-energy.tex` line 1460.
4. Put the source approximation, Cartesian windings, correction of both pressure rows and reconstruction of the interior tori together. Split §21.27, currently 98 paragraph headings, into named results on control, Fredholm estimates, moving vacuum solutions, joint differentiability and realization.
5. Separate the effective whole-exterior dynamics, the conducting-wall argument and the particle results. The effective form in §21.33 has a finite sign test whose sign remains open. The forced evolution in §29 assumes the post-correction conducting-wall estimate. In particular, `pressure-stack.tex` line 1613 invokes the strict-twist choice from §21.12 for `twostep`. The twist-free barriers of `retainedtermination` alone do not justify that step. Keep the warning adjacent to the theorem.
6. Give the independent pressure families and conditional physical models their own parts or companions. Close with open questions and a compact verification table.

The principal editorial opportunity is to make the main proof easy to follow while leaving enough detail to check it. The repeated status catalogue and abandoned intermediate criteria can shrink. The long arguments establishing uniformity, moving domains and a common realization do substantive mathematical work.
