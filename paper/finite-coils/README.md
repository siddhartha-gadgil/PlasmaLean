# A stellarator model with finite coils and an ideal energy minimum

[Read the article](main.pdf) · [LaTeX source](main.tex) · [Publication plan](../publication-plan.md)

The starting point is the [Gadgil–Pingali obstruction](https://hexagonmath.org/2612.04185v1)
to exact quasisymmetry and twist in exterior vacuum. We follow the
total field after introducing two pressure jumps. The construction
gives winding and an ideal energy minimum while leaving guiding-centre
transport open.

This is an AI-assisted working draft awaiting independent mathematical review
and author approval. The author, affiliation, email and PDF author lines follow
the supplied Gadgil–Pingali source verbatim. The final section records the use
of OpenAI Codex and ChatGPT and distinguishes the arguments written here from
the verified proofs.

## Reading the proofs

| Source | Question |
| --- | --- |
| [Introduction](introduction.tex) | What does exterior rigidity rule out, and why use two pressure surfaces? |
| [Reference fields](reference.tex) | How are the signed periods, nested tori and field directions obtained? |
| [Winding and correction](coil-correction.tex) | Why can the coils have positive thickness while both pressure equations hold exactly? |
| [Conducting wall](wall.tex) | Which boundary conditions and estimates control normal displacements? |
| [Finite comparison](finite.tex) | Which fluxes are fixed and which graph norms must be small? |
| [Linear evolution](evolution.tex) | What are the energy space, domain and conservation law? Which motions can drift? |
| [Proof concordance](proofs.tex) | What has been verified in Lean and where does this exposition take a different route? |
| [References](references.tex) | What are the sources for the mathematical background? |

## Building the PDF

From this directory, run

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
```

This uses pdfLaTeX, AMS-LaTeX, Latin Modern, TikZ and the packages listed
in `main.tex`. All figures and references are in the source. No Lean build,
network access or external bibliography is needed for typesetting.

## Checking the theorem

Start with [`coil_wall_minimum`](https://github.com/siddhartha-gadgil/PlasmaLean/blob/aece0a36464f13e48964784839fb085b25371449/PlasmaLean/Design/CircularMovingGraphWallCoilMinimum.lean).
All Lean links in the paper refer to this revision. Links into the
[longer manuscript](https://github.com/siddhartha-gadgil/PlasmaLean/blob/99291fb00b251da79b59c5e0668d4c149f3139ad/paper/circular-stellarator.tex)
have a separate pin. For a direct check use a separate checkout of
`aece0a36464f13e48964784839fb085b25371449` with its pinned Lake dependencies
and Lean 4.37.0. From that checkout's root, run

```sh
lake build PlasmaLean.Design.CircularMovingGraphWallCoilMinimum
lake env lean --stdin <<'LEAN'
import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum
open PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
#check coil_wall_minimum
#print IdealMinimum
#print axioms coil_wall_minimum
LEAN
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.
A [later joint audit](https://github.com/siddhartha-gadgil/PlasmaLean/blob/b72c5bc8cd1bc47247eb8cccfd7aa041101eb7c0/scripts/circular/check_articles.lean)
also traverses the project declarations used by the articles.

## Updating this draft

Keep the order of choices in the theorem. Check the two signed periods,
the reference offset of the wall and the corrected boundaries against one
common equilibrium. Recheck both regularity thresholds in the finite
comparison, the allowance for tangential slip and the unforced evolution
before changing the conclusion. The finite comparison alone gives no
existence theorem for nonlinear moving interfaces.

For a substantive revision, review the common theorem and its definitions,
repeat the axiom check at the chosen revision, update `\proofrev` in
`main.tex` and the pin here, and reconcile the concordance with the text.
Rebuild the PDF, check cross-references and all source links, and inspect
the figure, displays and page breaks. Keep the working-draft status until
the authors complete their review.
