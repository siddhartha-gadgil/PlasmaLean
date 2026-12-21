# Magnetic tori, trapped particles and pressure near a circular magnetic axis

[Read the PDF](circular-stellarator.pdf) · [Main LaTeX source](circular-stellarator.tex) · [Formal statements and reproduction notes](../notes/theory/circular-formalization.md)

This working manuscript describes two nested magnetic tori, finite-time confinement of local populations of collisionless guiding centres, and a pressure equation on either torus. It distinguishes the surface results from the remaining questions of exterior extension, equilibrium and stability. Scientific review and authorship are pending.

Keep the [section on angular coverage](anchor-coverage.tex) and the [section on the small-jump limit](anchor-density.tex) alongside the main file. To rebuild with a TeX distribution that includes pdfLaTeX, TikZ and latexmk, run from the repository root

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode circular-stellarator.tex
```

The linked Lean identifiers in the PDF point to the current main branch. The [proof snapshot](https://github.com/siddhartha-gadgil/PlasmaLean/tree/7d7f9a0aad7e2bab1ab9013b5d84b994bf78f9c2) records the results through the two anchor sections.
