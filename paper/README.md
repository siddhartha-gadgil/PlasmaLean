# Magnetic tori, trapped particles and pressure near a circular magnetic axis

[Read the PDF](circular-stellarator.pdf) · [Main LaTeX source](circular-stellarator.tex) · [Formal statements and reproduction notes](../notes/theory/circular-formalization.md)

This working manuscript describes two nested magnetic tori, finite-time confinement of local populations of collisionless guiding centres, and a surface field on either torus that balances pressure pointwise and integrates to the potential increment on every Lipschitz path. On each poloidal loop the sum of the jumps of the poloidal derivative is bounded in terms of the surface metric used in the pressure equation. For sufficiently small pressure jumps every corner is detected by this derivative, and the singular set lies in countably many graphs close in slope to the seed direction. At every critical anchor all maximal lifts share a common differential with a quadratic error bound. Every limiting differential of a maximal viscosity solution differs from this value by at most a constant times the distance to the anchor. Solving the reverse equation for the same potential is equivalent to having a Lipschitz differential everywhere. The paper distinguishes the surface results from the remaining questions of exterior extension, equilibrium and stability. Scientific review and authorship are pending.

Keep the [section on angular coverage](anchor-coverage.tex) and the [section on the small-jump limit](anchor-density.tex) alongside the main file. To rebuild with a TeX distribution that includes pdfLaTeX, TikZ and latexmk, run from the repository root

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode circular-stellarator.tex
```

The linked Lean identifiers in the PDF point to the current main branch. The [proof snapshot](https://github.com/siddhartha-gadgil/PlasmaLean/tree/5b9df1bcec3d80cc33a25171c1fe911dc6d26b56) includes both anchor sections, the path integral theorem, the corner graph theorem, the quadratic estimate for the potential and the differential estimates at anchors. The paper derives the interpretation in terms of one-sided derivatives from the formal bound on finite sums of differences of limiting slopes.
