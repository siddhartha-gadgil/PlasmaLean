# Magnetic tori, trapped particles and pressure near a circular magnetic axis

[Read the PDF](circular-stellarator.pdf) · [Main LaTeX source](circular-stellarator.tex) · [Formal statements and reproduction notes](../notes/theory/circular-formalization.md)

This working manuscript describes two nested magnetic tori, finite-time confinement of local populations of collisionless guiding centres, and a surface field on either torus that balances pressure pointwise and integrates to the potential increment on every Lipschitz path. On each poloidal loop the sum of the jumps of the poloidal derivative is bounded in terms of the surface metric used in the pressure equation. For sufficiently small pressure jumps every corner is detected by this derivative, and the singular set lies in countably many graphs close in slope to the seed direction. At every critical anchor all maximal lifts share a common differential with a quadratic error bound. Every limiting differential of a maximal viscosity solution differs from this value by at most a constant times the distance to the anchor. Solving the reverse equation for the same potential is equivalent to having a Lipschitz differential everywhere.

The [analytic seed argument](analytic-seed.tex) and [pressure construction](analytic-pressure.tex) are **manuscript proofs outside the Lean audit**. For a set of normalized pressure jumps of density one at zero, the unique maximal potential up to constants is analytic. It gives an exterior vacuum collar and distributional force balance across a current sheet. With the outer torus as interface, choosing the field amplitude realizes any prescribed physical pressure difference together with the finite-time guiding-centre estimate. A nearby exterior magnetic torus supports a second sheet current that sets the field to zero outside. Mechanical support of this sheet, realization by discrete coils and equilibrium stability remain open. Scientific review and authorship are pending.

Keep both analytic sections, the [section on angular coverage](anchor-coverage.tex) and the [section on the small-jump limit](anchor-density.tex) alongside the main file. To rebuild with a TeX distribution that includes pdfLaTeX, TikZ and latexmk, run from the repository root

```sh
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode circular-stellarator.tex
```

The linked Lean identifiers in the PDF point to the current main branch. The [proof snapshot](https://github.com/siddhartha-gadgil/PlasmaLean/tree/5b9df1bcec3d80cc33a25171c1fe911dc6d26b56) includes both anchor sections, the path integral theorem, the corner graph theorem, the quadratic estimate for the potential and the differential estimates at anchors. The paper derives the interpretation in terms of one-sided derivatives from the formal bound on finite sums of differences of limiting slopes.
