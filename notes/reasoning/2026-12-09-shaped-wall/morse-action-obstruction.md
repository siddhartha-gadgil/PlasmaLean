# A three-dimensional strength minimum conflicts with exact omnigeneity

Suppose a regular magnetic surface passes through a nonzero, nondegenerate three-dimensional local minimum \(p\) of \(S=|B|\). On that surface the small trapped-well action varies between field lines. This gives an obstruction intrinsic to the annular wall-shaping method if its energy pockets are also required to lie in a **foliated region of exact all-well omnigeneity**. It applies at every device size and does not require analyticity or irrational rotation. Use the usual collisionless magnetic bounce action and physical field-line arclength. [Cary and Shasharina](https://doi.org/10.1063/1.872473) · [Distinct wells in omnigenous fields](https://sites.fusion.ciemat.es/dcarralero/files/Publications/Parra_NF_2015.pdf)

Take a smooth flowbox in the surface, \(a\) a transverse line label and \(s\) arclength along the unit field, centered at \(p\). Let \(S_0=S(p)\). The surface Hessian at \(p\) is positive definite: the ambient gradient vanishes, so only the restriction of the ambient Hessian contributes. In these coordinates put \(A=S_{ss}(p)>0\) and \(C=S_{aa}(p)-S_{as}(p)^2/A>0\). The implicit function theorem supplies the unique nearby along-line minimum \(s_*(a)\); its value \(m(a)=S(a,s_*(a))\) satisfies

\[
 m(a)=S_0+\tfrac12 C a^2+o(a^2).
\]

For sufficiently small \(\eta>0\) set \(h=S_0+\eta\). There is a label \(a_\eta>0\) with \(m(a_\eta)=S_0+\eta/2\), \(a_\eta\sim\sqrt{\eta/C}\). Throughout \(0\le a\le a_\eta\) the marked local well has two simple mirrors. Along each line the one-way reduced action is

\[
 J_h(a)=\int_{s_-}^{s_+}\sqrt{h-S(a,s)}\,ds.
\]

Uniformly on this shrinking label interval, the smooth coordinate \(u=\operatorname{sgn}(s-s_*)\sqrt{S(a,s)-m(a)}\) has \(ds/du=\sqrt{2/A}+o(1)\). Thus integrating the semicircle gives

\[
 J_h(a)=\left(\frac{\pi}{\sqrt{2A}}+o(1)\right)(h-m(a)).
\]

In particular \(J_h(a_\eta)/J_h(0)\to 1/2\). Both wells are regular at the very same energy and belong to the same continuous family of wells on the same surface. By the mean value theorem at some intermediate line the derivative in the chosen transverse length coordinate has magnitude at least \(c\sqrt\eta\) for all sufficiently small \(\eta\), with \(c>0\) depending on this surface and chart. The physical particle action differs by a common positive factor for fixed mass and magnetic moment. Exact line-label independence therefore fails. Degeneracy of a minimum in the full three-dimensional space, a minimum that lies on a magnetic axis instead of a regular surface, and finite tolerance for action variation all fall outside this argument.

For the [annular construction](05_final_manuscript.md), the two bounding invariant surfaces and the confined births are guaranteed on one vacuum field. If an additional full smooth foliation through the well exists, the leaf through it fails exact omnigeneity. If the goal is exact omnigeneity throughout a foliated annulus, one must change the mechanism that makes the spatial Hessian positive definite. This is compatible with the positive confinement already obtained and leaves the quality of approximate omnigeneity to be estimated on any surfaces where it is required.
