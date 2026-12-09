# A holomorphic well deformation, a Hodge realization, and its Euclidean obstruction

The inverse question starts with a desired well action and asks how to realize it. In a vacuum potential coordinate \(\phi\), physical arclength along an oriented field line is \(d\ell=d\phi/S\) where \(S=|B|\). This extra weight matters when translating an isoperiodic mechanical construction into magnetic variables. [Omnigenous fields, Cary and Shasharina](https://doi.org/10.1063/1.872473) · [Abel inversion and partial omnigeneity, Helander et al., §3](https://arxiv.org/abs/2405.07085)

## A real algebraic shear with exactly the same individual action

Prescribe \(S_0(x)=b+d(1+\cos x)\) with \(b,d>0\), one well per turn with its minimum at \(x=\pi\). On the real unit circle set
\[
  e^{i\phi}=e^{ix}\frac{1+i a\cos x}{1-i a\cos x},\qquad |a|<1/2 .
\]
The right side is rational in \(e^{ix}\), and has modulus one on the physical circle. Its argument lifts to \(x+2\arctan(a\cos x)\); its derivative is bounded below by \(1-2|a|>0\). Thus the specified real inverse branch is a degree-one diffeomorphism even though the complex rational map may have more sheets. Set \(S_a(\phi(x))=S_0(x)\). For any \(b<h<b+2d\),
\[
 J_a(h)=\int_{x_-}^{x_+}\frac{\sqrt{h-S_0(x)}}{S_0(x)}
           \big[1+\partial_x(2\arctan(a\cos x))\big]\,dx
       =J_0(h).
\]
The endpoints are symmetric about \(\pi\) and the additional integrand is odd about \(\pi\). This is equality of the action on **each individual well** for a continuum of heights. Functions of \(S_0\) can replace the rational phase shift as long as the real lift stays increasing. This example gives concrete real and complex marking data for the [period comparison](action-periods.md).

## Exact auxiliary vacuum with prescribed rotation

On a product \(D^2\times S^1\) let \(a=a(u,v)\) vary smoothly over the transverse disk, and \(b,d\) depend smoothly on \(\psi=u^2+v^2\). The metric
\[
  g=S^{-1}(du^2+dv^2)+S^{-2}d\phi^2
\]
makes \(\alpha=d\phi\) harmonic with \(*_g\alpha=du\wedge dv\). Its dual is \(S^2\partial_\phi\), tangent to the wall and of strength \(S\). In particular the flux is simultaneously the simple curvature/relative Hodge class used in the [projective lift](chern-weil.md).

For prescribed irrational rotation use a disk mapping torus with \((p,2\pi)\sim(\mathrm{Rot}_{2\pi\iota}p,0)\). In each cell choose \(\phi=x+a(p)k(\cos x)\), where \(k\) is a smooth function vanishing in a neighborhood of \(1\), and scale \(a\) to maintain a positive phase derivative. The field strength and metric coincide with their rotation-invariant expressions near the seam, so they descend smoothly. Use the invariant area \(du\wedge dv\) and the same \(g\) in the local product frames. The return map on each circle \(\psi=\mathrm{const}\) is the prescribed rotation. Every regular well has the displayed action depending only on \(h,\psi\), even when subsequent wells of a dense magnetic line use different shear values. One may choose \(k\) nonzero and \(a(p)\) varying around a circle. The gluing argument uses smooth cutoff, which forfeits analyticity at its edge. This is an exact Riemannian vacuum and frozen-action construction with a precise target for Euclidean inverse design.

## A quantitative cost of imposing the physical metric

Take the constant \(b,d\) subfamily. Its interior strengths attain the same upper value \(M=b+2d\) on every transverse label and attain \(m=b\) lower down each well. A Euclidean vacuum field satisfying this upper bound everywhere and attaining it at an interior point must be parallel throughout the connected domain. Indeed \(\Delta|B|^2=2|\nabla B|^2\), and the strong maximum principle applies.

There is a positive approximation error at fixed geometric clearance as well. Suppose on a Euclidean ball \(B_R(x_0)\) a proposed bounded strength template \(s\le M\) takes values \(s(x_0)=M,\ s(x_1)=m\), with \(|x_1-x_0|=r<R\). Any Euclidean vacuum field uniformly approximating \(s\) there within \(\delta\) satisfies
\[
   \delta\ \ge\ \frac{M-m}{2}\,\frac{(1-r/R)^2}{1+r/R}.
\]
For \(B(x_0)\ne0\), take the fixed unit vector \(e=B(x_0)/|B(x_0)|\). Each Euclidean component is harmonic. The nonnegative harmonic function \(M+\delta-B\cdot e\) is at most \(2\delta\) at the centre and at least \(M-m\) at \(x_1\). The ball Poisson kernel bounds its value there by \((1+r/R)/(1-r/R)^2\) times its central value in dimension three, proving the estimate. If \(B(x_0)=0\) already \(\delta\ge M\). A finite chain of interior balls gives the corresponding bound with the product of Harnack factors. This obstruction allows the direction of the approximating field to vary arbitrarily.

A better target lets the upper envelope \(b(\psi)+2d(\psi)\) increase toward the wall. The above interior-maximum argument then ceases to apply. That change is a necessary design allowance, and flat realization remains open. The [wall-control theorem](hodge.md) supplies a way to match finitely many compatible Euclidean jets of such a target. Matching the marked actions throughout an interval imposes additional conditions.
