# A variable-coefficient ideal-energy test at a field alignment

Let a smooth free plasma–vacuum interface carry a constant pressure jump \(p>0\), with a curl-free field \(H\) on its plasma side, a curl-free field \(V\) on the vacuum side, and a passive fixed perfect conductor beyond the vacuum collar. Take the outward normal \(n\) pointing into vacuum, \({\rm II}(w,w)=n\cdot D_w w\), and let \(e=H/|H|\) on the surface. At an actual aligned point \(x_0\) write \(V=kH\), \(\kappa_n={\rm II}(e,e)\), and \(|\kappa_g|=|\nabla^{\Sigma}_e e|\). Then a sufficient condition for a negative second variation of the **actual variable-coefficient ideal equilibrium** is

\[
                    \kappa_n(x_0)+|\kappa_g(x_0)|/|k|<0.                 \tag{1}
\]

Here \(k\ne0\) since \(p>0\) and \(|V|^2=|H|^2+2\mu p\). Condition (1) uses physical arclength on the fixed surface. The argument constructs smooth trial displacements supported in arbitrarily small neighborhoods of the point, against any positive vacuum clearance there. A real trial with negative energy follows by taking a real or imaginary part. This is an analytic derivation outside Lean.

## Why the frozen adverse sign alone is insufficient for this argument

Write \(q=p+|B|^2/(2\mu)\) and \([q_n]=\partial_n q_+-\partial_n q_-\). At alignment, regional force balance gives \([q_n]=2p\kappa_n\). Trakhinin's Theorem 2.2 identifies the simultaneous loss of field noncollinearity and an adverse sign with a Hadamard instability of a *frozen* interface problem. Freezing the two field directions removes the energy cost of localizing a corrugation where they coincide. This cost can survive at the same order as \([q_n]\) on a curved, nonuniform surface. A 3D compressible oriented free interface and a clamped material discontinuity also allow different perturbations. [Trakhinin, Theorems 2.1–2.2](https://arxiv.org/pdf/1512.01177) · [Project alignment and normal-sign conventions](sheet-alignment.md)

For the static, piecewise vacuum-field model the Bernstein–Frieman–Kruskal–Kulsrud energy principle gives, for a solenoidal core displacement \(\xi_-\), boundary normal \(\eta\), and admissible vacuum vector-potential variation \(A_+\),

\[
 2\mu\,\delta W=
 \int_{\rm core}|\nabla\times(\xi_-\times H)|^2+
 \int_{\rm vac}|\nabla\times A_+|^2+
 \mu\int_\Sigma [q_n]|\eta|^2.
\]

There is no current or pressure-gradient contribution in the bulk, and \({\rm div}\,\xi_-=0\) exactly removes the compressive term. The energy principle allows generalized trials satisfying interface and conductor *kinematics* before enforcing the dynamical stress condition and vacuum minimization. In particular, take \(A_+=\xi_+\times V\) for a virtual exterior displacement with \(\xi_+\cdot n=\xi_-\cdot n=\eta\) and compact support away from the conductor. Then \(n\times A_+=-\eta V\) at the interface and \(A_+=0\) at the conductor. Curling this single-valued potential satisfies the magnetic constraint. Representative global flux cuts can be chosen away from the support. If the exterior field is computed by constrained energy minimization it costs at most the energy of this admissible trial. Surface tension, edge line-tying, active control or a resistive wall would enter a different problem. [Bernstein, Frieman, Kruskal and Kulsrud, §3, especially (3.16) and the generalized trial criterion](https://www.hao.ucar.edu/people/phil-judge/Book/preparations/bernstein58.pdf#page=8)

## A two-sided localized displacement

Set \(B_-=H,B_+=V\), \(b_-=|H(x_0)|,\ b_+=k b_-\), using signed field components along \(e(x_0)\). On the interface choose a coordinate \(x\) constant along the nonvanishing field \(W=b_-H+b_+V\), with \(x(x_0)=0\) and \(|dx|=1\) there. Choose a complementary coordinate \(y\) with \(\partial_y=e\) at \(x_0\) and make the two coordinate axes orthonormal there. Extend \(x,y\) normally and use outward signed distance \(z\). Changing the sign of \(x\) if necessary, the volume form is \(J\,dx\,dy\,dz\), \(J(0)=1\). Put \(\lambda_j=\partial_y(B_j x)(0)\). Then

\[
  b_-\lambda_-+b_+\lambda_+=0,\qquad
  |b_-\lambda_+-b_+\lambda_-|
   =|[H,V]_\perp|(0),                                             \tag{2}
\]

where the component is in the tangent plane perpendicular to \(e\). The second identity follows by applying the intrinsic Lie bracket to \(x\). These coordinates remove the part of the first-order direction variation common to both fields.

For real \(f,g\in C_c^\infty(\mathbb R)\) of unit \(L^2\) norm, \(1/2<d<1\), and \(K\to\infty\), put
\[
 U_K=K^{d/2+1/4}f(K^d x)\,g(\sqrt K y).
\]
On each side define a complex displacement by
\[
 \iota_{\xi_j}{\rm vol}
    =d_{\rm ext}\!\left[\frac{1}{iK}\,e^{iKx}U_K e^{-K|z|}\chi(z)\,dy\right],
\]
where a common smooth cutoff is one near zero and vanishes before leaving the coordinate patch. Each displacement is smooth up to its respective boundary, compactly supported, and exactly divergence-free. The trace of the two-form projected onto \(dx\,dy\) agrees from both sides. Hence the two physical normal displacements agree exactly, and their squared surface norm tends to one. The derivative correction \(U_{K,x}/(iK)\) has relative \(L^2\) size \(O(K^{d-1})\).

Here is the energy computation. For each side the magnetic variation is \(D_{B_j}\xi_j-D_{\xi_j}B_j\). At the packet scale the leading polarization of \(\xi_j\) has a unit normal and a unit transverse tangential component in quadrature. Thus its squared length contributes a factor two, canceled by \(\int_0^\infty e^{-2Kz}\,dz=1/(2K)\). In its tangential directional derivative the two order-\(\sqrt K\) contributions, after extracting the normalized envelope, are \(b_j g'(Y)\) and \(i\lambda_jYg(Y)\), \(Y=\sqrt K y\). They are in quadrature for real \(g\). In coordinates this follows from
\(B_j x=\lambda_jy+O(|x|+y^2+|z|)\), \(B_jy=b_j+O(|x|+|y|+|z|)\), and \(B_jz=O(|z|)\).

For more detail on errors, the transverse-envelope derivative \(O(K^d)\) is multiplied by \(B_j x=O(K^{-1/2})\) in the layer \(|z|=O(K^{-1})\). The leading phase remainder is \(O(K^{1-d}+1)\) there. Both are \(o(\sqrt K)\). Differentiating the relative \(K^{d-1}\) polarization correction gives errors of order \(K^{d-1}\sqrt K\) along \(y\) and in the leading phase, or \(K^{2d-3/2}\) from its transverse envelope derivative. The coordinate frames and \(J\) change by \(O(K^{-1/2}+K^{-d}+|z|)\), their derivatives are bounded, and the normal differentiation produces at most \(O(K|z|)\) through \(B_j z\). The \(D_{\xi_j}B_j\) term has bounded coefficients. After rescaling \(Z=K|z|\), the exponentially weighted moments of every displayed power of \(Z\) are finite. These estimates give \(o(1)\) in the integrated magnetic energy. Both sides together yield the limiting upper bound

\[
 2\mu\,\delta W\ \longrightarrow\
 \mu[q_n](0)+(b_-^2+b_+^2)\int |g'|^2+
                         (\lambda_-^2+\lambda_+^2)\int Y^2 g^2              \tag{3}
\]

for the generalized trials (and a limsup upper bound after minimizing the vacuum energy). This argument fixes the physical geometry and \(p\) first. It needs no quantitative lower bound on the available wall distance uniform in \(p\) or in the number of toroidal cells.

The infimum of the last two terms over unit \(g\) is \(\sqrt{(b_-^2+b_+^2)(\lambda_-^2+\lambda_+^2)}\), by completing the square and approximating the optimizing Gaussian with compactly supported smooth functions. When both \(\lambda_j=0\), wide compact envelopes give infimum zero. By (2) the result equals \(|[H,V]_\perp|\). Choose one compact \(g\) sufficiently close to this infimum and then take finite \(K\) large, in this order. Thus \(\mu[q_n]+|[H,V]_\perp|<0\) suffices for a strictly negative energy trial. This calculation is an upper bound on the lowest energy. Failure of its strict inequality gives no lower bound or stability result.

## Reduction to two curvatures

Each surface trace is the metric dual of a closed one-form, giving \(\nabla^\Sigma_B B={\rm grad}_\Sigma(|B|^2/2)\) separately for \(H,V\). The constant pressure jump identifies these two gradients on the sheet. At \(V=kH\) the equality gives \(\nabla_H^\Sigma V=k^{-1}\nabla_H^\Sigma H\), hence
\[
 |[H,V]_\perp|=|k^{-1}-k|\,|H|^2|\kappa_g|
               =2\mu p\,|\kappa_g|/|k|.
\]
The normal derivative gives \(\mu[q_n]=2\mu p\kappa_n\) there. Inserting these expressions in (3) proves (1). Under common positive dimensional scaling both terms scale by the square of the multiplier, so this local test has the same sign at any scaled operating pressure. At a point with \(\kappa_g=0\), any strict adverse normal curvature suffices.

## Scope for N-220 and C3

The N-220 proof controls a full toroidal return in every required fixed finite derivative norm by averaging \(N=O(\epsilon^{-2})\) cells. Section twist, analyticity of its target torus, and an adverse point somewhere on a coefficient plot do not alone locate a zero of the **actual** \(\alpha\wedge\alpha_+\). A geometry certificate sufficient here would give, at actual aligned points, \(\kappa_n/\epsilon\le-c<0\) and \(\kappa_g/\epsilon=o(1)\) with \(|k|\) bounded away from zero. Evaluation at a limiting coordinate point requires that the roots actually approach it and the curvature remainders hold on those displaced points. One first fixes a sufficiently small admissible seed \(\epsilon\), takes accepted actions \(t\to0^+\) as required to locate the roots, then chooses the short-wavelength displacement at the resulting **fixed** sheet. The packet proof exchanges none of these limits. Its Fourier modes need not repeat with the wall's discrete cell symmetry. The full physical displacement class permits this localization. [N-220 full return and KAM arguments](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Pressure-jump action and continuation](moving-sheet-extension.md)

The companion geometry calculation supplies this certificate on the outer target near \((\theta,s)=(\pi/2,3\pi/2)\): the limiting coefficient of \(\kappa_n/\epsilon\) lies in \((-30\,171\,120,-30\,171\,119)\), the limiting coefficient of \(\kappa_g/\epsilon\) vanishes there, and the coefficient determining first-order alignment changes sign simply across \(\theta=\pi/2\). For sufficiently small fixed \(\epsilon\), a connected rectangle around the marked point has \(\kappa_n+|\kappa_g|<-\delta_\epsilon<0\) throughout and both determinant-coefficient signs in its interior. One-cell invariance follows because a one-cell translate preserves enclosed magnetic area and is also a minimal full-return invariant curve; intersection forces equality. The real one-cell lift has rotation \(\iota/N\) because its \(N\)-fold physical lift has rotation exactly \(\iota\). The clock correction is then solved over this *full* rotation, so the high-order estimates use fixed Diophantine small divisors. The original full-return convergence and fixed-frequency circle theorem allow the finite differentiability order to be chosen ahead of the roof calculation. Together with (1), these results give actual negative BFKK-energy trials on the sufficiently small accepted-action outer sheets. [Companion proof, including signed packet coefficients and full-turn clock](shaped-sheet-curvature.md)

There is a stronger patch version that avoids estimating derivatives of individual exterior traces. If the known inner guide has \(\kappa_n+|\kappa_g|<-\delta\) throughout a connected open patch and an exterior trace aligns **anywhere** there, (1) follows because \(|k|=\sqrt{1+2\mu p/|H|^2}>1\). Opposite signs of the actual determinant on the patch suffice. For every smooth exact trace in the action class \(\alpha_+=\alpha+ta+du\), the jump \(J\) obeys the trial bounds of the pressure law. Therefore, in normalized linearizing-angle measure,
\[
   \int |ta+du|^2_{g^{-1}}=J-2t\omega\cdot a=O(t^2),\qquad
   \|\omega\cdot\partial u\|_1
   \le J-2t\omega\cdot a=O(t^2).
\]
Given any fixed smooth test field \(Y\) in these angles, solve \(\omega\cdot\partial v={\rm div}Y\) with zero mean. The Diophantine condition gives smooth \(v\) by Fourier series. Integration by parts twice shows \(\left|\int Y\cdot\partial u\right|\le\|v\|_\infty\|\omega\cdot\partial u\|_1=O_Y(t^2)\). Thus two nonnegative smooth tests supported in the adverse patch, where the first-order determinant coefficient has opposite signs, force the two actual signs for every sufficiently small positive \(t\), independently of which smooth solution at those periods is used. For a small jump produced by a longitudinal period of opposite orientation one first reverses the outer field, preserving the jump, alignment and ideal energy. At a maximum of the primitive of \(\alpha_+-(1+t)\alpha\), \(J=(2t+t^2)|H|^2\); with this choice of orientation \(J\downarrow0\) implies \(t\downarrow0\). Density and vacuum clearance enter the actual packet only after selecting a sheet. [Fixed-period pressure comparisons](moving-sheet-extension.md)

A negative trial excludes ideal-energy nonnegativity for the passive free plasma–vacuum boundary and rules out global ideal stability in the BFKK model with positive inertia. For a density bounded above and bounded away from zero near the packet, the displacement inertia is of order \(1/K\), so a strictly negative limit in (3) even yields energy-to-inertia quotients tending to \(-\infty\) in this ideal continuum model. A finite-wavelength instability within an independently prescribed MHD validity range would require explicit width and derivative bounds for the chosen seed. This calculation does not supply a finite-Larmor-radius or resistive growth rate, invoke a smooth nested-surface Mercier criterion at a discontinuity, or address an externally immobilized interface. The project's C3 requires the reduction, admissible displacement space and boundary model to be identified. [Project model contracts](../../formalization/00-model-contracts.md) · [Stellarator criteria](../../implementation-plan.md)
