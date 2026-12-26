# The filled Neumann field on the Hopf wall

The normalized harmonic field on the **solid** Hopf torus exists and is unique, including on the walls where the prescribed intrinsic trace fails to fill. Its actual trace differs from the intrinsic trace at order \(|\delta|\). The first perturbation is a single toroidal Fourier sector. At second order the boundary return reduces to three elliptic equations on a fixed two-dimensional disk. A polynomial approximation suggests positive rotation with leading coefficient about \(1.0424\); the sign has not been certified. The intrinsic collar has the separately proved coefficient \(3/4\).

Use the canonical pole, geometry, orientation and period one of the [conformal-wall construction](conformal-wall.md). Write \(a=\sqrt2,\ \phi=\alpha,\ t=\alpha+\lambda\), and \(D_\delta,\Sigma_\delta\) for the bounded solid torus and boundary. The normalized filled one-form is

\[
 B_\delta^\flat=(d\phi+du_\delta)/(2\pi),\qquad
 \Delta u_\delta=0,\quad \partial_n u_\delta=-\partial_n\phi .
\]

The global form \(d\phi\) is smooth on these domains and co-closed; its normal flux integrates to zero. These are compatible scalar Neumann data, with \(u_\delta\) unique up to a constant. \(u_0=0\) in an appropriate gauge. Smooth dependence through the needed finite derivatives follows by pulling back to the fixed smooth solid torus, fixing a mean, and differentiating the coercive Neumann problem and its elliptic estimates. The small perturbations keep the azimuthal field component positive.

## A quantitative lower bound on the actual trace correction

Let \(\eta_\delta=i^*B_\delta^\flat-\alpha_\Sigma\), an exact one-form on the wall. With \(P=2XY,\ \gamma=(Y^2-X^2)dZ\), the filled trace passes the Green moment while the intrinsic trace gives \(I(\delta)=\pi\sqrt2\,\delta+O(\delta^2)\). Thus \(\big|\int_{\Sigma_\delta}\eta_\delta\wedge\gamma\big|=|I(\delta)|\) and

\[
 \|\eta_\delta\|_{L^2(\Sigma_\delta)}
 \ \ge\ \frac{|I(\delta)|}{\|i^*\gamma\|_{L^2(\Sigma_\delta)}} .
\]

On the round torus let \(\sigma\) be arclength on its unit minor circle, \(R=a+\cos\sigma,\ Z=\sin\sigma\). The square norm of the test form is

\[
 \pi\int_0^{2\pi}(a+\cos\sigma)^5\cos^2\sigma\,d\sigma
       =\pi^2\,177a/8 .
\]

Indeed \(|d_\Sigma Z|^2=\cos^2\sigma\), \(dS=R\,d\sigma\,d\phi\), and the squared angular factor integrates to \(\pi\). Smooth dependence of the surface norm then gives

\[
 \liminf_{\delta\to0}\frac{\|\eta_\delta\|_{L^2}}{|\delta|}
        \ \ge\sqrt{\frac{8\sqrt2}{177}} .
\]

Smooth dependence also supplies an \(O(|\delta|)\) upper bound. The estimate measures a field-trace difference; it does not bound the two rotation numbers apart.

## The first physical response

At zero amplitude let \(V=R\cos(2(t-\phi))/\sqrt2\) be the outward normal shape speed. The Hopf parametrization has pure normal speed here. The Eulerian derivative \(u_1=\partial_\delta u_\delta|_0\) is harmonic. Differentiating the normal condition gives

\[
 \partial_n u_1=\nabla_\Sigma V\cdot\nabla_\Sigma\phi
               =\frac{\sqrt2}{R}\sin(2(t-\phi)).
\]

The other term \(V\nabla^2\phi(n,n)\) is zero on the ring torus. Its normal lies in the \((R,Z)\) plane while \(\nabla\phi=e_\phi/R\). The coefficients of the Laplacian are axisymmetric, so, modulo constants, \(u_1=C(R,Z)\cos2\phi+S(R,Z)\sin2\phi\). On the fixed meridian disk \(E=\{(R-a)^2+Z^2\le1\}\), define

\[
 L_j f= \partial_R(R\partial_R f)+\partial_Z(R\partial_Z f)-j^2f/R .
\]

The equations are \(L_2 C=L_2 S=0\), with \(\partial_n C=\sqrt2\sin(2t)/R,\ \partial_n S=-\sqrt2\cos(2t)/R\). These Neumann problems are individually invertible owing to the positive zeroth-order term in the energy. The material trace \(U_1(\phi,t)\) of \(u_1\) has the same decomposition, since \(u_0=0\). The leading intrinsic trace perturbation has primitive \(\sin(2(t-\phi))/4\) in the same unnormalized units. The Green test above proves a nonzero difference from that primitive's derivative.

## Only one more disk equation is needed at second order

Expand the unnormalized material boundary potential as \(\phi+\delta U_1+\delta^2 U_2+O(\delta^3)\), and let bars denote the average over \(\phi\) at fixed \(t\). Only \(\overline{U_2}\) enters the second-order return. To find it, use \(\int_{D_\delta}\nabla u_\delta\cdot\nabla h=0\) for every fixed axisymmetric test function \(h(R,Z)\), since \(\nabla h\cdot\nabla\phi=0\) identically. Write \(u_\delta=\delta u_1+\delta^2u_2+\cdots\) in Eulerian derivatives. The second-order identity is

\[
 \int_{D_0}\nabla u_2\cdot\nabla h=-\int_{\Sigma_0} V\nabla u_1\cdot\nabla h .
\]

The mean of \(V\partial_nu_1=\cos(2(t-\phi))\sin(2(t-\phi))\) is zero. It removes the normal term on the right and also the material correction \(\overline{V\partial_n u_1}\) in the boundary trace. Writing \(W=\overline{u_2}\) in the disk leaves

\[
 L_0 W=0,\qquad R\partial_n W=\partial_\sigma
    \left(R\,\overline{V\partial_\sigma u_1}\right),\qquad
 \overline{U_2}=W|_{\partial E}.
\]

The derivative is with respect to positively oriented minor-circle arclength. The data have zero integral with its natural weight; an arbitrary additive constant in \(W\) cancels. This step uses the shape derivative of one weak integral, avoiding a full second-order moving-domain field solution.

## A sign test for the filled return

On \(\Sigma_\delta\) the round-sphere conformal metric has \(g_{\phi t}=-\chi'^2/4\) **exactly** in coordinates \(\phi,t\). Indeed \(g_{\phi t}=h(1-h)-k^2\) with the \(h,k\) of the wall calculation. Stereographic conformal scaling cancels from the ratio of tangential velocities. Raising the material trace by that metric and expanding gives

\[
 \frac{dt}{d\phi}=\delta U_{1,t}
 +\delta^2\big[ U_{2,t}-(2\cos2(t-\phi)+U_{1,\phi})U_{1,t}
                       +2\sin^2 2(t-\phi)\big]+O(\delta^3).
\]

The first term averages to zero over \(\phi\). This agrees with Roussel's vanishing first derivative of the complete filled-field return map on an axisymmetric domain. [Roussel, *Shape differentiation for Poincaré maps of harmonic fields in toroidal domains*](https://arxiv.org/abs/2406.08178)

Write \(C(t),S(t),W(t)\) for the boundary traces and primes for \(d/dt\). The lifted one-turn map in the physical meridional frame is

\[
 P_\delta(t)=t+2\pi\delta^2 D(t)+O(\delta^3),\qquad
 D=1+W'-C'\cos2t-S'\sin2t-(SC'-CS')
                     +(C'S''-S'C'')/4 .
\]

The last term comes from evaluating the first-order velocity on the perturbed trajectory, namely the mean of \(U_{1,tt}(\phi,t)\int_0^\phi U_{1,t}(p,t)\,dp\). As a sign check for this formula, inserting the *intrinsic* primitive \(C=\sin(2t)/4,\ S=-\cos(2t)/4,\ W'=0\) gives \(D=3/4\), matching the independent lattice answer.

If the physical \(D\) takes both signs, \(P_\delta\) has a fixed point and zero lifted rotation for all sufficiently small amplitudes. If \(D\) is strictly positive, change angle by integrating \(1/D\) and normalizing the period to \(2\pi\). Then the filled rotation in turns is
\(\delta^2[ (2\pi)^{-1}\int_0^{2\pi}D(t)^{-1}dt]^{-1}+O(\delta^3)\). The same argument works for a strictly negative \(D\). The mean displacement alone cannot decide the sign when the function crosses zero.

**Exploratory check.** On the disk in coordinates \(x=R-\sqrt2,z=Z\), take all monomials \(x^i z^j\) of total degree at most \(p\). Use the Galerkin bilinear form \(\int_E[R\nabla u\cdot\nabla v + m^2uv/R]\) with \(m=2\) for \(C,S\) and \(m=0\) for \(W\), dropping the constant for the latter. Assemble the \(W\) boundary functional as \(-\int_{\partial E} R\overline{V\partial_\sigma u_1}\,\partial_\sigma v\). A floating-point test used 22 Gauss radial points on \([0,1]\), 128 angular quadrature points for area integration, and 256 for the boundary and return samples. Derivatives of the polynomial traces use the chain rule, with a centered \(10^{-5}\) difference in \(t\) for their second derivatives.

| Polynomial degree | Sample minimum \(D\) | Sample maximum \(D\) | Harmonic mean |
|---|---:|---:|---:|
| 16 | 0.83522 | 1.18169 | 1.0424064 |
| 18 | 0.83524 | 1.18179 | 1.0424063 |

To reproduce both rows, run the following command from the repository root. The replay uses Python 3 and the standard library, with no external solver or input data. Positional integer arguments optionally select the polynomial degrees. [Galerkin and quadrature script](computations/filled_wall_screen.py)

~~~bash
python3 notes/reasoning/2026-12-09-chern-hodge-complex/computations/filled_wall_screen.py
~~~

This evidence supports a different positive coefficient for the filled field. To prove it, one must control the errors in \(C,S\) through two tangential derivatives, in \(W\) through one, and between the sampled points. Monomial stiffness matrices can be ill-conditioned at higher degree. The table is a candidate for a residual and interval-arithmetic certificate.

## What symmetry does decide

Any Euclidean symmetry of this bounded torus preserves the meridian subgroup because it extends through the solid interior; it preserves the zero-linking longitude subgroup because it also extends through the complementary solid torus in the compactified exterior. Each primitive cycle thus maps to itself up to a sign. Its restriction to the analytic wall is conformal or anticonformal. In the lattice normalized by \(m=1,\ell=\tau\), an anticonformal map preserving \(m\) must have linear part \(z\mapsto\pm\bar z\). Preserving \(\ell\) with opposite sign would then require \(\Re\tau=0\), contradicted for small nonzero \(\delta\). The orientation-preserving case has equal signs on both cycles. Thus no Euclidean wall symmetry reverses the signed slope in this marking. Simultaneous reversal of both cycles permits any slope.

Rotating space by \(\pi/2\) about the \(Z\) axis sends the \(\delta\) wall to the \(-\delta\) wall, preserving both physical cycle orientations. The filled rotation is therefore even in \(\delta\). This does not constrain its quadratic coefficient to vanish. The filled solid has a genuine vacuum field for each amplitude. The nonzero rotation result on these particular filled boundaries remains conditional on the analytic sign test above.
