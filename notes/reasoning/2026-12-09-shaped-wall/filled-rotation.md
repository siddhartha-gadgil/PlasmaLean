# Signed rotation of the field filling a prescribed helical wall

For every sufficiently thin *fixed* round torus, a small analytic Hopf-wall deformation has positive rotation for the normalized vacuum field that fills its entire solid interior. In units of the minor radius, let \(\eta\) be the deformation amplitude and \(\kappa\) the minor-to-major radius ratio. The quadratic coefficient of the filled transform tends to **2** as \(\kappa\to0\). The intrinsic harmonic wall field on precisely the same surface has coefficient tending to **\(3/2\)**. A second prescribed-wall family gives an explicit positive Bessel-function coefficient at fixed axial wavelength. These are informal proofs. The earlier [Clifford-latitude calculation](../2026-12-09-chern-hodge-complex/filled-wall.md) concerns \(\kappa=1/\sqrt2\), whose sign remains numerically supported.

## A thin family of actual Hopf tori

Keep the Hopf convention \(z_1=e^{i\phi}\cos(\chi/2),\ z_2=e^{it}\sin(\chi/2)\) and \(\lambda=t-\phi\). Stereographically project from \(z_2=1\), outside the northern solid region. Fix \(0<\chi_0<\pi/2\), set \(\kappa=\sin(\chi_0/2)\), \(A=\kappa^{-1}\), \(c=\sqrt{A^2-1}\), and scale all lengths by \(c\) to give the unperturbed wall minor radius one. Prescribe

\[
 \chi=\chi_0+(2\eta/c)\cos(2\lambda).
\]

At \(\eta=0\) the Euclidean major radius is \(A\), with fixed disk \(E=\{x^2+Z^2\le1\}\) in coordinates \(x=R-A,\ Z\). Introduce physical polar coordinates \(x=r\cos\theta,\ Z=r\sin\theta\). Increasing \(\theta\) is the meridian orientation, and fixing \(\theta\) while advancing \(\phi\) gives the physical zero-linking longitude. These coordinates remain a good wall marking for all sufficiently small deformations. On the reference circle,

\[
 \cos\theta=\frac{\cos t-\kappa}{1-\kappa\cos t},\qquad
 \sin\theta=\frac{\sqrt{1-\kappa^2}\sin t}{1-\kappa\cos t}.
\]

In particular \(t=t_\kappa(\theta)\to\theta\) smoothly, including derivatives. Varying \(\chi\) points normally on the latitude torus with spherical metric length \(1/2\) per unit \(\chi\). Including the stereographic length factor and the rescaling gives outward speed

\[
 V_\kappa(\theta,\phi)=\frac{\cos(2t_\kappa(\theta)-2\phi)}
                                  {1-\kappa\cos t_\kappa(\theta)} .
\]

Equivalently the wall graph is \(r=1+\eta V_\kappa+O_\kappa(\eta^2)\). Its unknown second graph derivative does not enter the argument, because the background field has zero poloidal velocity identically.

## The filled-field derivatives on one disk

Use the multivalued potential \(\Phi=\phi+u\) with period \(2\pi\). Division of the field by \(2\pi\) gives period one and the identical return map. The single-valued \(u\) solves the compatible Euclidean interior harmonic Neumann problem \(\partial_n u=-\partial_n\phi\), modulo constants. At fixed \(\kappa>0\), smooth boundary dependence and elliptic regularity give Eulerian derivatives \(u=\eta\kappa^2 F_1+\eta^2\kappa^2 F_2+O_\kappa(\eta^3)\). This expansion specifies derivatives at zero amplitude on the reference domain. Boundary evaluation on the perturbed wall uses its material derivative. Define \(p_\kappa=1+\kappa x\) and write \(\langle\cdot\rangle\) for \(\phi\)-mean at fixed cross-sectional location.

Differentiation of the normal condition gives \(\partial_nF_1=(\partial_\phi V_\kappa)/p_\kappa^2\). The other possible term \(\nabla^2\phi(n,n)\) vanishes. There are just two toroidal Fourier modes, so

\[
 F_1=C_\kappa(x,Z)\cos2\phi+S_\kappa(x,Z)\sin2\phi .
\]

Each profile satisfies \(\operatorname{div}(p_\kappa\nabla f)-4\kappa^2 f/p_\kappa=0\) in \(E\), with normal data the corresponding Fourier coefficients of \(p_\kappa^{-2}\partial_\phi V_\kappa\). The limiting data are \(2\sin2\theta\) and \(-2\cos2\theta\), respectively. The small mass term requires attention. For either profile let \(b_\kappa\) be its weighted mean with weight \(1/p_\kappa\). Integrating the equation gives

\[
 4\kappa^2 b_\kappa\int_E p_\kappa^{-1}
       =\int_{\partial E} p_\kappa\,\partial_n f=O(\kappa).
\]

The limiting boundary integral vanishes and all the prescribed coefficients are smooth through \(\kappa=0\). Subtracting \(b_\kappa\) gives a uniformly coercive mean-zero Neumann problem, with the additional interior source \(4\kappa^2 b_\kappa/p_\kappa=O(\kappa)\). Poincaré and smooth Neumann estimates on the fixed disk show convergence with \(O(\kappa)\) error in every fixed derivative norm to the corresponding mean-zero harmonic disk solutions. In particular, modulo the \(\phi\)-dependent spatial constants, \(F_1\) converges to

\[
 F_{10}=r^2\sin(2\theta-2\phi),\qquad \kappa^2 F_{1,\phi}=O(\kappa).
\]

The average \(W=\langle F_2\rangle\) is also determined on this disk. For each fixed axisymmetric test function \(h(x,Z)\), \(\int_{D_\eta}\nabla u\cdot\nabla h=0\) exactly because \(\nabla\phi\cdot\nabla h=0\). The second derivative of this domain integral gives

\[
 \operatorname{div}(p_\kappa\nabla W)=0,\qquad
 p_\kappa\partial_nW=\partial_\theta
       [p_\kappa\langle V_\kappa\partial_\theta F_1\rangle]\quad(r=1).
\]

Here \(\theta\) is arclength on the reference unit meridian. The term multiplying \(\partial_n h\) vanishes because
\(\langle V_\kappa\partial_n F_1\rangle=p_\kappa^{-2}\langle V_\kappa\partial_\phi V_\kappa\rangle=0\). As \(\kappa\to0\), the bracket converges smoothly to \(\langle 2\cos^2(2\theta-2\phi)\rangle=1\). Thus the mean-zero solution \(W\) and its derivatives are \(O(\kappa)\). This avoids inverting a degenerating three-dimensional operator for the complete second variation.

## Return on the physical magnetic wall

Set \(G=p_\kappa^2/r^2\). Directly in Euclidean cylindrical-toroidal coordinates,
\(d\theta/d\phi=(G/\kappa^2)\,\Phi_\theta/\Phi_\phi\), using partials at fixed \(r,\theta,\phi\) as appropriate and then evaluating at the wall. Define \(X_1=G F_{1,\theta}\). The mean first-order displacement vanishes. The second-order return, in turns per full toroidal circuit, has local displacement coefficient

\[
 \begin{split}
 D_\kappa(\theta)=\left\langle\,
 G F_{2,\theta}+V_\kappa\partial_r(G F_{1,\theta})
 -\kappa^2 G F_{1,\theta}F_{1,\phi}
 +(\partial_\theta X_1)\int_0^\phi X_1(\theta,s)\,ds
 \,\right\rangle_{r=1}.
 \end{split}
\]

This uses the Eulerian \(F_2\). The term containing \(V_\kappa\) separately accounts for evaluation at the moving wall. The first term is \(G W_\theta=O(\kappa)\). For the second, \(G F_{1,\theta}\to2\cos(2\theta-2\phi)\) even before setting \(r=1\), so its radial derivative tends to zero there. The third is \(O(\kappa)\) despite the possibly growing constant components of \(F_1\). In the last term the limiting primitive is \(\sin2\theta-\sin(2\theta-2\phi)\) and \(\partial_\theta X_1\to-4\sin(2\theta-2\phi)\). Their mean is 2. We have proved

\[
 D_\kappa=2+O(\kappa)\ \text{uniformly},\qquad
 P_{\eta,\kappa}(\theta)=\theta+2\pi\eta^2D_\kappa(\theta)+O_\kappa(\eta^3).
\]

Here \(P\) is the physical lifted circle map. Choose \(\kappa\) sufficiently small and then \(0<|\eta|<\eta_0(\kappa)\). Pointwise advance alone gives positive signed rotation. More precisely, \(D_\kappa>0\), so conjugating the angle by integration of \(1/D_\kappa\), with period renormalized to \(2\pi\), gives

\[
 \iota_{\rm fill}=
 \eta^2\left(\frac1{2\pi}\int_0^{2\pi}D_\kappa^{-1}\,d\theta\right)^{-1}
 +O_\kappa(|\eta|^3).
\]

The error follows by bounding the real lift of each conjugated step. This gives the limit 2 for the quadratic coefficient as thickness ratio tends to zero. At each such fixed aspect ratio, continuity in \(\eta\) realizes an interval of small positive boundary rotations including irrational and Diophantine values. Nested interior surfaces and confinement of particle orbits require separate arguments.

## The intrinsic prediction on the same wall

Pinkall's projective lattice for the meridian and zero-linking longitude gives \(\iota_{\rm int}=1-2\pi A_{\rm H}/(A_{\rm H}^2+H^2)\), where \(A_{\rm H}=\int\sin^2(\chi/2)\,d\lambda,\ H=\tfrac12\int[(\chi')^2+\sin^2\chi]^{1/2}d\lambda\). Put \(q=2\eta/c,\ s_0=\sin\chi_0,\ c_0=\cos\chi_0\). At fixed \(\chi_0\),

\[
 A_{\rm H}=\pi(1-c_0)+\pi c_0q^2/4+O(q^4),\quad
 H=\pi s_0+\pi(1/s_0-s_0/4)q^2+O(q^4).
\]

Odd terms vanish by a phase shift. Substitution gives \(\iota_{\rm int}=3\eta^2/[2(1-\kappa^2)]+O_\kappa(\eta^4)\). The quadratic gap from the filled coefficient tends to \(1/2\). Hence for each sufficiently small fixed \(\kappa\), and every sufficiently small nonzero \(\eta\), the two *rotation numbers themselves* differ. This is stronger than a discrepancy of trace one-forms. The intrinsic calculation uses only the induced conformal structure. The filled result uses the three-dimensional harmonic Neumann problem. [Pinkall's Hopf-torus calculation](https://www.maths.ed.ac.uk/~v1ranick/papers/pinkall.pdf) · [Roussel's shape derivative for filled toroidal domains](https://arxiv.org/abs/2406.08178)

## Independent fixed-wavelength comparator

Start instead with the prescribed periodic cylinder wall \(r=a+\delta\cos(m\theta-ns)\), \(s\bmod 2\pi,\ m\ge2,\ n\ge1,\ a>0\). In the straight Euclidean cell its filled harmonic potential with period \(2\pi\) has expansion

\[
 \Phi=s+\delta b(r)\sin(m\theta-ns)+\delta^2f_2+O(\delta^3),\qquad
 b(r)=I_m(nr)/I_m'(na).
\]

Indeed \(b'(a)=n\) is precisely the first varied normal datum. Uniqueness of the filled solution modulo constants and the continuous screw action show that the periodic correction depends only on \(r,m\theta-ns\). One can fix its invariant zero mean to remove the additive ambiguity. Thus \(f_{2,\theta}\) has zero mean in \(s\) on the unperturbed orbit at each fixed \(r,\theta\).

On the boundary \(d\theta/ds=\Phi_\theta/(r^2\Phi_s)\). To order \(\delta\) this is \(mb(a)\cos(m\theta-ns)/a^2\). The radial shift, reciprocal longitudinal velocity, and evaluation on the displaced first-order orbit give, with \(b=b(a)\),

\[
 P_\delta(\theta)=\theta+2\pi\delta^2\Omega+O(\delta^3),\qquad
 \Omega=\frac{m}{2a^2}\left[n-\frac{2b}{a}+nb^2+
                                  \frac{m^2 b^2}{n a^2}\right].
\]

In detail the direct second-order angular mean is \(m[(b'(a)-2b/a)+nb^2]/(2a^2)\); the derivative of the first-order velocity multiplied by its time primitive contributes \(m^3b^2/(2na^4)\). Completing the square in \(b/a\) gives the elementary margin \(\Omega\ge mn(1-m^{-2})/(2a^2)>0\).

Bend \(N\) copies into a circle of radius \(N\) in the untwisted frame, with physical azimuth \(\phi=s/N\). The induced one-cell metric is \(dr^2+r^2d\theta^2+(1+r\cos\theta/N)^2ds^2\). Solve its single normalized harmonic Neumann problem on the prescribed wall and extend periodically around the physical solid torus. On a fixed reference cell the mean-zero problem and its smooth boundary estimates depend smoothly on \((\delta,1/N)\) through the required finite orders. At \(\delta=0\), \(s\) is exactly harmonic and tangent for every \(N\). The first-order correction has only longitudinal Fourier modes \(\pm n\) since the base coefficients are independent of \(s\) and its boundary datum is \(n(1+a\cos\theta/N)^{-2}\sin(m\theta-ns)\). The first-order poloidal velocity therefore integrates to zero for every one of these curvatures. The Taylor expansion of the **one-cell** return is consequently

\[
 P_{\delta,N}(\theta)=\theta+\delta^2[2\pi\Omega+O(1/N)+O(|\delta|)]
\]

with uniform remainder near \((0,0)\). There are \(N_0,\delta_0>0\) such that *every* \(N\ge N_0,\ 0<|\delta|<\delta_0\) gives at least \(\Omega\delta^2/2\) positive turns per cell. In the zero-linking circular frame the full-circuit transform is \(N\) times the one-cell rotation. Helical multipoles are a classical mechanism for transform. Here the wall is prescribed first, the physical field solves that wall's filled problem and the perturbation has a signed elementary margin. The argument does not give a numerical threshold for the aspect ratio. [Spitzer, *The Stellarator Concept*](https://pubs.aip.org/aip/pfl/article-abstract/1/4/253/941214/The-Stellarator-Concept?redirectedFrom=fulltext)
