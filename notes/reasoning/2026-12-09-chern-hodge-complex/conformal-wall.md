# A conformal magnetic wall with nonzero transform and an explicit obstruction to filling it

An analytic embedded torus can carry an intrinsic harmonic field with any prescribed sufficiently small positive rotation, including Diophantine values, in its physical meridian and zero-linking longitude. That field extends uniquely to a Euclidean vacuum collar. For the explicit family below, a single ambient harmonic polynomial proves that the collar **cannot** extend as a regular tangent vacuum field throughout the bounded solid torus. The two conclusions concern the same wall, marking, Euclidean metric and field.

## The intrinsic field and its collar

Mark a meridian \(m\) and zero-linking longitude \(\ell\) of an oriented embedded analytic torus \(\Sigma\). In the orientation determined by this marking, write its conformal uniformization as \(\mathbb C/(\mathbb Z+\tau\mathbb Z)\), \(z=x+iy\), \(\Im\tau>0\). The one-form \(\alpha_\Sigma=dy/\Im\tau\) has periods \((0,1)\). The star on one-forms in dimension two is invariant under conformal metric changes, so this is the unique intrinsic harmonic representative of the period class. Its metric dual is nowhere zero and points vertically in the flat coordinate, with generally nonconstant speed for the embedded metric. One longitudinal turn advances by \(\tau-\Re\tau\) in the universal cover, giving signed meridional transform \(-\Re\tau\). Replacing the longitude by \(\ell+j m\) changes this reported number by an integer. Below the longitude is fixed by its physical linking number.

On analytic charts solve the scalar Cauchy problem \(\Delta\Phi=0\), \(d_\Sigma\Phi=\alpha_\Sigma\), \(\partial_n\Phi=0\) on \(\Sigma\). Integrate the closed analytic wall form locally to set the Dirichlet value. The analytic surface is noncharacteristic for the scalar Laplacian. Cauchy–Kowalevski gives a solution near each chart and uniqueness up to the constants relating the local primitives. The derivatives consequently glue on a collar, which can be taken uniform in width for each fixed compact wall. The field \(d\Phi\) is single-valued, current free, solenoidal, tangent on \(\Sigma\), nonvanishing in a smaller collar and has the prescribed longitudinal period. The scalar potential has that period as monodromy. Surface co-closure and the boundary Laplacian decomposition give \(\partial_{nn}\Phi=0\) on the wall as well.

## An analytic family with the physical marking

In the unit three-sphere use coordinates

\[
 z_1=e^{i\alpha}\cos(\chi/2),\qquad
 z_2=e^{i(\alpha+\lambda)}\sin(\chi/2).
\]

Take the Hopf inverse image of the embedded graph \(\chi(\lambda)=\pi/2+\delta\cos(2\lambda)\), \(0<|\delta|\ll1\). The solid torus on the north side is the inverse image of the closed disk inside that graph containing the north pole. Stereographic projection from \((z_1,z_2)=(0,1)\), strictly outside this solid torus, gives a bounded embedded analytic Euclidean wall with coordinates

\[
 X+iY=z_1/(1-\Re z_2),\qquad Z=\Im z_2/(1-\Re z_2).
\]

Pinkall's Hopf-torus construction expresses the flat lattice in terms of the enclosed base area and curve length. Here both the physical marking and the area and length dependence can be read from the parametrization. [Pinkall, *Hopf tori in \(S^3\)*, Inventiones Mathematicae 81 (1985)](https://www.maths.ed.ac.uk/~v1ranick/papers/pinkall.pdf)

Write \(h=\sin^2(\chi/2)\) and \(k=\tfrac12\sqrt{(\chi')^2+\sin^2\chi}\). The wall metric in \(S^3\) is \((d\alpha+h\,d\lambda)^2+k^2d\lambda^2\), and stereographic projection only multiplies it by a conformal factor. Put \(A=\int_0^{2\pi}h\,d\lambda,\ H=\int_0^{2\pi}k\,d\lambda\). In the flat coordinate \(\zeta=\alpha+\int h\,d\lambda-i\int k\,d\lambda\), a meridian at fixed \(\alpha\) and increasing \(\lambda\) has period \(A-iH\). It bounds the lifted northern disk with \(z_1\) of constant phase. The Hopf fibre has period \(2\pi\). Its push-off of the northern core has one normal winding, since the phase of \(z_2\) winds once. The zero-linking longitude instead winds \(\alpha\) positively once at constant \(\alpha+\lambda\). It goes once along the core and has \(z_2\) of constant phase, hence zero linking. Its homology class is fibre minus meridian. This fixes the integer in

\[
 \tau=\frac{2\pi}{A-iH}-1,\qquad
 \alpha_\Sigma=\frac{d\alpha+(h-(A/H)k)d\lambda}{2\pi}.
\]

The meridian orientation here agrees at \(\delta=0\) with the increasing poloidal angle in the physical \((R-R_0,Z)\) plane. Reversing that convention reverses the reported transform. The zero-linking longitude stays fixed. The outward boundary orientation used in Stokes' theorem below is set by the ambient Euclidean volume.

The shift \(\lambda\mapsto\lambda+\pi/2\) changes the sign of \(\chi-\pi/2\), so \(A=\pi\) exactly. Taylor expansion of the length gives \(H=\pi+3\pi\delta^2/4+O(\delta^4)\). Consequently

\[
 \iota=-\Re\tau=\frac{H^2-\pi^2}{H^2+\pi^2}
      =\frac34\delta^2+O(\delta^4).
\]

This analytic family realizes every sufficiently small positive transform by continuity, including Diophantine values chosen in that interval. Its nonzero transform in the specified frame comes from changing the embedded curve length at fixed enclosed area.

## A complete filling test

Let \(D\) denote the physical bounded solid torus. Any closed wall form \(\alpha_\Sigma\) with zero meridian period admits a smooth closed extension \(\alpha_0\) into \(D\). Extend a cohomological generator and correct its boundary trace by the differential of an extended function. Let \(\alpha_D=\alpha_0+du\) be the unique co-closed extension of this trace so obtained by solving a scalar Dirichlet Poisson problem with \(u|_\Sigma=0\). All such closed trace extensions differ by a differential with constant boundary primitive. Set \(g=\alpha_D(n)\). For every smooth harmonic scalar \(P\) on \(D\),

\[
 \int_\Sigma P g\,dS=\int_D\langle\alpha_0,dP\rangle\,dV.
\]

The \(du\) term has zero pairing by Green's identity. Since harmonic functions can be assigned arbitrary smooth boundary values, the vacuum collar fills with the given wall data **if and only if** every right side vanishes. In this case \(\alpha_D\) supplies the Neumann field and agrees on the collar by uniqueness of the harmonic Cauchy problem. Equivalently, subtract the boundary trace of the period-normalized tangent Neumann field, obtaining \(df\). A filling requires its Dirichlet-to-Neumann correction \(\Lambda f\) to vanish. The kernel of \(\Lambda\) on the connected domain consists exactly of constants.

For each ambient harmonic polynomial \(P\), choose a primitive \(d\gamma=*_E dP\) in \(\mathbb R^3\). The same test is computable **on the surface alone** as \(-\int_\Sigma\alpha_\Sigma\wedge\gamma\). For example \(P=2XY\) allows \(\gamma=(Y^2-X^2)dZ\). A second necessary integral check follows from Bochner. For a filled vacuum field \(B\), with \(\mathrm{II}(U,V)=\langle\nabla_U n,V\rangle\) for the outward normal,

\[
 \int_D|\nabla B|^2\,dV=-\int_\Sigma\mathrm{II}(B,B)\,dS.
\]

This follows from \(\Delta|B|^2/2=|\nabla B|^2\), symmetry of \(\nabla B\), and differentiating \(B\cdot n=0\) in direction \(B\). The polynomial test below decides the example directly.

## The polynomial \(2XY\) rejects the Hopf family at the stated pole

Write \(\phi=\alpha,\ t=\alpha+\lambda\). At \(\delta=0\) the stereographic wall is the ring torus \((R-\sqrt2)^2+Z^2=1\), with

\[
 R=(\sqrt2-\cos t)^{-1},\qquad Z=R\sin t,\qquad
 n_R=R-\sqrt2,\quad dS=R^2d\phi\,dt .
\]

Here \(\alpha_\Sigma=d\phi/(2\pi)\) extends as the smooth vacuum field \(e_\phi/(2\pi R)\) tangent to the wall, with longitudinal circulation one. The independent surface perturbation \(d_\Sigma Z\) illustrates the Dirichlet-to-Neumann check on this same round torus. If it is added to the trace, the Dirichlet correction is the ambient harmonic function \(Z\), with \(\partial_n Z=n_Z\) nonzero on an open part of the wall. This exact perturbation keeps the periods and changes the intrinsic harmonicity of the trace.

For small \(\delta\), put \(q'=h-(A/H)k\), taking the periodic primitive. Up to a harmless additive constant, \(q(\lambda)=\delta\sin(2\lambda)/4+O(\delta^2)\). The surface data are now \((d\phi+d_\Sigma q)/(2\pi)\). Let \(I(\delta)\) be the filling-test moment for \(P=2XY=R^2\sin2\phi\). A periodic extension of \(q\) and Green's formula give

\[
 2\pi I(\delta)=\int_{D_\delta}\frac{P_\phi}{R^2}\,dV
                  +\int_{\Sigma_\delta}q\,\partial_nP\,dS .
\]

The domain stays uniformly clear of the cylindrical axis. On the round wall the projected unit-\(\chi\) displacement has Euclidean length \(R/\sqrt2\) in the outward normal direction. Indeed in \(S^3\) it is normal of length \(1/2\), and the stereographic length factor there is \(\sqrt2 R\). The normal shape speed is thus \(V_n=(R/\sqrt2)\cos2(t-\phi)\). Differentiating the volume integral by its boundary normal speed and the surface term using \(q=0\) at zero amplitude, insert
\(P_\phi=2R^2\cos2\phi,\ \partial_nP=2R(R-\sqrt2)\sin2\phi\). Integration over \(\phi\) gives

\[
 I(0)=0,\qquad I'(0)=\frac14\int_0^{2\pi}\cos(2t)R^3(3\sqrt2-R)\,dt
                  =\pi\sqrt2 .
\]

For the last equality put \(a=\sqrt2\) and \(\cos t=a-1/R\). The integrand before the factor \(1/4\) becomes \(-3R^4+13aR^3-26R^2+6aR\). The integrals of \(R,R^2,R^3,R^4\) are \(2\pi,2\pi a,5\pi,7\pi a\), by differentiating \(2\pi/\sqrt{a^2-1}\). This proves \(I(\delta)\ne0\) for every sufficiently small \(\delta\ne0\). In particular a canonical-pole wall with Diophantine intrinsic transform and its unique vacuum collar can still fail the **global** tangent Neumann trace test. The incompatibility appears at order \(\delta\), while physical conformal shear appears at order \(\delta^2\).

## Interpretation

Roussel studies the Poincaré map of the harmonic field obtained **after solving the three-dimensional interior Neumann problem**, and proves vanishing of its first shape derivative at axisymmetric domains. The field prescribed here instead uses the two-dimensional wall representative. Our transform's vanishing first derivative is consistent with that result. Our nonzero Green moment rules out identifying these two fields on the perturbed wall; it does not determine the transform of Roussel's interior solution. [Roussel, *Shape differentiation for Poincaré maps of harmonic fields in toroidal domains*](https://arxiv.org/abs/2406.08178)

The collar can serve as a vacuum domain with independent current or boundary data on its inner side. Producing nested tori in that collar requires information about the return map **normal** to the selected wall. Intrinsic conformal shear gives the rotation on the wall alone. Producing trapped particle orbits additionally requires a three-dimensional strength barrier or appropriate drift control on the same field. In particular varying surface speed along a dense trajectory establishes neither an all-time guiding-centre bound nor a scalar-pressure equilibrium. The nonfilling theorem applies even if such local collar properties are separately established. These calculations and the interior obstruction are informal proofs.
