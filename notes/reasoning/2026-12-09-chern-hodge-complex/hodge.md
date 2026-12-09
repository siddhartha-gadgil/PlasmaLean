# Prescribing interior vacuum-field derivatives by moving the wall

**Result.** On a round Euclidean solid torus, normal displacements supported on any nonempty open part of the wall can prescribe every sufficiently small change in any finite collection of interior vacuum-field jets. A jet here consists of the field and its spatial derivatives up to a stated order at a fixed point. The only restrictions on the prescribed tensors are symmetry and the trace conditions imposed by the Euclidean vacuum equations. The period of the magnetic one-form stays fixed. The result is local in the target data and exact for the final, deformed domain.

A related construction starts with a straight periodic guide, chooses finitely many wall controls once, and retunes them as the guide is bent into a bounded Euclidean torus. It produces exact, nonzero three-dimensional magnetic-strength minima at several prescribed points on a single normalized vacuum field. Matching additional Taylor coefficients enlarges a certified trapping neighborhood and improves its Maxwellian measure. The proof below is informal.

## The moving-domain equation and its adjoint

Let \(\Omega\) be a smooth solid torus, with outward normal \(n\), boundary \(\Sigma\) and an oriented longitudinal generator \(\gamma\). Fix \(\Gamma=\oint_\gamma B^\flat\ne0\). The harmonic Neumann representative satisfies
\[
 dB^\flat=0,\qquad \operatorname{div}B=0,\qquad B\cdot n=0.
\]
The weak problem on closed one-forms in the prescribed class minimizes the magnetic energy. Its solution is unique. The scalar potential \(\Phi\) is local, or globally multivalued with increment \(\Gamma\). All metric duals and spatial jets below use the physical metric.

Move the wall normally with speed \(h\) and keep the observation points fixed in space. The Eulerian shape derivative is \(\delta B=\nabla u\), because its period vanishes. It solves
\[
 \Delta u=0,\qquad \partial_nu=\operatorname{div}_\Sigma(hB),\qquad \int_\Omega u=0 .
\]
Indeed \(\dot n=-\nabla_\Sigma h\) and \(\partial_{nn}\Phi=-\operatorname{div}_\Sigma B\) on the wall. Differentiating \(B\cdot n=0\) gives the asserted sign. The compatibility integral vanishes on the closed wall. Roussel's pushed-back vector-field formula also contains the bracket \([V,B]\) with the deformation field. One can extend \(h n\) to be zero near every probe, which makes that bracket zero there. Roussel's paper establishes shape differentiability and also studies a different observable, the full-circuit boundary Poincaré map. [Roussel, Theorem 2.1 and equations (5)–(6)](https://arxiv.org/html/2406.08178#S2)

For a field jet of degree \(d\) use scalar-potential derivatives of orders \(1,\ldots,d+1\). Each derivative is a symmetric tensor, trace-free in every pair for orders at least two. Conversely any such tensors form the jet of their harmonic Taylor polynomial. In three dimensions the number of real components per point is \(\sum_{l=1}^{d+1}(2l+1)=(d+1)(d+3)\). Potential constants are gauge. Fix a covector \(\Lambda\) on a product of such spaces at a finite set \(P\). It gives a distribution \(T\) supported on \(P\) with \(\langle T,u\rangle=\Lambda(j\nabla u)\) and \(\langle T,1\rangle=0\). Solve the Neumann adjoint \(-\Delta w=T,\ \partial_nw=0\) by differentiation of the Neumann Green function in its source coordinates, or by the distributional Neumann inverse modulo constants. Its boundary trace is smooth. Green's identity gives
\[
 \Lambda(j\,\delta B)=
 \int_\Sigma w\,\operatorname{div}_\Sigma(hB)\,dA
 =-\int_\Sigma h\, B\cdot\nabla_\Sigma w\,dA .
\]
Thus the entire finite-dimensional cokernel is characterized by \(B\cdot\nabla_\Sigma w=0\) on the allowed control patch. An arbitrary prescribed Neumann datum has no such shape restriction. For comparison, ordinary Runge approximation gives harmonic 2-jet prescription for independently controlled boundary values. [Lassas, Liimatainen and Salo, Appendix A](https://doi.org/10.1007/s00208-019-01818-3)

## Why a rotational wall controls all finite jets

Take the bounded Euclidean torus \((R-R_0)^2+Z^2<a^2\), \(0<a<R_0\), with cylindrical angle \(\phi\). The field with period \(2\pi c\) is \(B=(c/R)e_\phi\), so the Neumann forcing above is \((c/R^2)\partial_\phi h\). Its average in \(\phi\) vanishes on each meridional circle of fixed poloidal position. Despite this genuine obstruction for boundary data, no finite interior jet is lost.

Suppose \(\Lambda\) annihilates all wall controls supported on an open patch. Let \(Z_{\rm rot}=\partial_\phi\) denote the spatial rotation generator. The adjoint gives \(Z_{\rm rot}w=0\) on that patch. Its normal derivative also vanishes there. Indeed rotation preserves the wall, its outward normal and its metric, so \(\partial_n(Z_{\rm rot}w)=Z_{\rm rot}(\partial_n w)=0\). The rotation generator commutes with the Laplacian. Therefore \(Z_{\rm rot}w\) is harmonic on \(\Omega\setminus P\) and has zero Cauchy data on the patch. Extending by zero across that patch gives a weakly harmonic function there. Interior unique continuation and connectedness of \(\Omega\setminus P\) force \(Z_{\rm rot}w=0\) throughout the punctured domain.

For clarity, each apparent singularity is removable as a *function off its center*. Choose a short positive rotation arc starting at \(p\in P\), ending in a ball disjoint from \(P\), and passing no other probe. In a small ball about \(p\), evaluation of \(w\) at that rotated position is harmonic across \(p\). On the punctured ball, integrate \(Z_{\rm rot}w=0\) along this fixed rotation arc whenever the arc avoids \(P\). Such starting points are dense, since the exceptional set is contained in finitely many one-dimensional arcs. Continuity gives equality on the entire punctured ball. This yields a harmonic extension. The original distribution \(w\) can still differ from the extension by distributions \(D\) supported at the individual probes. It follows that \(T=-\Delta D\), which pairs to zero with every collection of independently prescribed local harmonic polynomials. Consequently \(\Lambda=0\) on the stated target and the linearized shape map is surjective. This also covers probes at several distinct angles of the same field line.

The same argument works on the round periodic cylinder \(D_a^2\times(\mathbb R/2\pi\mathbb Z)\), using the translation generator \(\partial_s\), guide \(B_*\partial_s\), and normal derivative \(\partial_r\). Its control operator is \(B_*\partial_s h\), so it misses every \(s\)-independent boundary datum. Both generators used in the proof are nonzero at every interior probe. For a different base field one sufficient alternative is a dense boundary field line and full-wall control. Then the adjoint boundary trace is constant by continuity, and the same Cauchy uniqueness removes all probe singularities after subtracting that constant. Analyticity of the boundary and the unforced Neumann solution near it also lets vanishing of the boundary sensitivity on one open patch extend across a connected analytic wall. For other geometries the adjoint provides a rank test.

There is a concrete choice of controls. For a basis of target covectors let \(w_i\) be their adjoints, put \(s_i=-B\cdot\nabla_\Sigma w_i\), and take a smooth nonnegative weight \(\chi\) supported on the control patch, positive on a smaller open patch. The matrix \(\int_\Sigma\chi s_i s_j\,dA\) is positive definite by the proof. The normal displacements \(h_j=\chi s_j\), or their duals obtained by inverting this matrix, span the target. This gives a finite design procedure involving elliptic solves. It supplies no uniform lower bound on the smallest singular value for many probes, high derivatives, or a very small control patch.

## Exact prescription and two explicit directions

Use the selected finite displacements \(h_j\) in a normal graph with coefficients \(t_j\). Extend the deformation to an ambient diffeomorphism that equals the identity near the probes. On a fixed reference domain the scalar correction has a uniformly elliptic Neumann weak form whose coefficients depend smoothly on \(t\). One may take a fixed pulled-back closed period representative and a fixed reference-mean-zero gauge. Coercivity, or inversion of the compatible Neumann operator in fixed Hölder spaces, gives smooth parameter dependence. Interior regularity gives smooth dependence of all the finitely many probe derivatives. The finite-dimensional inverse function theorem now prescribes the target jets exactly for all targets sufficiently close to baseline. This reasoning retains the full finite list simultaneously. The real normal graphs remain smooth and embedded after decreasing the parameter neighborhood.

In the straight guide two explicit linear directions illuminate this result. On the unit-period-angle coordinate \(s\bmod2\pi\), with \(r^2=x^2+y^2\), take
\[
 u_Q=4 I_2(r)\cos(2\theta)\cos s,\qquad
 u_C=\tfrac13 I_0(r)\sin s-\tfrac16 I_0(2r)\sin(2s).
\]
Both are periodic harmonic scalars. At \(p=(0,0,0)\), \(u_Q=(x^2-y^2)/2+O(|(x,y,s)|^4)\) and \(u_C=[s^3-\tfrac32s(x^2+y^2)]/6+O(|(x,y,s)|^5)\). Their explicit normal wall displacements on \(r=a\) are
\[
 h_Q=4I'_2(a)\cos(2\theta)\sin s/B_*,
 \qquad h_C=[-I_1(a)\cos s/3+I_1(2a)\cos(2s)/6]/B_*.
\]
Indeed \(B_*\partial_s h=\partial_r u\) there. A shape restricted to this two-parameter family has additional uncontrolled nonlinear jets. The finite inverse above accounts for those jets.

At a point of the bounded round Euclidean torus, choose centered Cartesian coordinates with \(y\) the unit toroidal tangent. Prescribe an increment equal to the gradient jet of \(\delta(y^3-3yz^2)/6\), with small \(\delta>0\), retaining all desired jets at the other probes. Take \(c>0\). Both \(B\) and \(DB\) at the chosen point are unchanged. If \(S=|B|\), \(b=B/S\) and \(\ell\) denotes physical field-line arclength, then
\[
 \frac{dS}{d\ell}=b\cdot\nabla S,\qquad
 \frac{d^2S}{d\ell^2}=\nabla^2 S(b,b)+\nabla S\cdot (b\cdot\nabla)b .
\]
Along the original circular line \(S\) is constant. The chosen jet leaves the first derivative and the line-curvature term unchanged and adds exactly \(\delta\) to the second derivative. The resulting field has a strict frozen-line mirror minimum. The spatial gradient in the major radial direction at that point is still \(-c/R^2\). This illustrates why a line minimum alone does not give a three-dimensional energy barrier. Roussel shows that the *boundary* return map at the axisymmetric base has zero first shape derivative, and obtains return-map controllability at certain Diophantine boundaries with a geometric condition. Such return-map statements involve a whole circuit. The local jet theorem here has different observables. [Roussel, Sections 3 and 4](https://arxiv.org/html/2406.08178)

## Bend and retune to make actual three-dimensional wells

On one straight cell now allow both the wall coefficients \(t\) and the metric \(g_\kappa=dx^2+dy^2+(1+\kappa x)^2ds^2\) to vary. Work in length units such that a cell has length \(2\pi\), and fix circulation \(2\pi B_*\) per cell. The same fixed-domain elliptic inversion gives smooth dependence on \((t,\kappa)\). At each distinct chosen probe, use the physical orthonormal frame in its cross section, with third direction longitudinal. Record covariant potential derivatives in this frame. For \(\kappa>0\) this is the jet in a Euclidean Cartesian frame centered at the image point and held fixed when differentiating there. Merely differentiating components in a rotating cylindrical frame would omit connection terms. Each \(g_\kappa\) is flat and the physical-frame jet space is the same product of trace-free symmetric tensors. At \(\kappa=0\) the selected \(t\)-matrix is invertible. The parameter-dependent inverse function theorem provides \(t=t(\kappa,J)\) for every sufficiently small \(\kappa\) and every target \(J\) sufficiently close to the guide jet \(J_0\), with \(|t|\le C(|\kappa|+|J-J_0|)\).

For \(\kappa=1/N\), repeat \(N\) cells and embed them by
\[
 (x,y,s)\longmapsto\big((N+x)\cos(s/N),(N+x)\sin(s/N),y\big).
\]
The pullback metric is exactly \(g_\kappa\). The normalized harmonic field descends to a bounded smooth Euclidean torus and is tangent to the physical wall, with zero curl and zero divergence. Its full longitudinal circulation is \(2\pi N B_*\). The prescribed probes occur in \(N\) congruent copies in their respective rotated physical frames. Several different probes and jets can be specified within each cell. Data at different repeated copies must respect this symmetry. The flat periodic guide itself has translational holonomy. An arbitrary auxiliary Hodge metric need not be flat, have a single-valued Euclidean development, or embed as the desired domain. Here the metric, global embedding and physical arclength are supplied explicitly.

At each desired well prescribe the potential jet of the local harmonic polynomial
\[
  F=B_* z+\tfrac{G}{2}(x^2-y^2)
     +\tfrac{C}{6}\big[z^3-\tfrac32 z(x^2+y^2)\big],
  \qquad C=G^2/B_*,\quad B_*>0 .
\]
Coordinates in this formula are the centered Cartesian coordinates of that probe, with \(z\) the guide direction. For arbitrarily small \(G>0\) this is a nearby target. Its field is nonzero, \(\nabla S=0\), and
\[
  \nabla^2 S
    =\operatorname{diag}(G^2/B_*-C/2,\ G^2/B_*-C/2,\ C)
    =\operatorname{diag}(G^2/(2B_*),G^2/(2B_*),G^2/B_*) .
\]
Matching just the quadratic field jet makes that Hessian exact. A small ball about the probe consequently has strength strictly above \(B_*\) everywhere on its boundary. For static, electric-field-free Littlejohn dynamics, \(E=m v_\parallel^2/2+\mu S\) and positive \(\mu\) are conserved. An open set of births inside has \(E/\mu\) below the boundary strength. The entire guiding-centre trajectory remains inside for all time. In vacuum \(B_\parallel^*=S>0\), so smoothness and compactness on the energy cap give continuation. This is actual guiding-centre spatial confinement. A bounce count requires a clock or recurrence argument. The same local well has regular frozen mirrors for sufficiently small positive excess energies on a smaller population, since \(b\cdot\nabla(b\cdot\nabla S)>0\) near the minimum. Neither a rotational transform nor a family of interior magnetic tori follows from the finite jets. [Littlejohn's model](https://doi.org/10.1017/S002237780000060X)

## Matching more derivatives improves the well radius

Use fixed normalized units in this estimate. Fix the field jet degree \(d\ge2\) and prescribe all field derivatives through degree \(d\) to agree with \(\nabla F\), including its zero higher derivatives. Take \(0<\kappa\le G\), for example \(N=\lceil 1/G\rceil\) at sufficiently small \(G\). Smooth dependence on the finitely many controls in fixed higher norms gives \(O_d(G)\) departure from the guide field on a fixed small centered Cartesian ball, including derivatives through order \(d+1\). The physical frames and charts vary smoothly there after translating and rotating the probe to the origin. Taylor's theorem bounds the actual field difference from \(\nabla F\) by \(C_d G r^{d+1}\) on a sphere of radius \(r\).

The polynomial itself satisfies \(|\nabla F|-B_*\asymp G^2r^2\) on that sphere for all sufficiently small fixed upper bounds on \(G,r\). Indeed the positive quadratic form above dominates the \(O(G^3r^3+G^4r^4)\) remainder. Hence setting \(r=c_d G^{1/(d-1)}\), with sufficiently small \(c_d>0\), gives a lower strength gap of order \(G^2r^2\) on the sphere and an upper bound of the same order throughout the ball. On a smaller ball of radius \(\eta r\) the upper bound is smaller by a fixed factor when \(\eta>0\) is chosen small. A launch window \(\lambda_1 G r<|v_\parallel|<\lambda_2 G r\), with fixed sufficiently small positive coefficients and a fixed compact positive \(\mu\)-window, fits below the barrier in these units. This support is given by coordinate inequalities before computing any trajectories.

With uniform spatial births and a fixed positive-temperature physical Maxwellian, the position fraction across all repeated cells is bounded below by \(c_d' r^3\). Each cell has bounded volume, bounded away from zero. The chosen parallel window and moment window have Maxwellian mass at least \(c_d'' G r\), since \(S\) remains near the positive guide value. Thus the full-device fraction of actual guiding centres confined by these wells is at least
\[
       c_d''' G r^4 = c_d'''' G^{\,1+4/(d-1)} .
\]
For degrees \(2,3,5\) the powers are \(5,3,2\), respectively. This is a lower bound for this controllable local-well family. The constants and conditioning may deteriorate with \(d\). There is a sharp reason against taking all jets freely. An analytic Euclidean vacuum field agreeing to infinite order with the gradient of a globally defined polynomial would agree on the connected torus by unique continuation, contradicting its nonzero circulation. A normalized thermal fraction does not supply an operating temperature, coil design, prescribed orbit-width margin, or field-line transform.

## Flux normalization and a global obstruction

One can choose circulation or meridional magnetic flux \(\mathcal F\) to normalize the one-dimensional harmonic sector. Cutting the torus on a meridional disk gives \(\int_\Omega |B|^2\,dV=\Gamma\mathcal F\), with compatible orientations. At fixed \(\Gamma\) the energy derivative has no linear bulk term because \(\int B\cdot\nabla u=0\). Consequently
\[
   \delta\mathcal F=\Gamma^{-1}\int_\Sigma h |B|^2\,dA,\qquad
   \delta\operatorname{Vol}=\int_\Sigma h\,dA .
\]
At the straight constant guide and fixed period the two rows are proportional. They cannot both be independently adjusted at first order. Uniform axisymmetric swelling changes either scalar while leaving every guide jet unchanged, so either one can be added to the finite prescription with one extra control. In the bounded round Euclidean torus \(S^2=c^2/R^2\) varies across the meridian. Two smooth axisymmetric wall velocities concentrated at different major radii change the two scalars independently while leaving \(B=(c/R)e_\phi\) unchanged in the common interior. The implicit function argument therefore also permits their exact simultaneous prescription near that bounded base, using these extra full-wall controls. It gives no uniform conditioning for that pair as the guide becomes straight.

## Combining control with existing magnetic surfaces

For a fixed finite probe list, invertibility of its finite wall-response matrix is open in the base wall and metric. This follows by differentiating the same finite-parameter Neumann inverse once more, or by continuity of the linearized elliptic problem. The previously constructed small-amplitude two-helical-mode walls approach a round cylinder in every fixed smooth norm and have two interior Diophantine twist tori after gentle Euclidean bending. Thus sufficiently small exact changes in finitely many probe jets can be made on those particular vacuum devices as well. Choose the perturbation small enough for the interior invariant-circle inequalities and the existing particle energy gap to remain strict. This is a way of adjusting local features of a field with known transform. The size of the allowed jet neighborhood here depends on the device's KAM and energy margins. Creating an additional well or obtaining the improved \(G^{1+4/(d-1)}\) coverage on this same transform-bearing branch would require comparing the size of the requested jet changes with those margins. [Two helical modes and fixed annular barriers](../2026-12-09-conceptual-stellarator-design/fixed-radii.md) · [Norms for the bent vacuum fields](../2026-12-09-conceptual-stellarator-design/aspect-ratio.md)
