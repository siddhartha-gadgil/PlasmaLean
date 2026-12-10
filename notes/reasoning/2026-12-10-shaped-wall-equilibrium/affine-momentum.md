# A positive vacuum well excludes exact affine particle momentum

Let \(H\) be the circulation-normalized harmonic field filling the physical N-220 solid torus. For every sufficiently small positive design amplitude covered by the wall manuscript, **every time-independent first integral affine in velocity for a charged Newton–Lorentz particle is constant**, even if the integral is defined only on a connected open spatial patch. With zero electric field this conclusion already holds on one positive speed shell with an open set of launch directions over each point. The geometric input is a single positive, strict, three-dimensional minimum of \(|H|\). The construction places such a minimum inside every cell and proves a positive-definite Hessian there. Its amplitude threshold remains existential. [Wall, vacuum normalization and well construction](../2026-12-09-shaped-wall/05_final_manuscript.md)

## What conservation requires

Write \(J(x,v)=mK(x)\cdot v+q\psi(x)\) with \(m>0,\ q\ne0\). Take \(K,\psi\) of class \(C^2\), and \(E,B\) static \(C^1\) fields. At a launch \((x,v)\), substitution of \(m\dot v=q(E+v\times B)\) gives

\[
\dot J=m\,v\cdot DK(x)v+
q\{K\cdot E+v\cdot(\nabla\psi-K\times B)\}.
\]

If \(J\) is conserved along every local orbit, evaluation at \(v=0\) and at opposite velocities separates constant, linear and quadratic terms. An open velocity set at every spatial point suffices by polynomial uniqueness. Conversely the three resulting conditions make this derivative vanish along every trajectory:

\[
DK+DK^{T}=0,\qquad \nabla\psi=K\times B,\qquad K\cdot E=0.
\]

For \(E=0\), restricting the calculation to \(|v|=v_*>0\) still separates the linear and quadratic homogeneous terms by parity. An open subset of directions suffices by real analyticity on the connected sphere. With nonzero \(E\), testing a single speed could cancel \(K\cdot E\) against a scalar multiple of \(|v|^2\); use an open set in velocity space for that version.

For divergence-free \(B\), take curl of the gradient identity. The Killing equation gives \(\operatorname{div}K=0\), so \(DB\,K=DK\,B\). Thus \(K\cdot\nabla |B|^2=2B\cdot DK\,B=0\). Globally a single-valued \(\psi\) also requires zero circulation of \((K\times B)\cdot dx\) around every closed loop; on a solid torus it suffices to check its longitude after establishing closedness. This argument only uses the local necessary conditions. Enciso and Peralta-Salas use the same signed gradient identity to construct an exact full-particle confinement barrier on a smooth magnetic collar. [Lemma 7 and Remark 8](https://arxiv.org/html/2610.27893v1#S3)

## Why a local symmetry would reach the well

On a connected open Euclidean domain, every Killing field is the restriction of \(K_0(x)=a+\omega\times x\) with constant \(a,\omega\). Indeed, differentiating \(\partial_i K_j+\partial_j K_i=0\), adding the two cyclically permuted derivative identities and subtracting the third gives \(2\,\partial_i\partial_j K_k=0\). Every entry of \(DK\) is constant, and its skew part has the stated cross-product form.

The actual filled vacuum satisfies \(\Delta H=0\) componentwise, hence is real analytic throughout the connected interior. Both \(K_0\cdot\nabla |H|^2\) and \(DH\,K_0-DK_0\,H\) are analytic there. Their vanishing on any spatial open patch propagates through the entire interior. This argument allows a patch disjoint from all the wells. It requires neither an extension of \(\psi\) nor tangency of \(K_0\) to the wall.

At a strict local extremum \(p\) of a scalar preserved by \(K_0\), its local flow fixes \(p\). For small times the flow stays within the strict neighborhood and preserves the extremal value, attained there only at \(p\). Thus \(K_0(p)=0\). At a Morse critical point one can instead differentiate \(K_0\cdot\nabla |H|^2=0\) and use the invertibility of the Hessian. A nonzero rigid generator with a fixed point generates rotations about a line through that point.

## One positive Morse minimum suffices in vacuum

Choose coordinates centered at \(p\) with the putative rotation along \(e_z\). The commutation identity makes \(H\) rotation equivariant on a small ball about \(p\). At the fixed point \(H(p)=B_0e_z\), where \(B_0\ne0\), and \(A=DH(p)\) commutes with all rotations about \(e_z\). Curl-freeness makes \(A\) symmetric. Stationarity gives \(A^T H(p)=0\), hence \(Ae_z=0\). A symmetric map commuting with all planar rotations is scalar on the transverse plane. Divergence-freeness sets its trace to zero, so \(A=0\). Harmonicity of the components now gives

\[
\Delta |H|^2(p)=2\sum_{i,j}(\partial_i H_j(p))^2=0.
\]

A positive-definite Hessian has strictly positive trace. This contradiction excludes the rotation and therefore every nonzero \(K_0\). The remaining identity \(\nabla\psi=0\) gives constant \(J\).

There is also a proof covering degenerate **strict** extrema of positive strength. Write \(H=\nabla\Phi\) in the small ball with \(\Phi\) harmonic. The potential is rotation invariant since its rotate has the same gradient and agrees at the center. Expand its analytic Taylor series as \(\Phi(0)+B_0 z+P_\ell+\cdots\), where \(P_\ell\) is the first nonzero higher homogeneous term, of degree \(\ell\ge2\). Each homogeneous term is harmonic and rotation invariant. If \(\partial_zP_\ell=0\), \(P_\ell\) is a smooth radial harmonic function of \((x,y)\) at the origin, hence constant by the mean-value property. Thus \(2B_0\partial_zP_\ell\), the first nonzero term of \(|H|^2-B_0^2\), is a nonconstant homogeneous harmonic polynomial. It has zero spherical mean and assumes both signs. If all higher terms vanish, \(H\) is constant on the ball. Neither alternative permits a strict extremum.

## Independent check using only the cell geometry

The physical cell shift \(s\mapsto s+2\pi\) is an actual Euclidean rotation through \(2\pi/N\) in the N-220 embedding. It preserves the wall and the chosen circulation. Uniqueness of the normalized harmonic Neumann field makes \(H\) equivariant under this finite rotation. Its images of one off-axis strict minimum, for \(N\ge3\), include three distinct points on a horizontal circle of positive radius. No line contains three such points. The fixed-point argument therefore forces \(K_0\) to vanish at three noncollinear points. Subtracting its value at the first point from each other value makes \(\omega\) parallel to two independent chords, hence \(\omega=a=0\). Two distinct fixed points alone would still allow rotation around their connecting line. This second proof works as stated for any analytic divergence-free field with three noncollinear strict extrema, including fields with current. [Normalized field on the torus](https://arxiv.org/abs/2406.08178)

## Physical and formal scope

- A harmonic polynomial shows the one-well hypotheses are compatible. Set \(\Phi=B_0z+\tfrac g2(x^2-y^2)+\tfrac c6[z^3-\tfrac32 z(x^2+y^2)]\). Through quadratic order, \(|\nabla\Phi|^2=B_0^2+(g^2-B_0c/2)(x^2+y^2)+B_0c\,z^2\). The origin is a positive Morse minimum when \(0<B_0c<2g^2\). The quadratic strength profile is rotationally symmetric even though the exact vector field has no continuous Euclidean symmetry.
- The one-well obstruction survives sufficiently small \(C^2\) changes of the vacuum field on a closed ball about the minimum. Choose the ball where the strength Hessian is positive definite and the boundary strength exceeds the central value. Both strict inequalities persist, so the changed field has its own positive interior minimum. The conclusion extends to any connected vacuum region containing this ball, even if the perturbation breaks the discrete cell symmetry.
- The same three conditions hold for a relativistic affine **mechanical momentum** \(J=K\cdot p+q\psi\), with \(v=p/(m\gamma)\). Testing \(p=0\) isolates \(K\cdot E\). The even term at opposite momenta is \(p\cdot DK\,p/(m\gamma)\), and the odd term is \(qv\cdot(\nabla\psi-K\times B)\). This statement refers to the actual momentum variable. A gauge change of canonical momentum adds a spatial scalar to an affine expression and leaves the local class unchanged.
- This excludes a specific exact full-particle barrier mechanism in every open collar of the nominal filled vacuum. Particle loss times, confinement fractions, energy invariants, integrals nonlinear in velocity and approximate guiding-centre momenta require separate arguments. The result also does not transfer automatically to a new self-consistent magnetic field on the same wall.
- Lean checks the derivative at a launch, coefficient separation on all velocities and on a single positive speed sphere, the strength identity under commutation, the fixed-point implication from an invertible Hessian, the three-point rigidity test, and the one-axis vacuum matrix calculation. Harmonic analyticity, Killing classification, the N-220 well and the relativistic extension enter through the arguments above. [AffineMomentum.lean](../../../PlasmaLean/Theory/Kinetic/AffineMomentum.lean)
