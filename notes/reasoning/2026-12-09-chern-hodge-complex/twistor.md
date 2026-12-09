# What a minitwistor potential can construct on a Euclidean solid torus

Two explicit vacuum fields answer different parts of the inverse problem. The first has a genuine magnetic boundary and a mirror on every field line. Its field lines close and its particles escape. The second has primitive magnetic circulation and a strict three-dimensional minimum of field strength. A monotone coordinate prevents it from supporting a magnetic wall in the indicated tube.

## Marking the period in the transform

The real Euclidean incidence section of the oriented-line space \(Z=T\mathbb P^1=\mathcal O(2)\) is
\[
\eta_X(\zeta)=x+iy+2z\zeta-(x-iy)\zeta^2 .
\]
The reality map is \((\zeta,\eta)\mapsto(-1/\bar\zeta,-\bar\eta/\bar\zeta^2)\). At fixed \(\zeta\), the real level set \(\eta_X(\zeta)=a\) is an oriented line. Every branch of a holomorphic function of \(\eta_X(\zeta)\) is harmonic, since its complex gradient is null and the incidence section is linear in \(X\). Coefficients \([\zeta^j]\eta_X^n\), equivalently contour residues at zero, span the degree-\(n\) harmonic polynomials. The supplied continuation proves this spanning statement and already treats small perturbations of its certified seed by pole-free rational harmonic functions. [Whittaker](https://doi.org/10.1007/BF01444290) · [Hitchin](https://ora.ox.ac.uk/objects/uuid%3A9d810b44-31e1-4386-a39a-e2d099c76d4a) · [Supplied continuation, algebraic family](../../../sources/fusion_complex_geometry_reproducibility/continuation_family.tex)

An affine datum is \(\operatorname{Im}\log(\eta_X(\zeta)-a)\). Its differential on the complement of the line is globally defined. Its period on an oriented closed curve is \(2\pi\) times the winding of that curve about the line, oriented by the real and imaginary coordinates of \(\eta\). Thus one may fix the circulation on the core by linking, then change the local jet by adding polynomial residues. The two-direction identity
\[
\nabla\eta_X(\lambda)\cdot\nabla\eta_X(\nu)=-2(\lambda-\nu)^2
\]
shows that the harmonic sum \(F=f(\eta_X(\lambda))+g(\eta_X(\nu))\) has complex squared gradient \(-4(\lambda-\nu)^2 f'g'\). For distinct directions and nonzero derivatives it ceases to be horizontally conformal. This gives an explicit way out of the single-harmonic-morphism obstruction below.

These formulas use specified sections, marked curves, and divisors disjoint from the observing domain. In a nonconvex torus there can be several components of the intersection with one oriented line. A local potential or a bundle on the whole space of incident lines does not specify gluing across those components. The circle lift on \(\Omega\times S^1\) in the supplied continuation already records the circulation as a Chern period. The general inverse Ward correspondence requested in the handoff, including a prescribed physical boundary and the nonlinear quasisymmetry conditions, remains open here. [Handoff, §9](../../../sources/complex_geometry_handoff.pdf) · [Supplied continuation, complex-surface lift](../../../sources/fusion_complex_geometry_reproducibility/continuation_geometry.tex)

## A spherical Cassini tube with exact mirrors

Let \(r=|X|\), \(w=(x+iy)/(r+z)\) be stereographic direction, \(R(w)=w^2-1\), \(s=|R(w)|\), and \(\Phi=\arg R(w)\). The real and imaginary parts of a local branch of \(\log R\) are harmonic on the unit sphere by conformality of stereographic projection. Their degree-zero homogeneous extensions are harmonic on three-space away from the singular rays, by the spherical formula for the Laplacian. Their Euclidean gradients are perpendicular, tangent to spheres, and equal in norm. [Baird and Wood, harmonic morphisms and conformal geodesic foliations](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/harmonic-morphisms-and-conformal-foliations-by-geodesics-of-threedimensional-space-forms/0346A6EDBBEADDB40703834356A82954)

The holomorphic curve behind this example is the zero section \(\eta=0\) of \(\mathcal O(2)\), the congruence of oriented lines through the origin. Solving \(\eta_X(\zeta)=0\) on the real slice gives the antipodal roots \(-w\) and \(1/\bar w\). The chosen root evaluates the meromorphic function \(\zeta^2-1\) on that curve. Complexification replaces \(r\) by the chosen sheet of \(r^2=x^2+y^2+z^2\), branched over the complex null cone. The marking and the explicit compact real tube below keep this square-root choice and the logarithm differential regular. On the direction sphere the two simple zeros and the double pole of \(R\) account for charges \(+1,+1,-2\).

Choose \(r_0>0,\ 0<s_0<1\) and \(0<d<\min(r_0,s_0,1-s_0)\). For \((r-r_0)^2+(s-s_0)^2\le d^2\) and \(t\in\mathbb R/2\pi\mathbb Z\) put
\[
w=\sqrt{1+s e^{it}},\qquad
X=\frac{r}{1+|w|^2}(2\Re w,2\Im w,1-|w|^2).
\]
The square root with positive real part is single-valued because \(s<1\). Stereographic projection and \(R\) recover \(r,s,t\), proving that this is a smooth embedded Euclidean solid torus. The bounds exclude \(R=0,\ w=0,\ w=\infty\) and the radial origin. Along \(B=\nabla\Phi\), both \(r\) and \(s\) are constant, while \(\dot t=|B|^2>0\). Every boundary obtained by a smaller concentric disk is magnetic. A longitude has circulation \(2\pi\) and the meridian has zero. In this disk framing, return in \(t\) leaves each poloidal coordinate fixed, so the return map is the identity.

The spherical metric gives throughout the tube
\[
S=|B|=\frac{(1+|w|^2)|w|}{rs},\qquad
|w|=(1+2s\cos t+s^2)^{1/4}.
\]
Every field line has a nondegenerate minimum at \(t=\pi\) and a nondegenerate maximum at \(t=0\). The mirror ratio is
\[
\frac{S_{\max}}{S_{\min}}=\frac{(2+s)\sqrt{1+s}}{(2-s)\sqrt{1-s}} .
\]
These spherical Cassini ovals are nonplanar. A plane section of a sphere maps to a generalized circle. On any finite circle \(w=c+a e^{it}\), \(a>0\), constant modulus of the polynomial \(w^2-1\) would force it to be a monomial in \(e^{it}\). Indeed the Fourier coefficient at the distance between the highest and lowest nonzero powers of a polynomial is nonzero in its squared modulus. The leading coefficient is \(a^2\); the other two, \(2ca\) and \(c^2-1\), cannot both vanish.

The radial derivative is \(\partial_r S=-S/r\), so the along-line mirror minimum is never a spatial minimum. In fact \(\Psi=\log|R|\) is bounded on the tube and \(\nabla\Psi=B\times e_r\). In vacuum the guiding-centre equations give \(\dot\Psi=-(\mu S+m v_\parallel^2)/(qr)\). For fixed positive energy this has fixed sign and magnitude bounded below. Every such birth exits the tube. The corresponding full Lorentz obstruction and its proof are in [Angular escape](angular-escape.md).

## Why an irrational magnetic surface forces a different construction

Suppose \(d\Phi,dH\) descend globally as closed real one-forms on a Euclidean solid torus, with additive constants allowed for **both** potentials. Assume their local pair defines a regular harmonic morphism on a neighbourhood of a proposed smooth invariant torus, so the gradients are orthogonal and of the same nonzero length there. Let \(B=\nabla\Phi\) have nonzero longitudinal period \(P\). If an orbit of \(B\) is dense in the proposed torus, no such pair can exist.

Indeed \(H^1(\Omega;\mathbb R)\) has rank one, so \(dH=\lambda d\Phi+df\) for a globally defined \(f\), where \(\lambda\) is the ratio of longitudinal periods. Integration along an orbit on the compact torus gives
\[
f(X(T))-f(X(0))=-\lambda\int_0^T |B|^2\,dt .
\]
Boundedness of \(f\) there and a positive lower bound for \(|B|\) force \(\lambda=0\). Now \(H\) descends to a real first integral. Density makes it constant on the proposed torus. Its gradient never vanishes there, so its level surface has the same tangent planes as the torus. The common kernel of \((dH,d\Phi)\) is consequently tangent to that torus. The fibres of a regular three-dimensional harmonic morphism to a surface are geodesics, hence Euclidean straight lines. Their smooth unit field, oriented by \(\nabla\Phi\times\nabla H\), is complete on the compact torus. A complete unit-speed straight line is unbounded. This excludes the single-harmonic-morphism ansatz with additive monodromy and is consistent with the rational Cassini example. [Baird and Wood](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/harmonic-morphisms-and-conformal-foliations-by-geodesics-of-threedimensional-space-forms/0346A6EDBBEADDB40703834356A82954)

## A finite inverse contour calculation with a genuine spatial well

Set \(u=x-1,\ v=y,\ w=z\); here \(w\) denotes a real Cartesian displacement. Away from the \(z\)-axis take
\[
\Phi=\arg(x+iy)+Q_2+Q_3,\qquad
Q_2=u^2-w^2+uv,\quad
Q_3=\tfrac23 v^3-\tfrac32vu^2-\tfrac12vw^2.
\]
Both corrections are harmonic and single-valued. To recover their contour data write \(H_{nj}=[\zeta^j](u+iv+2w\zeta-(u-iv)\zeta^2)^n\). Direct expansion gives
\[
Q_2=\Re((1-i)H_{20}/2)-H_{22}/4,\qquad
Q_3=-(13\,\Im H_{30}+\Im H_{32})/24 .
\]
Near \(p=(1,0,0)\), the angular term has third-order Taylor polynomial \(v-uv+u^2v-v^3/3\). The total jet is \(v+u^2-w^2+v^3/3-v(u^2+w^2)/2\). Consequently \(B(p)=(0,1,0)\), \(\nabla |B|(p)=0\), and the Hessian of \(|B|\) in coordinates \((u,v,w)\) is \(\mathrm{diag}(3,2,3)\). The transverse strength curvature is \(2^2-1=3\); the \(v\)-curvature is \(2\). The local vacuum guiding-centre energy barrier gives an open positive-measure set of sufficiently deep births confined to a ball about this spatial minimum.

On the unit circle \(x=\cos t,\ y=\sin t,\ z=0\), one has
\[
B_x=u(2-3y),\qquad B_y=1-2u-\tfrac72u^2,\qquad B_z=0 .
\]
At \(u=0\), \(B_y=1\). If \(y=2/3\), then \(x=\pm\sqrt5/3\) and \(B_y=5x-22/9\ne0\). Compactness gives a sufficiently thin embedded round solid torus on which \(B\) is nonvanishing with longitudinal circulation \(2\pi\). Within such a tube \(2+y>0\), and \(\dot z=-(2+y)z\) in field-line time. Every compact fully invariant set there must lie in \(z=0\), since the maximum and minimum of \(z\) on that set must have zero derivative along their full orbits. This rules out a compact magnetic wall enclosing the pocket in the indicated tube.

A mutation preserves the physical well and removes that obstruction. Add \(\lambda w\,\Re((u+iv)^3)\), a homogeneous harmonic quartic. It preserves the three-jet and the period. On \(z=0\) its contribution to \(B_z\) has opposite signs at \(t=\pi\) and \(t=\pi/3\). Small nonzero \(\lambda\) keeps the core nonvanishing. The next test is an elliptic return orbit and nonzero twist for the mutated field, or a different monotone observable. A magnetic boundary and irrational transform remain open for this mutation.

For an already prescribed wall, two harmonic potentials giving the same circulation and normal trace differ by a single-valued harmonic function with zero Neumann data. Integration by parts makes that difference constant. A search over residues on that fixed domain must therefore test its normal trace. The freedom in the two examples comes from constructing a domain or relaxing the wall condition.
