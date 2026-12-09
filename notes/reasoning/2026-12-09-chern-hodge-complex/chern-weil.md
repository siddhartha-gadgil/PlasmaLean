# Which projective Chern forms give a Euclidean magnetic field?

A curved \(SU(2)\) connection can be used in an exact harmonic lift over a Euclidean solid torus. Its noncommuting curvature drops out of the physical flux. The **area of the projective fibres** has a different effect. Constant area gives precisely the vacuum Neumann field. Variable area admits a strictly larger class of fields, characterized by a scalar integrating factor, but rules out nonzero force-free current. Two explicit choices of area on the same physical torus give a pressure-balanced field and a field that admits no scalar pressure even locally. These are informal mathematical results.

## 1. Build the five-dimensional problem

Let \((M,g)\) be a smooth compact oriented embedded Euclidean solid torus. Let \(a\in H^2(M,\partial M;\mathbb Z)\) have meridian-disk flux one. A physical flux form \(\beta=*_g B^\flat\) is solenoidal and tangent to the wall exactly when \(d\beta=0\) and \(i^*\beta=0\) on the boundary. Its vacuum equation is \(d(*_g\beta)=0\). Prescribing the flux is an alternative to fixing a longitudinal circulation, with conversion determined by the geometry.

Take a Hermitian rank-two bundle \(E\) with an \(SU(2)\) connection \(A\) and projectivize its **lines**. Write \(\pi:Y=\mathbb P(E)\to M\), \(Q=\mathcal O(1)\) for the dual tautological line, and \(\xi=c_1(Q,\nabla^Q)\) for its real normalized curvature. The bundle is topologically trivial in this example since the solid torus retracts to a circle. Its connection can have genuinely nonintegrable horizontal spaces and noncommuting curvature. Set the horizontal metric to \(\pi^*g\) and the vertical metric to the round projective metric scaled to have total fibre area \(w(x)>0\). The splitting is orthogonal, the orientation is base followed by complex fibre, and \(\partial Y=\pi^{-1}(\partial M)\).

One can check \(\xi\) explicitly. For a unit representative \(z\in E_x\), the real Hopf connection is \(-i z^\dagger Dz\) before passage to projective space. Its differential divided by \(2\pi\) descends to \(\xi\). In coordinates \(z=(\cos(\theta/2),e^{i\varphi}\sin(\theta/2))\) its vertical curvature is \(\omega=\sin\theta\,d\theta\wedge d\varphi/(4\pi)\). Extend \(\omega\) by zero on horizontal arguments. With the connection splitting,

\[
 \xi=\omega+q,\qquad q_{\rm hor}=-\frac{i}{2\pi}z^\dagger F_A z,\qquad
 \xi_{\rm mixed}=0,\qquad \int_{\pi^{-1}(x)}\omega=1 .
\]

Here \(q\) is horizontal but depends on the point in the fibre. At a base point a unitary gauge with \(A=0\) gives the formula by differentiating the Hopf connection, retaining the \(dA\) term. This is the projective version of the curvature and moment-map term in minimal coupling. [Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the presence of a Yang–Mills field*](https://doi.org/10.1073/pnas.74.12.5253)

## 2. Exact harmonic descent and its converse

For a closed relative base two-form \(\beta\), put \(\Omega=\pi^*\beta\wedge\xi\). When \(\beta\) represents \(a\), take a unitary line \(L\) with this normalized curvature and with a parallel framing on the boundary. Such data exist for a closed relative integral form. The underlying absolute line is trivial here. The boundary framing carries the meridional winding. The ordinary split-connection second Chern form of \(\pi^*L\oplus Q\) is exactly \(\Omega\). Its *relative* integral class is the product of the framed relative class of \(L\) and the absolute class of \(Q\); a framing of their direct sum along the entire boundary is not needed.

Three identities give the full result,

\[
 \Omega=\pi^*\beta\wedge\omega,\qquad
 \pi_!\Omega=\beta,\qquad
 *_Y\Omega=\pi^*(w^{-1}*_g\beta).
\]

The horizontal part \(q\) vanishes upon wedging with \(\pi^*\beta\) because the base has dimension three. The fibre volume form is \(w\omega\), giving the star formula in an oriented orthonormal frame. Closure follows from the representation with the closed form \(\xi\), even though the vertical extension \(\omega\) alone need not be closed. The wall condition pulls back. Thus \(\Omega\) is the relative harmonic representative precisely when

\[
 d\beta=0,\qquad i^*\beta=0,\qquad d(w^{-1}*_g\beta)=0. \tag{1}
\]

Every relative class has exactly one solution of (1). In dimension three the Hodge star of \(w^2g\) on two-forms is \(w^{-1}*_g\). Apply the relative Hodge theorem on \((M,w^2g)\). Equivalently the projected flux minimizes \(\int_M|\beta|_g^2\,dV_g/w\) in its class, the same as \(\int_Y|\Omega|^2\,dV_Y\). The lift exhausts the degree-four relative harmonic space upstairs. Indeed the \(S^2\) fibre is simply connected, so \(\pi_1(Y)\to\pi_1(M)\) is an isomorphism. By Poincaré–Lefschetz duality both \(H^4(Y,\partial Y;\mathbb R)\) and \(H^2(M,\partial M;\mathbb R)\) identify with one-dimensional first homology. The right inverse just constructed is injective, hence onto on classes, and harmonic representatives are unique. [Al-Zamil and Montaldi on harmonic fields with boundary](https://arxiv.org/abs/1004.2687)

In particular, at constant fibre area, every normalized relative harmonic class upstairs gives exactly the normalized Euclidean vacuum field. One can start with the integral class and solve upstairs without being given \(\beta\) explicitly. At fixed \(M,g,a,w\) varying the full \(SU(2)\) holonomy leaves the **entire projected field** identical. No rotational transform, mirror ratio or confinement margin can be altered by that variation alone. The lift inherits such observables if the physical domain already supplies them.

For a positive example with finite transform, take a physical domain and target vacuum field from the [two-torus construction](../2026-12-09-conceptual-stellarator-design/fixed-radii.md), rescaled to unit meridional flux. Choose a connection with two noncommuting curvature components on a small interior chart as in §5, cut off smoothly away from that chart, and use \(w=1\). The harmonic Chern representative then projects to precisely the rescaled field with its two original invariant surfaces and their rotational transforms. This corollary depends on the independent analytic existence argument for the physical tori. Flux normalization preserves field lines; physical guiding-centre birth parameters under a change of field magnitude would require separate accounting.

## 3. Why a pure non-Abelian characteristic square fails

Another possible generator would be \(\pi_!(\xi^2)\), requiring no input line \(L\). The cross term contributes \(2\int\omega\,q\). The vertical and horizontal squares vanish for dimensional reasons. Unitary invariance and trace one give \(\int zz^\dagger\omega=\mathrm{Id}/2\). Thus

\[
 \pi_!(\xi^2)=-\frac{i}{2\pi}\operatorname{tr}F_A .
\]

It vanishes **pointwise** for every \(SU(2)\) connection, including connections with large, noncommuting curvature. More generally the \(U(2)\) answer in this convention is minus the normalized first Chern form of the determinant connection, since \(c_1(E)=i\,\operatorname{tr}F_A/(2\pi)\). The sign corresponds to projectivizing lines and using their dual tautological bundle. The traceless part cannot supply a vacuum field through this square. This calculation concerns a specific degree and fibre integral. A more general connection on a different bundle does not satisfy the same moment-average identity automatically.

The framed relative data also admit a differential-character statement. With zero boundary connection form in its specified frame, denote the character of \(L\) by \(\hat a\). Then \(\pi_!(\pi^*\hat a\cdot\widehat c_1(Q))=\hat a\). The fibre degree of \(Q\) is one, giving the differential projection formula. On this pair one can also check the conclusion from the preceding curvature and boundary computation, since the flat relative ambiguity \(H^1(M,\partial M;\mathbb R/\mathbb Z)\) vanishes. The relative boundary datum matters because \(H^2(M;\mathbb Z)=0\). [Becker, *Relative differential cohomology*](https://arxiv.org/abs/1310.2851) · [Bär and Becker, fibre integration and the up-down formula](https://arxiv.org/abs/1303.6457)

Integrality alone does not impose the vacuum equation. A relative connection change can replace \(\beta\) by \(\beta+t\,d\lambda\), for any compactly supported base one-form \(\lambda\). Upstairs the Chern form changes by \(t\,d(\pi^*\lambda\wedge\xi)\), and the flux changes by \(t\,d\lambda\). This is a concrete transgression fixing the relative integral class. For instance, choose \(\lambda=x^2dy\) on an interior Euclidean coordinate ball with a smooth cutoff outside it. In that ball \(d(*_g d\lambda)=2dx\wedge dz\). Starting from a vacuum field, every \(t\ne0\) breaks vacuum there while preserving the integral meridian flux. The character itself can change under this connection variation.

## 4. What the area can design

Write \(\alpha=*_g\beta=B^\flat\). Equation (1) gives the exact local current law

\[
 d\alpha=d\log w\wedge\alpha,\qquad
 \operatorname{curl} B=\nabla\log w\times B .
\]

Consequently \(B\cdot\operatorname{curl}B=0\) everywhere. A force-free solution \(\operatorname{curl}B=\lambda B\) produced by this family must have zero current wherever \(B\ne0\), and the formula also gives zero curl at a field zero. Conversely, for a nowhere-zero solenoidal \(B\), \(\alpha\wedge d\alpha=0\) is locally sufficient to realize it with an appropriate fibre area. By Frobenius one has \(\alpha=h\,du\) locally with \(h\ne0\), and a local sign choice gives \(w=|h|>0\) and \(d(\alpha/w)=0\). A global application requires a single positive integrating factor, the relative boundary condition and the intended flux period. For a prescribed nonconstant area the Euclidean vacuum test is \(d\log w\wedge\alpha=0\). These tests distinguish current perpendicular to \(B\), its vanishing, and equilibrium with a scalar pressure.

**A pressure obstruction for a vacuum mirror with its field lines held fixed.** Start with a nonvanishing physical Euclidean vacuum field \(B_0\). Every smooth field with the same oriented, unparameterized field lines is \(B=wB_0\) for some \(w>0\). Since \(\operatorname{div}B_0=0\), solenoidality of \(B\) is equivalent to \(B_0\cdot\nabla w=0\). Such a field solves (1) with this fibre area. In particular on an invariant torus carrying a dense line, \(w\) is constant on that torus by continuity. A constant rescaling can fix its relative flux. Since \(\operatorname{curl}B=\nabla w\times B_0\),

\[
 (j\times B)^\flat=-\frac{w|B_0|^2}{\mu_0}\,dw,\qquad
 d(j\times B)^\flat=-\frac{w}{\mu_0}d|B_0|^2\wedge dw .
\]

On a contractible patch with \(dw\ne0\), a scalar pressure exists **if and only if** \(|B_0|^2\) is locally a function of \(w\). Integrating that function gives \(p(w)\). In particular \(|B_0|\) must be constant along the local field lines. A regular mirror, where \(B_0\cdot\nabla|B_0|\ne0\), therefore rules out this pressure construction wherever \(dw\ne0\). A magnetic well containing two regular mirrors cannot sit wholly inside such a pressure-gradient zone. This is a restriction on the specified field-line-preserving rescaling, leaving more general deformations of the physical field available.

## 5. An explicitly curved example and two pressure tests

In Euclidean cylindrical coordinates set \(M=\{(R-R_0)^2+Z^2\le b^2\}\) with \(R_0>b>0\) and toroidal angle \(\phi\). Write \(u=R-R_0,\ v=Z\). Choose two noncommuting generators \(T_1,T_2\) of \(\mathfrak{su}(2)\) and set

\[
 A=T_1u\,dv+T_2v\,d\phi .
\]

At \(u=v=0\), \(F_A=T_1du\wedge dv+T_2dv\wedge d\phi\). Its two independent curvature components do not commute. The projective horizontal distribution is nonintegrable. This gives a non-product connection geometry even though the bundle can be globally trivialized.

For *any* axisymmetric positive \(w=w(R,Z)\), let

\[
 I_w=\int_{(R-R_0)^2+Z^2\le b^2}\frac{w(R,Z)}{R}\,dR\,dZ,\quad
 c=I_w^{-1},\quad \beta=cw *_g d\phi,\quad B=\frac{cw}{R}e_\phi .
\]

The meridian disk has the orientation for which \(*_g d\phi=dZ\wedge dR/R\) is positive. The formula for \(I_w\) uses unsigned coordinate area. The resulting field has unit relative meridional flux, zero normal wall velocity, \(\operatorname{div}B=0\) by axisymmetry, and \(\alpha/w=c\,d\phi\). Hence its Chern four-form is harmonic upstairs for every such \(w\).

- **Non-product vacuum test.** For \(w=1\), \(I_1=2\pi(R_0-\sqrt{R_0^2-b^2})\), by polar integration on the cross-section. The projected field \(ce_\phi/R\) is vacuum, has circulation \(2\pi c\), and all its field lines are toroidal circles. For \(R_0=2,b=1\) the normalization is \(c=1/[2\pi(2-\sqrt3)]\). Its poloidal transform in the circular frame is zero despite the noncommuting auxiliary curvature.
- **Finite-pressure positive test.** The full family has \(\mu_0 j=(c/R)(-w_Ze_R+w_Re_Z)\), hence \((j\times B)^\flat=-c^2w\,dw/(\mu_0R^2)\). This force is locally a pressure gradient precisely when \(dR\wedge dw=0\) on the neighborhood, since its exterior derivative is \(2c^2w\,dR\wedge dw/(\mu_0R^3)\). Take \(w=R\) in normalized units. Then \(c=1/(\pi b^2)\), \(B=c e_\phi\), \(j=c e_Z/(\mu_0R)\), and \(p=p_0-(c^2/\mu_0)\log(R/R_0)\) satisfies \(\nabla p=j\times B\). Take \(p_0\) large enough for positive pressure. Net toroidal plasma current is zero, as is rotational transform. This is a fixed-wall equilibrium that may require a nonuniform wall load. A free plasma-vacuum pressure match has not been supplied.
- **Pressure countertest.** Take \(w=e^{\lambda Z}\), \(\lambda\ne0\) in the same normalized geometry. The force two-form test above is nonzero everywhere. This gives a harmonic relative integral Chern four-form upstairs whose projected field admits no scalar-pressure equilibrium, even locally. Normalization keeps it in the same unit-flux relative class as both preceding examples.

The constant and variable area cases have the same relative topological input, the same non-Abelian connection and the same physical wall. The metric choice changes the harmonic representative. The three examples give exact comparators for a numerical projective-bundle Hodge solver.

## Relation to earlier work and scope

The [auxiliary construction accompanying N-218](../2026-12-09-conceptual-stellarator-design/auxiliary-candidates.md) treated a product sphere and exhibited a variable-radius circle that breaks vacuum. The present result allows curved projective horizontal spaces with noncommuting holonomy, identifies **all** relative harmonic four-forms in this metric class, computes a purely non-Abelian null test, and derives the integrating-factor and pressure criteria. [N-32](../../theory/holomorphic-qs-brief.md) and the [existing circle-lift Chern-period calculation](../../../PlasmaLean/Theory/Fields/FormHYMBundle.lean) use a four-dimensional lift and torus periods. Those declarations do not establish the five-dimensional pushforward above.

Classical minimal coupling, Chern–Weil algebra, relative differential cohomology and Hodge theory supply the constituent results. The project-specific contribution is their combination, the scalar obstruction and the concrete design controls. For the target of finite vacuum transform, this channel directs attention to the physical domain: changing projective holonomy at fixed Euclidean geometry and flux cannot improve the observable. For a finite-pressure search, an area function gives a proposed local current whose pressure integrability can be tested before attempting invariant-surface or particle calculations. No new nonzero-transform equilibrium or formal Lean theorem is claimed here.
