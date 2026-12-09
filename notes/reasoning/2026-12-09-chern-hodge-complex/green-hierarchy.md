# How much must a vacuum collar change to fill its core?

Let \(D\subset\mathbb R^3\) be a bounded smooth solid torus with connected exterior and outward-oriented boundary \(\Sigma\). Prescribe a smooth closed tangential one-form \(a\) on the wall with zero meridian period. A vacuum collar with these data also has zero normal component at the wall. The calculations below require only the wall data until the comparison with the collar. This extends the [single quadratic test](conformal-wall.md).

Extend \(a\) as a closed form into \(D\), then add an exact correction with zero Dirichlet boundary values to make it co-closed. The result \(B_D^\flat\) is unique, since a closed form with zero tangential trace is exact here and a harmonic primitive with constant boundary value is constant. Let \(r=B_D\cdot n\), which has mean zero. Write \(B_N=B_D-\nabla u\) for the tangent vacuum field of the same period, so \(\Delta u=0\) and \(\partial_n u=r\). A filling with the given collar exists exactly when \(r=0\). Matching both traces then identifies the fields near the wall by uniqueness of harmonic Cauchy data.

For an ambient homogeneous harmonic polynomial \(P\) of degree \(n\ge1\), let \(E=x\partial_x+y\partial_y+z\partial_z\) and \(\gamma_P=(n+1)^{-1}\iota_E(*dP)\). Cartan's formula gives \(d\gamma_P=*dP\). Stokes' formula and the Neumann condition give the observable

\[
m(P)=-\int_\Sigma a\wedge\gamma_P
=\int_\Sigma P r\,dS
=\int_D\nabla P\cdot\nabla u\,dV .
\]

It can be evaluated before an interior field is known. Additive constants give zero. The quadratic test used on the Hopf wall used a different primitive, with the same integral.

**Completeness.** If every polynomial moment vanishes, the Newton single-layer potential of \(r\) vanishes outside a ball enclosing \(D\). Indeed every coefficient of its convergent exterior multipole expansion pairs \(r\) with a solid spherical harmonic. Unique continuation propagates zero throughout the connected exterior. The common interior and exterior trace is zero. Interior Dirichlet uniqueness and the jump of the normal derivative now give \(r=0\). Conversely \(r=0\) annihilates every moment. This argument uses the connected exterior to recover the trace on the entire wall. [Laplace single-layer potentials and traces](https://scidok.sulb.uni-saarland.de/bitstream/20.500.11880/25968/1/Dissertation_5050_Hild_Andr_2005.pdf)

**Size of the correction.** For independent test polynomials modulo constants let \(G_{ij}=\int_D\nabla P_i\cdot\nabla P_j\) and \(m_i=m(P_i)\). Orthogonal projection in Dirichlet energy gives

\[
m^T G^{-1}m\;\le\;\int_D|B_D-B_N|^2\,dV.
\]

Increasing the test spaces through all harmonic degrees gives monotone convergence to the full right side. Indeed, take a harmonic \(H^1\) function energy-orthogonal to the polynomial span. Its weak normal derivative is in \(H^{-1/2}(\Sigma)\) and annihilates all harmonic polynomials. The preceding single-layer proof applies to that density with common \(H^{1/2}\) trace and distributional jump, so the normal derivative vanishes. The function is constant. This proves density in the energy space modulo constants. A finite value is a rigorous exclusion or lower bound when the finitely many integrals are themselves validated. A small finite value alone cannot establish closeness.

**Example.** At zero Hopf amplitude, \(D\) is obtained by revolving the unit disk in \((R-\sqrt2,Z)\). For \(P=2XY\), \(|\nabla P|^2=4R^2\). Thus

\[
G(0)=8\pi\int_{(R-\sqrt2)^2+Z^2<1}R^3\,dR\,dZ=22\sqrt2\,\pi^2 .
\]

The wall calculation gives \(m(P)=\pi\sqrt2\,\delta+O(\delta^2)\) for longitudinal circulation one. Smooth domain variation and the one-dimensional projection imply

\[
\liminf_{\delta\to0}\frac{\|B_D-B_N\|_{L^2(D_\delta)}^2}{\delta^2}
\ge\frac1{11\sqrt2}.
\]

This measures the volume energy of the correction from the harmonic Dirichlet extension. The separate [wall-trace estimate](filled-wall.md) measures a different quantity. Neither energy determines the winding of the physical Neumann field.
