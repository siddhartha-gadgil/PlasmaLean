# A continuous weak pressure equilibrium with the two original magnetic traces

| Field | Value |
|---|---|
| ID | N-302 |
| Kind | Constructive weak static MHD equilibrium and magnetic-energy separation |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220, N-236, N-251 |
| Dependency requirement | A fixed accepted smooth N-220 torus and its two original marked surfaces and physical-time angular conjugacies. The weak construction uses the bounded-domain scheme of Enciso, Peñafiel-Tomás and Peralta-Salas. |
| Produces | A continuous distributional stress equilibrium on the entire shaped device, with exact C1 on both marks, nonconstant positive scalar pressure and an invariant topological torus foliation across their intervening shell. Matched flux forces a finite magnetic-energy increase. |
| Status | The bounded-domain adaptation and weak gluing are manuscript arguments. Lean transfers the actual embedded C1 contract, checks the characteristic symbol and the stress conversion, and proves the equipartition and separation estimates. |
| Last updated | 11 December 2026 |

There is an exact static **weak** equilibrium on the original shaped vessel with \(B=H\) on both marked tori and the material wall. The scalar pressure is positive and nonconstant. The intermediate shell has fixed positive width. A selected magnetic flow carries a foliation of this shell by topological tori. This construction has two measurable costs. The gas pressure varies along the original dense magnetic lines on each mark, which precludes classical force balance there. Matching the original cut flux requires at least \(1/2-o(1)\) of the original magnetic energy in the field difference in the weak-shaping limit. The existence theorem used here permits Hölder fields and tests the divergence of the full stress against smooth displacements. [Bounded-domain existence theorem, §9](https://arxiv.org/html/2501.13632v1#S9) · [Original marks and physical framing](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## Why analytic Cauchy data on the mark are insufficient

For smooth scalar MHD, use \(\operatorname{div}B=0\) and \((B\cdot\nabla)B=\nabla(|B|^2/2+\mu_0p)\). Its principal symbol in the direction of a unit normal \(n\), on derivatives \((d,s)\) of \(B,p\), is
\[
 \big(n\cdot d,\;(B\cdot n)d-(B\cdot d+\mu_0s)n\big).
\]
It is invertible if \(B\cdot n\ne0\). On a marked magnetic surface \(B\cdot n=0\), every tangent vector \(d\), together with \(s=-B\cdot d/\mu_0\), is in its kernel. Analytic data on a transverse poloidal disk admit local Cauchy–Kowalevski evolution, but returning after a full toroidal turn imposes a separate functional condition. On the closed marked surface, the formal recurrence instead inverts a Diophantine transport operator twice per order. Its finite-order estimates do not bound the size of the infinite series. Recent smooth constructions allow the embedded tori and field traces to move. Neither route establishes convergence of the pressure jet on these fixed marks. [All-order recurrence](shaped-wall-warped-pressure-jet.md) · [Smooth arbitrary-knot MHD construction, Theorems 1.1 and 1.6](https://arxiv.org/html/2611.21574v1#S1)

## A smooth auxiliary field on the actual shell

Let \(\Omega_0,\Omega_1,\Omega_2\) be the core, the annulus between the marks, and the annulus between the outer mark and the actual wall. Use \(v_0=H\) in the first and last chambers. In the middle chamber use oriented coordinates \(X(r,q)\) with \(0\le r\le1,\ q\in(\mathbb R/2\pi\mathbb Z)^2\). At both ends take the physical-time linearizing angular parametrizations of the marked tori, in the same meridian–longitude homology frame. They extend across the annulus. Start with the nested graph coordinates of the original smooth isotopy. The relative angular maps have the identity mapping class and hence are smoothly isotopic to the identity. Extend in separate end collars. If \(A(q)\) is the surface Jacobian of either boundary parametrization, choose the outward radial normal derivative of \(X\) there with length \(1/A(q)\) in normalized coordinates. This is a smooth positive change of transverse coordinate and makes \(J=\det DX=1\) on both end faces. One can realize these endpoint derivatives independently by rescaling the normal collar coordinate, then joining the collars by a product parametrization.

Set \(v_0^r=0,\ Jv_0^{q^1}=c_1(r),\ Jv_0^{q^2}=c_2(r)>0\). The curvilinear divergence formula makes \(v_0\) exactly solenoidal. Choose \((c_1,c_2)\) at each end to be the physical magnetic frequency vector there, so that \(v_0=H\) pointwise. The quotient \(c_1/c_2\) may interpolate smoothly from \(\sqrt2/8\) to \(\sqrt2/2\) in the full-turn frame. This fixes field-line curves on each smooth initial leaf, with only a positive reparametrization of magnetic time by the Jacobian. For an optional flux match multiply both components by \(e^{k\chi(r)}\), where \(\chi\) is smooth, positive in the open annulus and zero at both ends. The meridional cut flux is then \(2\pi\int_0^1 c_2 e^{k\chi}\,dr\). It is continuous and strictly increasing from zero to infinity as \(k\) ranges from \(-\infty\) to \(+\infty\). Choose \(k\) to match the positive cut flux of \(H\) in the shell. The result uses the true volume Jacobian and leaves both marked traces exact. [Marked angular coordinates and gauge](shaped-wall-warped-pressure-jet.md)

## A boundary-preserving construction and gluing

Write \(P_E\) for Euler pressure, in \(\mathrm T^2\). The bounded-domain construction in Theorem 9.2 gives \(B\in C^\alpha\) satisfying \(\operatorname{div} B=0,\ \operatorname{div}(B\otimes B+P_E I)=0\). For any allowed \(\sqrt{2/3}<\tau<1\), its approximating volume-preserving diffeomorphisms converge to a volume-preserving Hölder homeomorphism \(\Phi\), and their pushforwards of \(v_0\) converge uniformly to \(B\). Each stage is the identity near the boundary. Consequently \(\Phi|_{\partial\Omega_i}=\mathrm{id}\) and \(B|_{\partial\Omega_i}=v_0\). The pressure starts at \(P_{E,0}=-(1-\varphi_\varepsilon)|v_0|^2\), which is zero near each boundary. At each main iteration the pressure correction is a scalar multiple of \(1-\rho_{q+1}\), supported away from the boundary and summable uniformly. The subsequent perturbations retain that pressure. Thus the continuous limit has \(P_E=0\) on **every** boundary component. This last point is essential to gluing. [Pressure updates in §§3.3 and 7.1, boundary construction in §9](https://arxiv.org/html/2501.13632v1)

Theorem 9.2 states its result for a domain with torus boundary. Here the following modification of its proof handles a chamber with two boundary components. Take disjoint smooth collars and the same cutoffs with respect to their union. In each collar Proposition 9.1 extends the tangent boundary tensor \(v_0\otimes v_0\) to a smooth symmetric divergence-free \(M_1\). The correction \(\rho_\varepsilon=\operatorname{div}(\varphi_\varepsilon M_1)\) is supported away from the boundary inside that collar. Its integral against any translation or infinitesimal rotation vanishes **in that collar** by symmetry and \(M_1 n=0\) on its boundary face. Lemmas A.4–A.5 therefore supply \(M_2\) separately in each fixed collar, with \(\operatorname{div}M_2=\rho_\varepsilon\) and \(\|M_2\|_\infty=O(\sqrt\varepsilon)\). Sum the disjoint corrections. With \(T=v_0\otimes v_0\), use
\[
 R_0=(1-\varphi_\varepsilon)(T-|v_0|^2 I)
      +\varphi_\varepsilon(T-M_1)+M_2 .
\]
This gives \(R_0=0\) on each boundary and \(\operatorname{div}R_0=\operatorname{div}(T+P_{E,0}I)\). These signs correct the two collar terms in the displayed initialization of §9 of v1, as direct substitution shows. The first term retains the usual semidefinite structure orthogonal to \(v_0\) even where \(1-\varphi_\varepsilon\) is large. The remaining collar error \(\varphi_\varepsilon(T-M_1)+M_2\) is uniformly small relative to \(|v_0|^2\) on the fixed collars, since \(T-M_1\) vanishes at their boundary faces and \(v_0\) is bounded away from zero there. This is the additional small correction treated in §9. Subsequent perturbations have support at positive distance from the entire boundary, use local cubes and the same interior estimates. A finite number of disjoint collars changes only the constants. The core chamber needs just one collar. The bounded-domain iteration is an analytical input from the cited preprint, whose §9 proof is a sketch. The argument here extends its boundary initialization, support and compatibility to the two-boundary chambers. [Bounded-domain proof and support estimates](https://arxiv.org/html/2501.13632v1#S9)

Glue the three continuous fields. For any fixed \(\mu_0>0\) set
\[
 p=\frac{C-P_E-|B|^2/2}{\mu_0}.
\]
One common \(C>\sup_{\overline\Omega}(P_E+|B|^2/2)\) makes the gas pressure positive. The physical stress is
\(\mu_0\sigma=(C-P_E)I-B\otimes B\). On each seam both \(B\) and \(p\) agree across the interface, the normal field vanishes, and \(\sigma n=(C/\mu_0)n\). No sheet force, impressed current or membrane is inserted. To justify distributional gluing even at Hölder regularity, cut each volume test off across a smooth collar of thickness \(h\). The normal taper-gradient term tends to the classical continuous traction integrated on the interface by tubular coordinates and uniform continuity. Opposite normals cancel. The same argument applies to the normal magnetic flux. Thus the field and full stress are divergence free distributionally on the whole vessel.

In each chamber \(X_t=\Phi X^0_t\Phi^{-1}\) is a selected integral flow of \(B\), with physical time. This follows directly from the approximants. Their conjugated flows converge uniformly on compact time intervals, and \(B_q\to B\) uniformly, so the time-integral ODE passes to the limit. These flows agree on their common boundary because \(\Phi=\mathrm{id}\) there and \(v_0=H\). They assemble to one continuous global flow. In the middle shell it carries the original nested auxiliary leaves to topological tori. The section and full-turn winding classes survive because each approximating map is homotopic to the identity and the uniform limit induces the same map on homology. The two end tori stay smooth and have the exact original Ampère integrals and rotational transforms, so the embedded C1 certificate transfers. The intermediate leaves need not be smooth or be pressure surfaces. The construction needs only the selected flow. No uniqueness assertion for individual ODE trajectories of a Hölder vector field is used. [Precise flow quantifiers and boundary identity](https://arxiv.org/html/2501.13632v1#S9) · [Embedded C1 definition](../../PlasmaLean/Theory/Contract/EmbeddedSurfaces.lean)

## Pressure variation and the magnetic-energy price

On each original mark and the wall, \(p=(C-|H|^2/2)/\mu_0\). The Neumann harmonic guide fills its enclosed solid torus, is tangent to the enclosing surface, and has positive strength there. Write \(V\) for the enclosed volume, \(M,m\) for the maximum and minimum squared boundary strength and \(P=\int_{\partial\Omega}((x-o)\cdot n)_+\,dA\). The vacuum affine virial test and subharmonic maximum principle give \(2VM\le (M-m)P\). Hence the trace pressure oscillation is \((M-m)/(2\mu_0)\ge VM/(\mu_0P)>0\). By continuity there is pressure variation in the open chamber as well. A classical force solution would have \(B\cdot\nabla p=0\), implying a constant continuous pressure on a dense original magnetic line and hence on its entire marked torus. The nonconstant trace therefore precludes regularization in a neighborhood of either mark while preserving these traces and this boundary load. In particular the rough solution does not derive from summing the smooth central jets of N-251. [Closed-surface vacuum strength inequality](../../PlasmaLean/Theory/Equilibrium/ClosedSurfaceStrength.lean)

Affine tests against \(x_j e_i\) give, in **each** chamber,
\[
 \int B_i B_j=-\delta_{ij}\int P_E,\qquad
 \int B_z^2=\tfrac13\int|B|^2 .
\]
The Euler traction on all chamber faces is zero, so there are no boundary terms. Write \(h=\|H\|_2,\ b=\|B\|_2,\ \eta=\|H_z\|_2/h\) on the full device and
\[
 g=\sqrt{2/3}\sqrt{1-\eta^2}+\eta/\sqrt3 .
\]
Horizontal and vertical Cauchy–Schwarz give \(\int H\cdot B\le gbh\). Completing a square yields \(\|B-H\|_2^2\ge(1-g^2)h^2\). For the original weak-shaping family \(\eta=o(1)\) because the normalized guide tends uniformly to the horizontal toroidal unit vector. The relative \(L^2\) discrepancy is therefore at least \(1/\sqrt3-o(1)\) even without a flux constraint.

With the flux choice above, each volume-preserving diffeomorphism supported away from the chamber boundary preserves the relative cohomology class of the closed magnetic flux form by isotopy. Equivalently, move a meridional cut by the inverse diffeomorphism; Stokes' theorem and tangency preserve its flux. Uniform field convergence preserves the integral on the fixed smooth cut. Thus the full cut flux agrees with that of \(H\). Orthogonality to the Neumann harmonic representative gives \(\int (B-H)\cdot H=0\). Then \(h^2\le gbh\), and the excess magnetic energy obeys
\[
 \frac{\int|B|^2-\int|H|^2}{2\mu_0}
 =\frac{\|B-H\|_2^2}{2\mu_0}
 \ \ge\ (g^{-2}-1)\,\frac{\int|H|^2}{2\mu_0}.
\]
The factor tends to \(1/2\). The Hölder theorem permits small negative-Sobolev error from the initial test field; such a norm does not control this stored energy. No microscopic current-density bound follows, and neither the ideal C3 second variation, the strong C4 force equation nor the thermal C2/C5 history has been constructed for this field. The constant pressure offset is a freely chosen physical wall load, not prescribed operating pressure or thermal supply. [Hodge and wall tests](../../PlasmaLean/Theory/Equilibrium/WallVirial.lean) · [Formal transfer and energy theorems](../../PlasmaLean/Design/MarkedPressureCollar.lean)
