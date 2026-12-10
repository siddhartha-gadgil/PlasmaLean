# A smooth pressure pedestal with a five-tesla axis and a current-free cold collar

| Field | Value |
|---|---|
| ID | N-305 |
| Kind | Interior Euclidean equilibrium, elliptic continuation and current estimates |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-220 for the shaped vessel, N-265 for its round inner enclosure, N-294 for exterior matching, N-299 for the two launch pressures, N-300 and N-301 for prescribed-leaf obstructions |
| Status | The elliptic existence proof, flux topology, physical circulation and exterior matching are manuscript arguments. Lean checks the seed equation, angular kernel identity, profile derivative, equivalence of the two equations, noncircularity test, axis calibration, field ceiling and compatibility of the current and curvature scales. |
| Last updated | 11 December 2026 |

Inside the N-220 vessel, the entire round tube of minor radius \(0.90\ell\) admits a smooth static scalar-pressure equilibrium. Its pressure is exactly **480,652.9902 Pa** throughout \(r\le0.70\), and **0.0003204353268 Pa** throughout \(0.75\le r\le0.90\). The field is nowhere zero, is exactly **5 T on its magnetic axis**, and has magnitude below **5.12 T** everywhere in this tube. The cold gas carries zero electric current on an open collar. All regular levels between the axis and the comparison boundary are magnetic tori. These conclusions hold for sufficiently small positive toroidal curvature, with freely chosen flux surfaces in the transition. Choosing a larger interior tube gives the same result on over 99.86% of the vessel volume. The remaining gap to the actual wall requires a separate matching construction. [N-299 pressure readings](shaped-wall-dilute-launch-pressure.md) · [N-265 vessel enclosure](shaped-wall-electrostatic-sheath.md) · [Verified Lean statements](../../PlasmaLean/Design/DirichletPressurePedestal.lean)

## A choice of profiles that cancels the large pressure derivative

Set \(R=R_0+\ell x,\ Z=\ell y,\ h=R/R_0=1+\kappa x,\ \kappa=\ell/R_0=1/N\), and \(r=(x^2+y^2)^{1/2}\). The disk \(D=\{r<a\}\), \(a=0.90\), generates a solid torus about the laboratory rotation axis. The original N-220 wall encloses the round tube \(r\le0.99966\) in the stated weak-shaping regime. Fix the positive SI permeability \(\mu=\mu_0\), the two pressures \(p_h,p_c\) above, and \(\Delta p=p_h-p_c\).

Use the usual axisymmetric flux \(\psi=R_0\ell\Psi\), toroidal function \(I=R B_\phi=R_0 F(\Psi)\), and pressure \(P(\Psi)\). With \(\nabla\) and \(\Delta\) in \((x,y)\), the physical field and Grad–Shafranov equation are
\[
 B=\frac{\nabla\Psi\times e_\phi+F(\Psi)e_\phi}{h},\qquad
 \Delta\Psi-\frac{\kappa}{h}\Psi_x+FF'+\mu h^2 P'=0. \tag{1}
\]
The gradient in the numerator denotes its physical meridional components in the orthonormal \(e_R,e_Z\) basis. Equation (1) yields \(\nabla_{\rm phys}\cdot B=0\) and \((\nabla_{\rm phys}\times B)\times B=\mu\nabla_{\rm phys}p\), including at a flux critical point by continuity. This is the dimensional equation \(\Delta^*\psi+I I_\psi+\mu R^2p_\psi=0\) in the scaled coordinates. [Grad–Shafranov fixed-boundary formulation, §II](https://arxiv.org/pdf/1908.04449#page=2)

Choose a smooth nonnegative source \(S(r)\) equal to \(2\) for \(r\le0.50\) and zero for \(r\ge0.68\). Put
\[
 q(0)=0,\qquad q'(r)=\frac1r\int_0^r tS(t)\,dt,\qquad s(q(r))=S(r).
\]
Then \(q=r^2/2\) near zero, \(q'>0\) for \(r>0\), and \(\Delta q=s(q)\). The source \(s\) is smooth across the axis label and the cutoff, with constant and zero extensions there. Set \(U'=s,\ U(0)=0\). Take a smooth decreasing cutoff \(0\le W\le1\) equal to one below \(q(0.71)\) and zero above \(q(0.74)\). Such a cutoff may be chosen strictly decreasing on the open transition. The two free Grad–Shafranov functions, for a pitch scale \(k>0\) in teslas and additive constant \(C\) in teslas squared, are
\[
 \Psi=ku,\qquad P(ku)=p_c+\Delta p\,W(u),\qquad
 F(ku)^2=C-2k^2U(u)+2\mu[p_h-P(ku)]. \tag{2}
\]
Use the positive square root. The constants below give a strictly positive radicand on the required interval. Differentiating in \(\Psi\) gives \(FF'=-k s(u)-\mu P'\), so (1) reduces exactly to
\[
 \Delta u-\kappa h^{-1}u_x-s(u)+
      \delta(2x+\kappa x^2)W'(u)=0,\qquad
 \delta=\frac{\mu\Delta p\,\kappa}{k^2}. \tag{3}
\]
The full pressure difference survives at \(\kappa=0\). Only its residual curvature forcing in (3) needs to be small. Both terms in \(FF'\) have units of teslas. The auxiliary parameters \(\delta,\kappa\) are dimensionless.

## Existence on the specified disk

Solve (3) with \(u\) constant on \(\partial D\) and \(u(0)=0\). The boundary label is free because the boundary condition on the physical field is tangency. Treat \((\kappa,\delta)\) as independent near \((0,0)\), where \(u=q\). For \(0<\alpha<1\) write \(u=q+v+d\), \(v\in C^{2,\alpha}(\bar D)\) with zero Dirichlet trace, \(d\in\mathbb R\). The map given by the left side of (3) and \(v(0)+d\) is continuously differentiable into \(C^{0,\alpha}(\bar D)\times\mathbb R\). Its linearization in \((v,d)\) at the seed is
\[
 (v,d)\longmapsto
 \big(\Delta v-s'(q)(v+d),\,v(0)+d\big). \tag{4}
\]
The operator \((\Delta v,v(0)+d)\) is invertible by the Dirichlet Poisson theorem. Multiplication by the smooth \(s'(q)\) after the compact inclusion \(C^{2,\alpha}\hookrightarrow C^{0,\alpha}\), and the extra finite-rank term in \(d\), preserve Fredholm index zero. It suffices to show the kernel in (4) vanishes. [Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*, Chapter 6](https://doi.org/10.1007/978-3-642-61798-0)

Write \(z=v+d\). Its circular average solves the homogeneous radial equation with value zero at the axis. Because \(s'(q)=0\) near the axis, the regular radial solution there is constant, hence zero. ODE uniqueness continues it to the boundary. Every nonzero angular Fourier mode \(z_m\) has zero Dirichlet data at \(a\) because the boundary trace is constant. The positive function \(g=q'\) on \(0<r\le a\) is the \(m=1\) solution of the linearized radial equation, obtained by differentiating \(q''+q'/r=s(q)\). For \(w=z_m/g\) and \(|m|\ge1\),
\[
 (r g^2 w')'=(m^2-1)\frac{g^2}{r}w,\qquad w(a)=0.
\]
Multiply by \(\bar w\), integrate, and take the real part. The axis boundary term vanishes because \(g=r\) and the regular Fourier mode is a multiple of \(r^{|m|}\) where \(s'=0\). This gives
\[
 \int_0^a r g^2|w'|^2\,dr+
 (m^2-1)\int_0^a \frac{g^2}{r}|w|^2\,dr=0.
\]
Thus \(w=0\) also for \(|m|=1\), since \(w(a)=0\). All Fourier modes vanish, then \(d=v=0\) by the boundary condition. The inverse function theorem and elliptic regularity now give smooth solutions on the closed disk with
\[
 \|u-q\|_{C^{2,\alpha}}+|d|\le C_D(|\kappa|+|\delta|)
\]
for sufficiently small parameters. The constants depend on the chosen profiles and disk. Substitute the physical \(\delta=\mu\Delta p\,\kappa/k^2\) after this proof. There is no certified numerical curvature threshold for an already selected wall.

## The magnetic surfaces and field strength

The strict label gaps \(q(.71)-q(.70)>0\), \(q(.75)-q(.74)>0\) imply both prescribed pressure plateaus throughout the indicated physical regions. In \(r\ge.75\), also \(s=W'=0\), so \(F'=0\) and \(\Delta^*\psi=0\). The physical three-dimensional current there vanishes identically, even though the constant gas pressure is positive. In the interior plateau \(P'=0\), force balance permits a nonzero current parallel to the field. In the transition \(P'\ne0\) on regular leaves, so the field carries current with a component perpendicular to it.

These are macroscopic volumes in the original vessel. A full concentric tube of radius \(b\ell\) has exact volume \(2\pi^2R_0\ell^2 b^2\). Using the outer vessel bound \(r\le1.00034\), the guaranteed hot region occupies over \(48.9\%\) of the vessel, and the current-free cold gas already present inside this construction occupies over \(24.7\%\).

The proof of (4) applies unchanged to **any preselected** \(0.75<a<0.99966\), with its own continuation neighborhood. For example, taking \(a=0.99965\) gives a single smooth equilibrium on more than \(0.99965^2/1.00034^2>99.86\%\) of the vessel volume. Its current-free cold gas fills over \((0.99965^2-0.75^2)/1.00034^2>43.6\%\). The unfilled part can therefore be thin in the physical minor radius while still posing an exact boundary-matching problem.

In a small central disk \(q\) is strictly convex, and \(u\) has positive definite Hessian there. On its complement \(\partial_r q\) is bounded below, which persists for \(u\). These facts, the constant boundary value and compactness give a unique interior critical point, a nondegenerate minimum. Its small regular levels are circles. On any compact band without critical values the smooth flow of \(\nabla u/|\nabla u|^2\) carries these circles to the other levels. Thus every regular level generates one embedded magnetic torus. At the actual axis \(A=(x_A,y_A)\) set \(u_A=u(A),\,h_A=1+\kappa x_A\) and choose
\[
 C=25 h_A^2+2k^2 U(u_A).
\]
Equation (3) is independent of \(C\). Since \(P(ku_A)=p_h\) and \(\nabla u(A)=0\), this choice gives exactly \(5\) T on the axis. Throughout the solid torus,
\[
 h^2|B|^2=25h_A^2+2\mu[p_h-P(ku)]
       +k^2\{|\nabla u|^2-2[U(u)-U(u_A)]\}. \tag{5}
\]
The brace is uniformly bounded as \(\kappa,\delta\to0\). In particular \(F^2>24\ {\rm T}^2\) for sufficiently small \(k,\kappa,\delta\), so the toroidal field never vanishes. By decreasing \(k,\kappa,\delta\), the replacement of \(25h_A^2\) by 25 and the brace correction in (5) together cost at most \(0.001\ {\rm T}^2\), with \(h\ge0.99999\). Using \(\mu\le1.2567\,10^{-6}\) SI and \(\Delta p<480653\) Pa gives \(|B|<5.12\) T. This strict bound includes the full poloidal component. [NIST CODATA constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

The pressure taper follows the relaxed flux surfaces. For example in the cold collar, if \(u\) were circular radial on an open annulus, the homogeneous equation at the top of each circle would give \(u''+u'/r=0\). The same equation at the outboard point would then give \(\kappa u'=0\), contradicting the positive radial flux slope. This excludes circular dependence throughout the collar. N-300 excludes an active circular pressure taper and N-301 excludes the earlier separable warped taper ending on smooth plateaus. The current construction prescribes the two plateau values and their comparison regions and solves for the intermediate profile in physical space. [Circular pressure test](shaped-wall-concentric-pressure-band.md) · [Warped pressure-profile classification](shaped-wall-warped-pressure-profile.md)

## Current, rotational transform and the remaining exterior

Orient the meridian \(\Gamma\) by the poloidal field. Every regular meridian of a flux torus carries a strictly positive circulation, hence a strictly positive magnitude of enclosed toroidal current:
\[
 \mu |I_{\rm tor}(\Gamma)|=k\ell\oint_\Gamma \frac{|\nabla u|}{h}\,ds .
\]
Here \(ds\) is dimensionless meridional arclength. The integral equals \(\int_{\mathrm{int}\,\Gamma}\mathrm{div}(\nabla u/h)\,dx\,dy\). The uniform \(C^2\) bound, \(h>0.99999\) and disk area give \(\mu |I_{\rm tor}|\le C_I k\ell\) uniformly over all these tori, including arbitrarily close to the axis. Its sign cannot vanish on a regular enclosing leaf. Total toroidal current measures the meridional circulation. The compensating change of toroidal guide across the pressure transition also requires poloidal current, which this circulation bound does not control.

The actual current density stays bounded as \(k\to0\) at fixed \(\ell\) in this ordering. Directly from Ampère's law,
\[
 |J_\phi|=\frac{k|\Delta u-\kappa u_x/h|}{\mu\ell h},
 \qquad
 |J_{\rm pol}|=\frac{|k^2s(u)+\mu\Delta p\,W'(u)|\,|\nabla u|}{\mu\ell h F}.
\]
The first term is \(O(k/(\mu\ell))\). The second retains a finite pressure-gradient contribution of order \(\Delta p/(\ell F)\), with constants set by the chosen taper. Small net toroidal current does not eliminate this transverse pressure-supporting current.

On each regular meridian the positive azimuthal advance per one poloidal turn and the full-device transform in the ordinary circular marking are
\[
 \Delta\phi=\frac{\kappa}{k}\oint_\Gamma\frac{F(ku)}{h|\nabla u|}\,ds,\qquad
 \iota=\frac{2\pi}{\Delta\phi}.
\]
Indeed \(d\phi/ds=(\ell/R)B_\phi/|B_p|\). On fixed compact radial bands away from the axis and the boundary, the regular level lengths stay bounded and the right-hand integral has positive upper and lower bounds independent of small \(k,\kappa,\delta\). Consequently \(\iota\) is of order \(k/\kappa\) there. The angular speed varies along the section, but the one-dimensional travel-time coordinate conjugates it to a uniform rotation. Two independent radial bands give nested surfaces above any finite positive lower winding target, for suitable parameters.

At fixed physical \(\ell>0\) and any strictly positive current allowance, choose \(k\) small enough for (5) and the current allowance, then choose \(\kappa\) small enough for (3) and the desired lower winding target. Equivalently one may take \(k=B_*\kappa^{1/3}\) with fixed \(B_*>0\) at fixed \(\ell\), and then decrease \(\kappa\) along the N-220 family. This is an existence statement at large aspect ratio. It does not prescribe the two original Diophantine numbers or their magnetic field, prove stability, or cover exact zero enclosed current. If \(\ell\) varies, both \(k\ell\) and \(\mu\Delta p\,\kappa/k^2\) must be tracked. [Original winding targets](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Contract current convention](../formalization/00-model-contracts.md)

The comparison boundary \(r=.90\) lies strictly inside the original nonaxisymmetric wall. Continuation of its nonzero collar through a connected current-free gap all the way to the prescribed wall with smooth matching would force rotation symmetry there by harmonic unique continuation. The N-294 wall calculation excludes that possibility in its stated weak-shaping regime. A different outer current system, a different interface geometry, or an independently supported interior material wall requires additional physical data and a separate matching argument. The equilibrium here changes the original vacuum launch field and supplies no kinetic realization of its pressure. [N-294 exterior obstruction](shaped-wall-axisymmetric-core-matching.md)
