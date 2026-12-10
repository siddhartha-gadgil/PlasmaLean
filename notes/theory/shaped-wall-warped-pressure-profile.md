# Which pressure profiles fit the warped Solov’ev tori?

| Field | Value |
|---|---|
| ID | N-301 |
| Kind | Classification of local scalar equilibria, a pressure-profile obstruction and an exact nonlinear example |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-250 for the surface Hodge equations, N-299 for the optional launch pressures, N-300 for the warped quadratic flux and circular pressure obstruction |
| Status | The manuscript reduces unrestricted smooth fields to the normal force law on complete regular pressure tori. Lean checks the finite angular classification, reverse implication, zero-flux case, slope propagation, separated force identity and numerical field/current bounds. The ODE construction and the geometry of the current measurement are manuscript arguments. |
| Last updated | 11 December 2026 |

The warped flux surfaces in N-300 admit **exactly affine nonconstant pressure in their native label \(G\)**, with strictly negative slope. An arbitrary smooth field cannot support a hot plateau and a cold plateau connected by a smooth taper made from these same leaves. An exact affine drop across warped radii \(0.70\ell\) to \(0.75\ell\) with the N-299 pressure contrast already requires over **3.06 T of poloidal field** at the outer equator and over **10 MA times \(\ell/(1\,\mathrm m)\)** of enclosed toroidal current at the inner edge. A broader separable class admits an exact exponential pressure law after a change of the *shape* of the leaves. [Original warped comparator](shaped-wall-concentric-pressure-band.md) · [Checked algebra and pressure restrictions](../../PlasmaLean/Design/WarpedPressureProfile.lean)

## Why axisymmetry follows on an active pressure band

Use physical cylindrical coordinates \(R,\phi,Z\), \(R>0\), positive permeability \(\mu\), and static scalar force balance \((\nabla\times B)\times B=\mu\nabla p\), \(\nabla\cdot B=0\). Consider an open band of **whole** regular nested tori of revolution \(G=g\), with connected regular meridional sections. The outer vessel need not have any continuous symmetry. Prescribe \(p=P(G)\), with \(P\) continuously differentiable. On each open interval where \(P'\ne0\), both \(B\) and its curl are tangent. The form \(\alpha=B^\flat|_{G=g}\) is closed and its weighted surface divergence vanishes with weight \(1/|\nabla G|\). This follows by writing the ambient volume element as \(dA\,dg/|\nabla G|\) and using tangency on the whole band. Rotation preserves the metric and this weight and acts trivially on both periods. The rotated form differs by an exact form \(dh\); testing the difference of the weighted divergence equations against \(h\) gives \(\int |dh|^2dA/|\nabla G|=0\). Hence \(B\) is axisymmetric on that band. This is also the regular-pressure symmetry theorem applied on an interior shell bounded by two regular leaves. [Cardona, Duignan and Perrella, Proposition 3.3(i) and Lemma 3.6](https://arxiv.org/html/2312.14368v2) · [N-250 weighted surface equations](shaped-wall-pressure-leaf-hodge.md)

Write \(I=RB_\phi\). Closedness on each axisymmetric leaf makes \(I=I(g)\). The meridional component tangent to that leaf is a multiple of \(\nabla G\times e_\phi/R\); solenoidality makes the multiplier constant along its meridional loop. Thus on each active band
\[
 B=\frac{\lambda(g)\,\nabla G\times e_\phi+I(g)e_\phi}{R},\qquad
 \psi=f(G),\quad f'=\lambda .
\]
These formulas include the possibility that \(\lambda\) vanishes. From the actual cylindrical curl one obtains the **undivided** normal equation, with all primes taken in \(g\):
\[
 \lambda\lambda'|\nabla G|^2+\lambda^2\Delta^*G+I I'+\mu R^2P'=0,\qquad
 \Delta^*=\partial_{RR}-R^{-1}\partial_R+\partial_{ZZ}. \tag{1}
\]
Indeed the meridional Lorentz force is \(-[(\Delta^*\psi)\nabla\psi+I\nabla I]/R^2\); its azimuthal component vanishes since both gradients are parallel to \(\nabla G\). No division by \(\lambda\), \(I\), or \(P'\) occurs in (1). For an ansatz already of the displayed form, (1) remains valid on pressure plateaus.

## Elliptic warped leaves force affine pressure

N-300 corresponds to \(A=b=1,\ Z_0=0\) in the following family:
\[
 u=\frac{R^2-R_0^2}{2R_0},\qquad
 G=\tfrac12[A u^2+b(Z-Z_0)^2],\qquad R_0,A,b>0 .
\]
Take \(0<g<A R_0^2/8\) to keep the whole ellipse in \(R>0\). Direct differentiation gives
\[
 R^2=R_0^2+2R_0u,\quad \Delta^*G=A R^2/R_0^2+b,\quad
 |\nabla G|^2=2bg+(A^2-Ab)u^2+2A^2u^3/R_0 .
\]
On a fixed leaf equation (1) is a cubic polynomial in \(u\) on an interval with nonempty interior. Its cubic term forces \(\lambda\lambda'=0\). Its linear and constant terms then give
\[
 \mu R_0^2 P'=-A\lambda^2,\qquad I I'=-b\lambda^2 . \tag{2}
\]
Five evaluations at \(0,\pm s,\pm s/2\) suffice; choose \(0<s<\sqrt{2g/A}\). Conversely (2) and \(\lambda\lambda'=0\) solve the full angular equation identically. On an active interval \(\lambda\ne0\), so for some \(\lambda_0\ne0\)
\[
 \psi=\psi_*+\lambda_0(g-g_*),\quad
 P=P_*-\frac{A\lambda_0^2}{\mu R_0^2}(g-g_*),\quad
 I^2=I_*^2-2b\lambda_0^2(g-g_*) .
\]
A smooth sign for \(I\) exists on any band where the right side is positive. At an interior zero of a differentiable real \(I\), \(II'=0\), which is incompatible with the active branch.

On a **connected** label interval every nonzero value of \(P'\) is locally constant. By continuity its nonzero level set is then both open and closed, so any active interval extends throughout the label interval. Consequently \(P\) is constant everywhere or is affine with precisely the slopes above everywhere. A single point with \(P'=0\) suffices to exclude any pressure change elsewhere on this band. On a wholly flat pressure region with an unrestricted field, force balance only gives \((\nabla\times B)\times B=0\); surface tangency and axisymmetry no longer follow from the pressure. If the displayed flux ansatz is imposed even there, (2) gives \(\lambda=0\) and \(I^2\) constant, including the zero field. More directly, a purely azimuthal ansatz on a regular leaf would require \(II'+\mu R^2P'=0\) at different \(R\), hence \(P'=0\).

Changing to a smooth invertible coordinate \(\widetilde G=h(G)\) rewrites the classified profile as \(P_0-c\,h^{-1}(\widetilde G)\). A relabeling changes its formula without changing the physical pressure, its plateaus or the equilibrium obstruction. A pressure jump or derivative discontinuity has different smoothness and requires its own stress and current matching.

## What one affine pressure drop costs

The physical equatorial poloidal field at \(Z=Z_0\) satisfies
\[
 |B_{\rm pol}|^2=2Ag\,\lambda_0^2/R_0^2
          =2\mu g\,\Delta p/(g_b-g_a),\qquad
 \Delta p=P(g_a)-P(g_b)>0.
\]
The toroidal guide gives zero circulation on a fixed-\(\phi\) poloidal loop. Stokes' theorem applied to the known meridional trace gives the magnitude of the enclosed **net** toroidal current:
\[
 \mu |I_{\rm tor}(g)|
 =|\lambda_0|\int_{\{Au^2+b(Z-Z_0)^2\le2g\}}
       \frac1{R_0}\left(A+\frac{b}{1+2u/R_0}\right)\,du\,dZ
 \ge \frac{|\lambda_0|(A+b)}{R_0}\frac{2\pi g}{\sqrt{Ab}} .
\]
Here the intermediate disk integral is \(\int(\Delta^*G)/R\,dR\,dZ\) in physical meridional coordinates. One can use the explicit polynomial trial flux on the disk to evaluate the **boundary** circulation, regardless of the actual field inside that loop. The bound pairs \(u,-u\) and uses \((1+v)^{-1}+(1-v)^{-1}\ge2\) for \(|v|<1\).

At \(A=b=1\), set \(2g_a=(0.70\ell)^2,\ 2g_b=(0.75\ell)^2\). With \(\Delta p=480652.9898795646732\) Pa and \(1.2566\times10^{-6}\le\mu_0\le1.2567\times10^{-6}\) SI, these give the numbers above. The limits at the two transition leaves are obtained from the interior active solution. An exterior return current cannot change the circulation measured on the inner loop. This calculation grants the affine pressure drop as a local replacement; it does not solve the failed plateau matching. C1 bounds the signed-current magnitude on its own declared confining loops, so this current alone gives no exclusion on separately specified smaller tori. [N-299 launch pressure](shaped-wall-dilute-launch-pressure.md) · [C1 circulation convention](../formalization/00-model-contracts.md) · [CODATA SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## A larger separable class and an exact nonlinear pressure solution

Consider \(G=V(u)+b(Z-Z_0)^2/2,\ b>0\), with \(V(0)=V'(0)=0,\ V''(0)>0\). Use regular closed levels around this minimum for which the projected \(u\)-intervals are nested, with no extra wells or contact with \(R=0\). Define the two functions of \(u\) alone
\[
 E_0=(1+2u/R_0)V'^2-2bV,\qquad D=(1+2u/R_0)V''+b .
\]
Then \(|\nabla G|^2=E_0+2bg,\ \Delta^*G=D\). If \(P'\ne0\), (1) forces \(\lambda\ne0\). Dividing by \(\lambda^2\) gives the necessary shape condition
\[
 D=aE_0+b_0+b_1 R^2. \tag{3}
\]
If \(E_0\) is not affine in \(R^2\) on a leaf's projected interval, the three coefficients are unique. They agree across nested active leaves by restricting to the smaller interval, so are constants on a connected active band. Equation (1) then requires
\[
 \lambda=\lambda_* e^{-a(g-g_*)},\qquad
 \mu P'=-b_1\lambda^2,\qquad II'=(2abg-b_0)\lambda^2. \tag{4}
\]
Conversely (3) and (4) suffice. In particular a finite endpoint of an active band has a nonzero limiting \(P'\). It cannot border a smooth pressure plateau in this separable class either.

The exceptional case \(E_0\) affine on an entire projected interval cannot conceal new active solutions. At the minimum \(E_0(0)=E_0'(0)=0\) and \((R^2)'=2R_0\ne0\), hence \(E_0=0\) there. In the physical \(R\)-coordinate this reads \(V_R^2=2bV\), whose nondegenerate minimum gives \(V=b(R-R_0)^2/2\) on the two sides by separation. On a single-well interval this formula continues until its endpoints: away from the minimum \(V>0\) and \(V_R\ne0\). Then \(D=b+bR_0/R\) is not affine in \(R^2\), contradicting (3). Ordinary concentric circular tori thus reappear as the exceptional geometry in the test. If \(V\) is a polynomial of degree \(d\ge3\), \(E_0\) has degree \(2d-1\) and \(D\) degree \(d-1\). On any nonempty open interval (3) first forces \(a=0\), then contradicts \(d-1\ge2\).

Equation (3) also gives a constructive ODE. In dimensionless units take \(R_0=b=a=b_0=b_1=1\) and solve
\[
 (1+2u)V''+1=(1+2u)V'^2-2V+1+(1+2u),\qquad V(0)=V'(0)=0 .
\]
The analytic initial-value theorem gives a unique local analytic shape on both sides of zero. Here \(V''(0)=1\), so sufficiently small levels are compact toroidal leaves, and substitution gives \(V(u)=u^2/2+u^5/10+O(u^6)\). One exact choice of profiles on those leaves is
\[
 \psi=\psi_0+\lambda_0(1-e^{-g}),\qquad
 p=p_0+\frac{\lambda_0^2}{2\mu}(e^{-2g}-1),\qquad
 I^2=I_0^2-2\lambda_0^2 g e^{-2g}.
\]
Choose \(\lambda_0\ne0,\ p_0>0,\ I_0^2>0\) and a sufficiently small band for positive pressure and a smooth positive or negative \(I\). Differentiation gives (4), so the resulting physical Euclidean field solves the full static equations exactly there. This prescription modifies the cross-sections and gives a genuinely nonlinear pressure law in the separable coordinate with fixed vertical quadratic coefficient. It supplies neither an original N-220 marked trace nor a whole-vessel vacuum matching or a kinetic operating state. More general, nonseparable geometry can support plateaus, as the compact magnetic shell in N-294 demonstrates. [Compact positive-pressure example and its matching limits](shaped-wall-axisymmetric-core-matching.md)
