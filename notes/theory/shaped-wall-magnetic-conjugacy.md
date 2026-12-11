# Which magnetic conjugacies preserve force balance in the shaped cavity?

| Field | Value |
|---|---|
| ID | N-431 |
| Kind | Exact inverse test for a deformed flux annulus, two geometric obstructions, and a current-layer comparator |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220 Fourier wall and two magnetic marks, N-254 marked seed tests, N-294 axisymmetric continuation, N-295 surface current, N-300/N-301 radial pressure classifications, N-333 kinetic pedestal |
| Requires | Ordinary Euclidean scalar static MHD, positive permeability, smooth maps and fields, and the explicitly identified open magnetic core or deformed annulus in each result |
| Produces | A necessary and sufficient surface test for pressure and field-strength relabeling; rejection of radial transfers of toroidal flow to the actual weak wall and of affine–conformal transfers of both Landreman seeds to a current-free core; an exact screened pressure drop in a periodic cylinder |
| Status | The Euclidean pullback, Fourier asymptotics, family 2 section identification and kinetic interpretation are manuscript proofs. Lean checks the leaf reconstruction algebra, convergence of the rank obstruction, the metric twist and continuation identities, the actual family 1 section derivative, the cylindrical pressure integral and its 84 kPa bound. |
| Last updated | 11 December 2026 |

Transporting magnetic flux through a change of shape preserves solenoidality. The **Euclidean** force equation imposes a further condition that can be tested on each proposed surface. For the actual N-220 wall, this test rejects a radial interpolation from a circular core even if both the field magnitude and pressure can vary with poloidal angle. Separately, neither of Landreman's two explicit fields can be turned into a current-free protected core by any fixed affine stretch, conformal postcomposition and smooth nonvanishing change of field strength. A straight periodic cylinder admits a smooth annular current that lowers pressure and leaves both adjoining regions exactly vacuum magnetically. The same cylindrical comparison exposes the obstruction to interpreting it as a single global conjugacy of a uniform guide. [Physical shaped wall](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Hodge equations on pressure leaves](shaped-wall-pressure-leaf-hodge.md) · [Geometric force balance in a changed metric](https://arxiv.org/abs/2009.08860)

## An inverse test on an arbitrary deformed annulus

Let a reference annulus have smooth regular torus label \(s\), solenoidal nonzero field \(X\) with \(X(s)=0\), and volume form \(dV\). Let \(\Phi\) be an orientation-preserving diffeomorphism into Euclidean physical space. Define its volume Jacobian \(J\) by \(\Phi^*dV_{\rm phys}=J\,dV\), its metric \(g=\Phi^*g_{\rm Eucl}\), and the one-form \(\beta=g(X,\cdot)/J\). Consider all fields and pressures of the form
\[
 B(\Phi x)=\frac{a(s)}{J(x)}D\Phi_x X(x),\qquad p(\Phi x)=P(s),
 \quad a\ne0 .
\]
Their magnetic flux two-form pulls back to \(a(s)\iota_XdV\), which is closed. Their physical magnetic one-form pulls back to \(a(s)\beta\). In fact if a general scalar multiple of \(D\Phi X\) is solenoidal, its scalar multiplied by \(J\) is a first integral of \(X\). On a band with a dense orbit in each torus this scalar is necessarily a leaf function. Closed field lines can have additional first integrals.

The force equation in one-form notation is \(\iota_BdB^\flat=\mu_0\,dp\). After pullback its left side is
\[
 \frac{a^2}{J}\iota_Xd\beta-\frac{aa'}{J}\beta(X)\,ds .
\]
First, \(\iota_Xd\beta\) must vanish on every tangent vector to the leaf. Write \(\iota_Xd\beta=F\,ds\) if it does. Put \(T=F/J\) and \(L=\beta(X)/J=|D\Phi X|^2/J^2\). The precise remaining test is the existence of smooth leaf functions \(U,V\) with
\[
                      T(x)=U(s)+V(s)L(x).
\]
It is **necessary and sufficient** on an interval of regular labels. Necessity gives \(V=a'/a\) and \(U=\mu_0 P'/a^2\). Conversely choose \(a=a_0\exp(\int V\,ds)\) with \(a_0\ne0\) and \(P=P_0+\mu_0^{-1}\int a^2 U\,ds\). Two points on a leaf with distinct \(L\) determine both coefficients. A third point at which the three columns \(1,L,T\) have nonzero determinant excludes that geometry. At a leaf where \(L\) is constant, \(T\) must be constant too; the two coefficients still have to extend smoothly across that leaf. A pressure plateau requires \(U=0\). A current-free core additionally requires the full two-form \(d(a\beta)=0\). A nonzero curl parallel to \(B\) is compatible with constant pressure but has to be physically carried. This test concerns pointwise Euclidean force, including the part that a flux-surface average omits. [Hidden-symmetry Grad–Shafranov equation](https://arxiv.org/abs/2005.13664) · [Compiled inverse and rank tests](../../PlasmaLean/Design/MagneticConjugacy.lean)

## Radially interpolating the material graph fails at first order

Use N-220 minor-length units, reference radius \(r\), poloidal angle \(\theta\) and centerline arclength \(s\) of period \(2\pi N\). The material corrugation repeats every \(2\pi\) in \(s\), and \(N^{-1}=O(\epsilon^2)\) for the fixed weak template. Fix \(0<r_0<1\). To join a round core to the actual material, change the cross-sectional radius to
\[
 \rho=r+\epsilon u(r)h(\theta,s)+O(\epsilon^2),\qquad
 u(r_0)=0,\quad u(1)=1 ,
\]
keeping the two angles fixed. Here \(h\) is the actual first-order physical wall graph. The remainder can include the true second-order wall and is bounded in \(C^3\) after division by \(\epsilon^2\). The interpolation \(u\) is fixed and smooth; let \(\rho_r>0\). Test a nonvanishing field everywhere along the transported original toroidal circles, \(B=B^s\,\partial_s\). This includes a circular vacuum guide and any linewise amplitude retuning. Allow arbitrary smooth scalar pressure and currents solving the classical static equations on the annulus. No analytic continuation from the core and no prescribed pressure function of \(r\) enter the test.

Write \(H=1+\rho\cos\theta/N\). The Euclidean line element in the changed chart is \(d\rho^2+\rho^2d\theta^2+H^2ds^2\), and its volume element is \(rj\,dr\,d\theta\,ds\) with \(j=\rho\rho_r H/r\). Solenoidality gives \(B^s=b(r,\theta)/j\), since \(\partial_s(jB^s)=0\). Force balance along \(B\) similarly gives \(p=P(r,\theta)\). Define \(\beta_s=(H^2+\rho_s^2)/j,\ \beta_\theta=\rho_s\rho_\theta/j\). The \(\theta\) component alone requires that, as functions of the entire longitudinal variable at fixed \((r,\theta)\),
\[
 D=\partial_s\beta_\theta-\partial_\theta\beta_s
   =(\partial_\theta\log|b|)\,\beta_s
      +\frac{\mu_0 \partial_\theta P}{b^2}\,j .                  \tag{1}
\]
The two coefficients on the right can be arbitrarily large. Equation (1) still forces the rank of \(\beta_s,j,D\) to be at most two under any three linear tests in \(s\).

Put \(A=u/r+u'\). At a fixed positive \(r\), uniformly with the derivatives needed in (1),
\[
 j=1+\epsilon Ah+O(\epsilon^2),\qquad
 \beta_s=1-\epsilon Ah+O(\epsilon^2),\qquad
 \beta_\theta=O(\epsilon^2),\qquad D=\epsilon A h_\theta+O(\epsilon^2).
\]
The actual wall has a nonzero longitudinal Fourier coefficient \(H_n(\theta)=c e^{im\theta}\), \(m\ne0\): each N-220 first-order frequency has only its one poloidal harmonic, with \(m=1\) or \(2\) up to the Fourier convention. The first-order wall has zero longitudinal mean. Fix one such frequency and use its coefficient in the convention giving \(H_n\). Apply the three linear functionals given by the mean, the real part of the \(n\)-coefficient divided by \(H_n\), and its imaginary part. Divide the last two rows by \(\epsilon\). With columns \(\beta_s,j,D\) the matrix tends to
\[
 \begin{pmatrix}
 1&1&0\\ -A&A&0\\ 0&0&mA
 \end{pmatrix},\qquad \det=2mA^2.
\]
The quadrature component comes from \(H_n'=imH_n\). Since \(\int_{r_0}^1rA(r)\,dr=[ru]_{r_0}^1=1\), there is an interior radius with \(A\ne0\). At that radius and any fixed \(\theta\), the determinant is nonzero for all sufficiently small positive \(\epsilon\). This contradicts (1) for **every** proposed \(b(r,\theta),P(r,\theta)\), even profiles changing with \(\epsilon\). It excludes every fixed radial interpolation of this form on the actual weak-wall family regardless of machine dilation. It supplies no threshold uniform in arbitrary interpolation functions. A map mixing poloidal and longitudinal directions, or a solenoidal seed with transverse field, has different columns. N-300's result assumes round pressure leaves and allows arbitrary field; the present restriction is on the transported field direction and allows poloidally varying pressure. [Physical wall coefficient formula](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Pressure on round tori](shaped-wall-concentric-pressure-band.md) · [Warped pressure profiles](shaped-wall-warped-pressure-profile.md)

## An affine or conformal transfer of either Landreman seed has current on every open set

Let an analytic seed \(X\) be defined on a connected regular Euclidean domain. Apply an arbitrary invertible affine deformation with linear part \(L\), followed by an ambient conformal diffeomorphism, and multiply the pushed-forward field by an arbitrary nonzero smooth scalar. The pullback of its physical magnetic covector is \(f\alpha\), where \(G=L^\top L\), \(\alpha=(GX)\cdot dx\), and \(f\ne0\) absorbs both the multiplier and the square of the conformal length scale. Orientation reversal does not affect the vanishing test. A vacuum on any open subset would force
\[
             0=(f\alpha)\wedge d(f\alpha)=f^2\alpha\wedge d\alpha .
\]
The last three-form apart from \(f^2\) is analytic in the original seed coordinates. A nonzero value anywhere in their connected analytic domain excludes such a vacuum on every open subdomain, even when the actual multiplier is nonanalytic or the final map is defined only locally. The coefficient is the **local current-helicity density of the stretched covector**, not the global vector-potential magnetic helicity invariant. A general smooth deformation changes the metric \(G(x)\) and its derivatives; this affine–conformal argument gives no such obstruction for every diffeomorphism.

For both Landreman seeds take a symmetric pair indexed by \(\sigma=\pm1\) at \(y=z=0\), with
\[
 X_\sigma=(0,\sigma b,0),\qquad
 DX_\sigma=\begin{pmatrix}0&d&\sigma s\\ e&0&0\\-\sigma t&0&0\end{pmatrix},
 \qquad b,s,t>0 .
\]
The derivatives \(d,e\) can have either sign. With \(G\) symmetric positive definite, direct contraction gives the average of the coefficients of \(\alpha\wedge d\alpha\) at the two points,
\[
 b\{s(G_{xx}G_{yy}-G_{xy}^2)+t(G_{yy}G_{zz}-G_{yz}^2)\}>0 .
\]
Both minors are positive. The off-diagonal terms that are odd in \(\sigma\) cancel. In particular arbitrarily unequal axis stretches, shears, and rotations cannot make this average zero. Here are the points and signs from the actual fields.

* For family 1 write its ellipse semiaxes \(a,b_0>0\), \(S=x^2/a^2+y^2/b_0^2,\ F=\sqrt{1-(1-S)^2-4z^2}\). At \(x=\pm a\), \(S=F=1\). The field \(((2zx-aFy/b_0)/S,(2zy+b_0Fx/a)/S,1-S)\) gives \(b=b_0,\ s=2a,\ t=2/a\). These points lie in the connected analytic domain \(F>0\), even if a particular chosen pressure sublevel is smaller. The domain is the circle bundle in elliptical polar coordinates over \((1-S)^2+4z^2<1\), with \(S>0\).
* For the sheared family 2 take \(x=\pm x_0\), where \(x_0\sqrt{x_0^2+\epsilon}=S_0>0\), and \(k=\sqrt{x_0^2+\epsilon}\). At the positive point, with \(\xi=x\sqrt{x^2+\epsilon}-S_0\), the seed on the section has \(X_x=\sin(\lambda z)\cos\xi/(2k)\), \(X_z=-\cos(\lambda z)\sin\xi/\lambda\), with the local value of \(k\) at each \(x>0\). Thus \(b=1/(2k),\ s=\lambda/(2k),\ t=(2x_0^2+\epsilon)/(\lambda k)\). To check the other zero entries, \(P=\sqrt{(x+iy)^2((x-iy)^2+\epsilon)}\) has purely imaginary \(y\)-derivative at \(y=0,\ x>0\). At \(P=S_0,\ z=0\), the real part of \(e^{-i\lambda z}\sin(P-S_0)\) has zero \(y\)-derivative. The \(y\)-derivative of \(i(x+iy)e^{-i\lambda z}\cos(P-S_0)/(2P)\) is real. The exact half-turn symmetry gives the negative point. These points are on the magnetic axis in the connected regular analytic domain outside the removed vertical slit in the \(xy\)-plane.

The two-point test allows a change of magnetic magnitude and of Euclidean metric by an arbitrary affine map. A test based only on an unchanged Ampère circulation at a mark would not permit these operations. The nominal homogeneous radial charged core has zero conduction current. When the physical guide is stationary, \(E=0\) and there is no impressed core current or displacement current, Ampère's law requires \(\operatorname{curl}B=0\) there. Both transferred fields fail that necessary condition independently of how much current may be carried in their mantle. [Landreman's two exact fields](https://arxiv.org/html/2609.26742v2) · [Family 1 equations in Lean](../../PlasmaLean/Design/LandremanEquilibrium.lean) · [Sheared seed equations in Lean](../../PlasmaLean/Design/LandremanFamily2.lean) · [Existing marked circulation test](shaped-wall-axisymmetric-and-braided-seeds.md)

The same calculation also tests **arbitrary analytic field directions** in the actual vessel. Write \(B=b(x)Y(x)\) on a connected gas domain with an analytic, nonzero direction representative \(Y\) and a smooth, nonzero, possibly nonanalytic \(b\). This includes nonaffine analytic diffeomorphisms of analytic seeds followed by smooth amplitude changes. Then \(B\cdot\operatorname{curl}B=b^2Y\cdot\operatorname{curl}Y\). A vacuum on an open core forces \(Y\cdot\operatorname{curl}Y\) to vanish identically and hence **\(J\cdot B=0\) everywhere**. This allows a perpendicular current mantle. If the field trace is exactly the original \(H\) on a sufficiently weak N-220 marked torus, N-295 gives an additional consequence. A nonzero normal pressure gradient there would force a nonzero first Fourier coefficient of \(J\cdot B/|B|^2\) on its section. Therefore the normal pressure gradient vanishes on every such retained mark; the tangential gradient already vanishes by its dense magnetic flow. A pressure drop strictly between these critical tori is still possible in principle. Preserving only their rotation numbers does not fix the travel-time coefficient used by N-295. [Parallel-current measurement on the two marks](shaped-wall-resonant-pressure-current.md)

The supplied Issan–José–Landreman–Citrin–Tracey construction has \(B=\partial_\zeta x\) with all harmonics integer in \(\zeta\); every field line in the stated toroidal domain closes. A genuine diffeomorphism and nonzero smooth field multiplier preserve unparameterized closed orbits. Such an image cannot supply the actual dense original magnetic flow on either retained N-220 mark. Choosing a larger field-period number, prescribing a different pressure label, or appending the paper's matched exterior vacuum does not change the interior orbit type. A current layer that changes direction before reaching the marks is a different possibility. The sheared Landreman family needs the independent metric test above. More general nonaxisymmetric Grad equilibria have been constructed on other domains; no corresponding obstruction is asserted for all such equilibria. [Supplied Issan preprint v1](../../sources/Non-AxisymmetricMHD.pdf) · [Current preprint record](https://arxiv.org/abs/2611.07672) · [Gómez-Serrano, Liehr and Taylor](https://arxiv.org/abs/2609.24739)

## An exact positive comparison and its pressure budget

In a straight Euclidean cylinder periodic with length \(L_z\), let \(B_*>0\) and choose a smooth \(\kappa(r)\) supported in \(r_0<r<r_1\). On the longitudinal universal cover the volume-preserving map \((r,\theta,z)\mapsto(r,\theta+\kappa(r)z,z)\) sends \(B_*e_z\) to
\[
 B=B_*(e_z+r\kappa e_\theta),\qquad
 J=\frac{B_*}{\mu_0}(2\kappa+r\kappa')e_z .
\]
The field and current are well-defined on the periodic physical cylinder because they are independent of \(z\). The two adjoining open regions have exactly the same vacuum guide. Torque-free scalar balance is obtained by integrating \(P'=-(B_*^2/\mu_0)\,r\kappa(2\kappa+r\kappa')\). Since \(r^2\kappa^2/2\) vanishes at both endpoints,
\[
   P(r_0)-P(r_1)=\frac{B_*^2}{\mu_0}\int_{r_0}^{r_1}r\kappa^2\,dr
   \ \le\ \frac{B_{\max}^2-B_*^2}{\mu_0}\log(r_1/r_0).
\]
Every nonzero packet gives a positive net pressure drop, and adding a constant makes \(P\) positive throughout. With \(B_*=5\) T, \(B_{\max}=5.2\) T and \(r_0/r_1=0.95\), the drop is **below 84 kPa**. Dropping from more than 637 kPa in the late core to 480.653 kPa outside would require more than 156 kPa. An outer population that instead increases its pressure changes this comparison. The map itself descends to a single-valued conjugacy of the periodic cylinder only if \(L_z\kappa(r)\in2\pi\mathbb Z\) everywhere. Continuity and compact support would then force \(\kappa=0\). Thus a field can descend and solve the physical equation even when its proposed global conjugacy cannot descend. [Cylindrical pressure and resonance comparisons](shaped-wall-resonant-pressure-current.md) · [Pressure and late core bounds](shaped-wall-full-buffer-tracking.md)

The cylinder gives a smooth **magnetostatic** current mantle and a compatible isotropic core at a snapshot. It supplies no charged distribution carrying that current, no kinetic pressure source sustaining its time dependence, and no realization in the curved N-220 cavity. For a general smooth change of shape the unsolved design freedom is explicit: the tangent part of \(\iota_Xd\beta\) must vanish, its remaining coefficient must meet the leaf test, and the matched protected core must have closed physical magnetic one-form. These conditions can be tested before attributing the reconstructed current and pressure to a finite-time plasma. [Kinetic pedestal and its physical current](shaped-wall-evolving-thermal-pedestal.md)
