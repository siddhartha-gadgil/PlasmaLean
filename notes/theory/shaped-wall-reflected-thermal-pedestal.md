# A thermal kinetic pedestal for the stable exterior tilt

| Field | Value |
|---|---|
| ID | N-332 |
| Kind | Exact planar Vlasov–Maxwell construction combining the stable magnetic traces and two thermal edge controls |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-242 two conserved momenta, N-318 endpoint pressure, N-323 unbounded thermal-tail bounds, N-328 cold gas and core floors, N-329 stability window, N-330 positive curved clearance |
| Dependency requirement | Freeze the actual two fields at any point of the sufficiently weakly shaped N-330 interface with exterior rotation \(1/\sqrt6\), use specular planar walls, and permit ordinary volume currents in the pressure transition |
| Produces | A smooth neutral kinetic equilibrium for these end data with a full D/T/e thermal spectrum, occupied cold edge, nominal hot floors and gross flux below 27 W/m² at one wall |
| Status | Manuscript existence, thermal quadrature and scale comparison. Lean checks the bisector bounds, integrability at the turn, stress balance, material bounds and joint dilation. |
| Last updated | 11 December 2026 |

The **same magnetic endpoints** that give the stable fixed-clearance ideal branch now admit an exact collisionless planar layer. The construction works at each point of the actual slightly shaped interface, including its finite tilt. One population supplies the magnetic-strength change and a second population supplies part of the change in field direction. With the D/T/e cold background and hot preparation below, the outer plane has **species temperatures below 0.020 keV** and **total gross kinetic incidence below 27 W/m²**. The constructed field varies smoothly inside the layer. Its normal stress differs there from the constant core and empty annulus of the ideal model. [Stable shaped ideal branch](shaped-wall-uniform-tilted-collar.md) · [Original two-momentum construction](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-kinetic-layer.md)

## Bisector coordinates at the new magnetic endpoints

Fix the outward normal \(n\) from hot to cold. Put \(U_\pm=-n\times B_\pm\) and \(e_1=(U_-+U_+)/S,\ S=|U_-+U_+|\). Choose a unit tangent \(e_2\perp e_1\) so \(U_-\cdot e_2=w>0\). Then \(U_-=u e_1+w e_2,\ U_+=u_+e_1-w e_2\). Both projections on the sum are positive by acuteness, and \(u_+^2-u^2=2\mu_0p_h\).

In the cylindrical limit \(B_-=5e_s,\ B_+=ze_s+v e_\theta\). Here \(z^2(1+A^2/6)=b=25+2\mu_0p_h\) for \(0.68<A<0.70,\ p_h=480652.9902\) Pa. N-329 gives \(4.89<z<5,\ 1.6<v^2<2,\ 26.207<b<26.209\) in the respective tesla units. The stable tilt has \(z<5\), reversing the direct jump projection required by the earlier monotone front. The new axes give
\[
 S^2=25+b+10z,\qquad Su=25+5z,\qquad S^2 w^2=25v^2.
\]
Consequently \(u>4.8\) T, \(w>0.6\) T, and \(w^2/(\mu_0p_h)<0.84\) in the limit. Uniform convergence of the true traces and the strictly positive limiting margins give \(u>4.8,\ w>0.6,\ 0<\kappa=w^2/(\mu_0p_h)<0.85\) throughout the actual sufficiently weakly shaped family. The two endpoints continue to obey the exact pressure-jump relation. [All-mode cylinder parameters](shaped-wall-tilt-window.md)

## Two independent equations in a single stationary field

Use energies, thermal distributions and charge conventions of N-323 and N-328. For either tangent unit direction let \(g_s\) be the common smooth cutoff \(g\) convolved with the signed momentum marginals of the *other* species. Let \(C\) be \(g\) convolved with all species' marginals. Radial symmetry makes these scalar functions independent of the chosen direction. Choose \(g\) decreasing on some nonempty interval, with the same symmetry and \(0.001\) T m cutoff of N-323. The convolution has \(C'<0\) at every finite argument because its momentum kernel is strictly positive everywhere. Also \(C(0)=1/2,\ C(-a)=1-C(a)\).

With \(A=a_1(x)e_1+a_2(x)e_2,\ B=n\times A'\), choose
\[
 f_s=M_{h,s}(p)\left[g_s(a_1+p_1/q_s)+
                   \kappa\{1-g_s(a_2+p_2/q_s)\}\right]+M_{c,s}(p),
\]
where \(p_i=p\cdot e_i\). Each term is nonnegative. The energy and both tangential canonical momenta are exact constants of the motion. The spatially constant isotropic cold gas is neutral and current-free, with pressure \(p_c\). The common density factor for the hot part is \(C(a_1)+\kappa[1-C(a_2)]\). The N-323 fibre identities give exactly
\[
 P_{nn}=p_c+p_h\{C(a_1)+\kappa[1-C(a_2)]\},\qquad
 j=p_h C'(a_1)e_1-\kappa p_h C'(a_2)e_2 .
\]
Each current component follows by integration by parts in its own canonical-momentum axis; symmetry gives zero for the orthogonal contributions. The density ratios cancel charge at every \(x\), so \(E=0\). Ampère's equations separate, and the two energies are
\[
 a_1'^2=u^2+2\mu_0p_h[1-C(a_1)],\qquad
 a_2'^2=w^2[2C(a_2)-1].
\]
Take \(a_1(0)=0\) on the increasing branch. Its slopes at the two ends are \(u,u_+\), and \(a'_1\ge u>4.8\) T. The solution for \(a_2\) turns at \(a_2(x_c)=a'_2(x_c)=0\). The regular Newton equation \(a''_2=w^2C'(a_2)<0\) there and throughout yields a smooth solution symmetric about \(x_c\). Relative distance from the turning point at \(a_2=-D\) is
\[
 L_w(D)=\frac1w\int_0^D \frac{ds}{\sqrt{2C(-s)-1}}\qquad(D>0).
\]
The integrand is of order \(s^{-1/2}\) near zero since \(-C'(0)>0\), and continuous on every closed positive subinterval. Hence \(L_w(D)\) is finite, and grows unboundedly with \(D\) since the integrand is at least one. The two branches extend to infinity with slopes \(+w,-w\). The magnetic vectors have exactly the prescribed asymptotic values.

The interior field obeys \(|B|^2=a_1'^2+a_2'^2\le u_+^2+w^2=|B_+|^2\), with the N-330 strength below 5.12 T for sufficiently weak members. Its total normal stress is constant. The actual hot normal pressure can exceed \(p_h\) near the reflected turning point; it stays below \(1.425p_h\) since \(C(a_2)\ge1/2\). The independent cold contribution adds \(p_c\). The tensors can be anisotropic, and neither asymptotic plateau is attained at finite \(x\) for these thermal tails in general. The hot-to-cold asymptotic pressure jump is exactly \(p_h\). The exterior carries ordinary cold particles and tails. [Pressure-potential method](https://arxiv.org/abs/physics/0401145) · [Asymmetric kinetic current sheets](https://arxiv.org/abs/1709.02659)

## A common wall for both populations

Place a specular outer plane at \(x_W=0.085\) m, or anywhere farther out. This uses \(a_1=0\) as the origin, the midpoint of the *first component* of the pressure transition. At that plane \(a_1>0.408\) T m. Choose \(x_c\le-L_w(0.406)\), so at the wall \(a_2\le-0.406\) T m on its descending branch. The scalar quadrature and \(w>0.6\) give a finite uniform upper bound on the required inward displacement at the fixed species preparation. The layer can be fitted into finite space in the plane. No prescribed upper bound on the turning-point displacement is used.

Choose the N-328 retuned composition, with \(n_s^0=(5\times10^{19},5\times10^{19},10^{20})\) m⁻³ in D,T,e order, \(\eta=10^{-10}\), \(\Theta_h=15+(15-0.0005)\eta\) keV, \(n_s^h=(15/\Theta_h)n_s^0\), and \(n_{c,s}=\eta n_s^h,\ \Theta_c=0.001\) keV. Thus \(50\Theta_h<750.001\) keV. For a triple of auxiliary independent hot momenta with each energy below this threshold, the sum of their three absolute signed components along *either* tangent axis is below \(0.404\) T m. Then the first cutoff and the reflected cutoff both vanish at the wall. Equivalently, \(1-g_s(a_2+p_2/q_s)=g_s(-a_2-p_2/q_s)\), and symmetry under momentum reversal preserves energy and the product sampling law. The two axis projections of a given particle are correlated. Linearity of the two terms gives a sum of expectations, requiring no independence between these projections.

For each tagged species the dimensionless hot kinetic-energy integral, expressed per unit \(n_s^h\Theta_h\), is bounded by \(10^{-13}(1+\kappa)<1.85\times10^{-13}\) by N-323's estimate for each component. Bounding \(p\cdot v\le2K\) and retaining the occupied cold density in the denominator gives the scalar lab-frame pressure temperature bound
\[
   \Theta_{{\rm tr},s} < 0.001+
       \frac{2\Theta_h\,(1.85\times10^{-13})}{3\eta}<0.020\ \mathrm{keV}.
\]
The three-species hot incident-energy bound is
\[
   3\times10^8 (15\times1.602176634\times10^{-16})(2\times10^{20})
                 (1.85\times10^{-13})\ {\rm W/m^2}.
\]
Adding the actual N-328 cold incidence of less than \(0.0012\) W/m² gives less than **27 W/m²** including both hot components. Each distribution is even in momentum normal to the wall, preserving the exact state at specular boundaries. The insulated material stays at 300 K under the same zero-source and zero-net-deposition conditions as N-328. [Hot tail integrals](shaped-wall-juttner-pedestal.md) · [Cold flux and temperature readouts](shaped-wall-pedestal-edge-temperature.md)

On the inner side \(a_1,a_2\to-\infty\). The first hot population tends to its original full distribution, and the reflected population vanishes in density and all moments at that end by dominated convergence. The N-328 strictly positive asymptotic margins then give simultaneous \(n_s>n_s^0\) and trace temperature \(>15\) keV for all species on a sufficiently far inner half-slab. These inequalities hold at finite positions and allow a finite inner specular boundary. The reference 480652.9902 Pa is the asymptotic *jump* and the absolute asymptotic pressures are \(p_h+p_c,p_c\). No reaction supply or power output enters these inequalities.

## What dilation transfers to the shaped wall

Fix one sufficiently weak N-330 ideal device. Its compact third interface has positive minimum clearance to its passive liner and positive separation inside to its protected markings. A homothety by \(\lambda\) sends \(B(x)\) to \(B(x/\lambda)\), leaves the trace strengths, field-line rotations and pressure unchanged, and multiplies both geometric distances by \(\lambda\). For ideal displacements scaled with length, bulk magnetic and compression energies scale by \(\lambda^3\); the surface stress-gradient coefficient scales inversely with length, its squared displacement by \(\lambda^2\) and its area by \(\lambda^2\). Thus the sign of the ideal energy at the original sharp interface is preserved. Both gradients of the physical pedestal and current density have their own physical widths in metres: the thermal construction here is evaluated with the original field strengths and physical species preparations.

For this compact interface one finite inner placement suffices for all tangent models. The bounds \(u>4.8,w>0.6,\kappa<0.85\) are uniform. Choose one negative \(x_c\) using the common bound for \(L_w(0.406)\). The same quadrature bounds the distance back from that center to any prescribed, more negative value of \(a_2\); the monotone coordinate has a uniform lower slope. The density and energy moments therefore converge uniformly to their hot limits as the inner cutoff is moved in. Choose an inner width \(D_{\rm in}\) reaching all the required strict floors. For cold clearance \(g>0\) and available inner spacing \(d>0\) of the original ideal device, any \(\lambda>\max(1,0.085/g,D_{\rm in}/d)\) supplies both physical distances at once. This is a geometric compatibility statement. Fitting the smooth tangent models into this room does not conserve their canonical momenta in a curved vessel or establish its three-dimensional Ampère and kinetic equations. Stability of the resulting flowing, anisotropic, diffuse plasma still requires its own proof. [Uniform ideal clearance](shaped-wall-uniform-tilted-collar.md) · [Lean deductions](../../PlasmaLean/Design/ReflectedThermalPedestal.lean)
