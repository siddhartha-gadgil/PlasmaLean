# Static pressure, wall traction and the vertical magnetic field

The [smooth kinetic launch field](smooth-kinetic-pulse.md) cannot itself be a static ideal-MHD equilibrium with nonnegative, nonzero scalar plasma pressure and its actual vacuum wall collar. It agrees with the filled vacuum guide at the wall and has exactly the same laboratory **vertical** magnetic component everywhere. Horizontal dilation in the full Euclidean torus then forces its integrated scalar pressure to vanish. This tests the actual prepared magnetic field, regardless of how its interior pressure might be reassigned.

## Integrated stress for every projection

Let \(\Omega\subset\mathbb R^3\) be the bounded physical solid torus with outward unit normal \(n\), and let \(\mu>0\) be constant. Assume the static, isotropic, no-flow momentum flux
\[
 {\cal T}(p,B)=\left(p+\frac{|B|^2}{2\mu}\right)I-\frac{B\otimes B}{\mu}
\]
is divergence-free in the distributional sense, with its stated normal boundary trace, and \(B\cdot n=0\). The divergence theorem in this weak formulation says \(\int_\Omega{\cal T}:\nabla X=\int_{\partial\Omega} X\cdot{\cal T}n\) for smooth \(X\). This includes piecewise smooth fields with continuous normal traction across internal interfaces; a distinct mechanical membrane or body force contributes additional work. Let \(H\) be the smooth, divergence-free, curl-free tangent field of the filled solid torus with chosen longitudinal circulation, and take its reference pressure to be the constant \(p_e\). Write \(P=p-p_e\) and
\[
 q=\left.P+\frac{|B|^2-|H|^2}{2\mu}\right|_{\partial\Omega}.
\]
The difference in outward normal tractions is \(q n\). For a constant symmetric matrix \(A\) test the difference of the two balances with \(X=A\mathbf{x}\), where \(\mathbf{x}\) is the laboratory position:
\[
 \int_\Omega\left[(\operatorname{tr}A)P+
 \frac{(\operatorname{tr}A)(|B|^2-|H|^2)/2-B\cdot AB+H\cdot AH}{\mu}\right]
 =\int_{\partial\Omega}q(A\mathbf{x})\cdot n .                     \tag{1}
\]
In particular, for any laboratory unit vector \(u\) and \(A=I-u\otimes u\),
\[
 2\mu\int_\Omega P+\int_\Omega (B\cdot u)^2
 =\int_\Omega (H\cdot u)^2+2\mu\int_{\partial\Omega}q(A\mathbf{x})\cdot n .
 \tag{2}
\]
With matched wall traction \(q=0\), polarization gives
\(\int B\otimes B=\int H\otimes H-2\mu(\int P)I\). In particular \(2\mu\int P\) cannot exceed the smallest eigenvalue of \(\int H\otimes H\). For an \(N\)-fold rotationally symmetric guide with \(N\ge3\), that matrix is diagonal with equal horizontal entries and a separate vertical entry. The vertical one is the smallest for the nearly azimuthal N-220 guide. These are Euclidean tests on the *whole* torus. A linear field in an unwrapped axial coordinate need not be a periodic test field in a straight cylinder. The radial unit-vector test in the [toroidal hoop calculation](toroidal-hoop.md) instead weights the azimuthal stress by \(1/R\).

## Applied to the actual smooth field

Take \(u=e_Z\), the fixed laboratory vertical axis. Now \(A\mathbf{x}=R e_R\) in global cylindrical coordinates and the surface term in (2) is \(\int qR n_R\). In the wall construction the embedding before its wall pullback is \(((\kappa^{-1}+x)\cos(\kappa s),(\kappa^{-1}+x)\sin(\kappa s),y)\); hence laboratory \(Z=y\), whereas the straight kinetic cylinder's field denoted \(B_z(r)\) points along its periodic guide coordinate \(s\). Choose the wall chart equal to the identity throughout \(r\le r_g\), which contains the support of \(C(r)=B_z(r)-B_{\rm ext}\). This is possible by the strict vacuum clearance in that construction.

The launch magnetic flux two-form is \(*_g H^\flat+C(r)*_{g_0}ds\). On the support of \(C\) the physical metric is \(dx^2+dy^2+h^2ds^2\), \(h=1+\kappa x>0\). The extra flux gives the vector \(C\partial_s/h\) with consistent orientation. Its Euclidean direction is exactly \(e_\phi\). Away from that support the actual field equals \(H\). Consequently \(B_Z=H_Z\) throughout, and on the vacuum wall collar \(B=H,\ p=p_e=0\). Equation (2) forces \(\int p=0\). A nonnegative pressure is zero almost everywhere; a positive thermal core is impossible for this static scalar-pressure law at **every** positive density. The kinetic solution can evolve in time. Its full particle momentum tensor and electric stresses obey a different momentum law, with possible normal electric wall traction.

Even if the interior field is redesigned arbitrarily, the same *wall traction* \(q=0\) requires
\[
       2\mu\overline P\le h_Z^2,\qquad
       h_Z^2=|\Omega|^{-1}\|H_Z\|_2^2.                                \tag{3}
\]
For N-220 at fixed cell and guide scale \(B_*\), \(h_Z=O(\epsilon B_*)\) by smooth dependence of the wall Neumann solution. The unshaped bent guide is purely azimuthal, and \(\kappa=O(\epsilon^2)\). Per-cell volume and squared norms have the same factor \(N\) on the full torus. Thus the mean excess beta \(2\mu\overline P/B_*^2\) is \(O(\epsilon^2)\) at matched wall traction. No explicit constant, amplitude threshold or componentwise pointwise pressure bound follows here.

For a measured or permitted wall mismatch put \(d_Z=|\Omega|^{-1/2}\|B_Z-H_Z\|_2\). The triangle inequality in (2) gives the quantitative necessary condition
\[
 2\mu\overline P\le h_Z^2-(h_Z-d_Z)_+^2
       +\frac{2\mu}{|\Omega|}\int_{\partial\Omega}qR n_R .              \tag{4}
\]
If only \(\|q\|_\infty\) is known, bound the last integral above by \(\|q\|_\infty\int_{\partial\Omega}R|n_R|\). At a fixed cross-sectional scale this geometric factor divided by volume grows with the major radius, so a small signed stress variation can give finite work. A perfectly conducting wall enforces magnetic tangency; it need not enforce \(q=0\).

## Full dilation and the independent magnetic-flux condition

Setting \(A=I\) in (1) yields
\[
 6\mu\int_\Omega P+\|B\|_2^2-\|H\|_2^2
       =2\mu\int_{\partial\Omega}q\,\mathbf{x}\cdot n .                \tag{5}
\]
Let \(\Phi_t(B)\) be the **toroidal magnetic flux** through an oriented meridional disk, and let \(\Gamma_H\) be the **longitudinal circulation** of \(H\). For any solenoidal tangent \(B\), including a piecewise field with continuous normal component, cut the solid torus along that disk. On the cut domain \(H=\nabla\phi\) with single-valued \(\phi\). Integration by parts gives \(\int H\cdot B=\Gamma_H\Phi_t(B)\): the wall term vanishes, and the two disk traces of \(\phi\) differ by the period. The sign convention orients the disk normal in the positive longitudinal direction. Apply also to \(B=H\). Equation (5) is exactly
\[
 6\mu\int P+\|B-H\|_2^2+2\Gamma_H[\Phi_t(B)-\Phi_t(H)]
       =2\mu\int_{\partial\Omega}q\,\mathbf{x}\cdot n .               \tag{6}
\]
At equal cut flux the harmonic guide is \(L^2\)-orthogonal to \(B-H\). Equal flux **and** matched traction therefore force \(P=0,\ B=H\) if \(P\ge0\). At matched traction alone a candidate with positive mean pressure needs a signed flux deficit \(\Gamma_H[\Phi_t(H)-\Phi_t(B)]=3\mu\int P+\|B-H\|_2^2/2\). A compact toroidal magnetic addition can change \(\Phi_t\): its contribution here is the oriented integral of \(C\) over the disk. This is why the vertical test, which needs no prescribed cut flux, decides the launch field.

Three distinct operations are involved. The vacuum longitudinal period selects \(H\); it does not fix the toroidal flux of a current-carrying \(B\). The C1 current test is a **meridional circulation** of \(B\) divided by \(\mu\), measuring enclosed toroidal electric current. Its vanishing does not fix magnetic cut flux or wall traction. Ideal flux freezing for perturbations of a particular equilibrium fixes that equilibrium's own fluxes and does not identify them with those of the filled vacuum comparison.

## SI scale and earlier equilibrium branches

At the nominal \(B_*=5\ {\rm T}\), \(p_c=320435.3268\ {\rm Pa}\), \(a\simeq0.96010659,\ b=0.999,\ R_{\rm wall}=1\) and \(K^2\simeq0.38893410\), the two-sheet reference has \(p_s\simeq6.071\ {\rm MPa}\) and exterior pressure zero. Its limiting vessel-average pressure is \(p_c a^2+p_s(b^2-a^2)\simeq0.758\ {\rm MPa}\), unaffected by translating two fully contained circles together. For a *matched-traction alternative* to carry this mean, (3) would require a reference vertical RMS field of at least \(\sqrt{2\mu_0\overline p}\simeq1.38\ {\rm T}\), or \(27.6\%\) of the guide. Even the core contribution alone requires about \(0.862\ {\rm T}\) with this volume fraction. These are necessary stresses expressed as field scales. They are not predictions of the original vacuum guide's RMS at a particular finite amplitude. [Nominal geometry and inputs](nominal-eccentric-pulse.md).

The N-222/N-223 single-sheet constructions specify a conducting wall and an exterior annular field which can carry a meridional period. The N-224–N-226 current-neutral two-sheet construction has zero exterior meridional circulation, but the harmonic exterior lives in an **annulus** with a moving inner interface. Its wall strength can differ from that of the filled vacuum guide. Its calculated eccentric displacement supplies a wall response. Equation (1) applies to these distributional equilibria; assuming away that boundary response would change the problem. Their separate physical-current and kinetic-incidence exclusions have different hypotheses. Neither (2) nor (6) excludes all smooth finite-pressure equilibria on the same shaped wall when their wall traction and magnetic flux are allowed to change. [N-222](README.md), [N-223](../../theory/shaped-wall-operating-exclusion.md), [N-224](../../theory/current-neutral-shaped-wall.md), [N-225](../../theory/sharp-sheets-finite-pulse.md), [N-226](../../theory/nominal-winding-and-wall-incidence.md).
