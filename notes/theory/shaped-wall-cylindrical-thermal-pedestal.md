# A filled kinetic cylinder with the thermal and magnetic data of the stable tilt

| Field | Value |
| --- | --- |
| ID | N-334 |
| Kind | Relativistic cylindrical equilibrium, curvature response and magnetic-winding obstruction |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-242 filled-axis kinetic comparison, N-328 two-temperature preparation, N-330 magnetic endpoints, N-332 reflected thermal pedestal |
| Dependency requirement | A straight periodic cylinder of sufficiently large radius, a specular material wall, an adjustable cold loading and a finite positive permittivity |
| Produces | A smooth static relativistic Vlasov–Maxwell field on the entire disk with exact central guide, wall vector and central radial pressure, a screened curvature correction, and failure of the required inner rotations |
| Status | The filled-axis continuation and end-data matching are manuscript proofs. Lean checks the translated cutoff moment, charge sign, field response, linear matching, Ampère and asymptotic winding estimates. |
| Last updated | 11 December 2026 |

The N-332 kinetic layer continues all the way from a regular magnetic axis to a finite specular wall in a **straight circular cylinder**. One solution can have the prescribed **5 T** on axis, both components of the N-330 cylindrical exterior trace exactly on the wall, and the N-332 nominal absolute radial pressure on axis. On a fixed positive inner fraction of the disk, all three species exceed the nominal hot density and 15 keV pressure-temperature floors. At the wall they have pressure temperatures below **0.020 keV** and combined gross kinetic incidence below **27 W/m²**. These statements require sufficiently small radial curvature. They do not give the four-metre reference radius as a sufficient value.

The cylindrical state also makes a failure measurable. On every fixed fractional radius strictly inside the transition its axial current density decays exponentially as the device is enlarged. For any axial period growing at most polynomially with radius, the field-line rotation on these inner surfaces tends to zero. Moreover, on any circular surface an exactly vanishing enclosed axial current forces zero rotation, regardless of the distribution chosen. In the actual shaped vessel, three-dimensional variation is needed to obtain the two nonzero rotations with zero enclosed current. [Original vacuum markings and fixed-clearance branch](shaped-wall-uniform-tilted-collar.md) · [Stable-tilt thermal end data](shaped-wall-reflected-thermal-pedestal.md)

## Three invariants on the filled disk

Put the center of the kinetic transition at radius \(R\). Use \(x=r-R,\ \alpha=r/R=1+x/R\) on \([-R,K]\), with a fixed positive outer cutoff \(K\) in metres. Choose potential coordinates in the meridional and axial tangent directions
\[
 U_1=r A_\theta/R+c_0,\qquad U_2=A_z,\qquad U_1'=\alpha B_z,\qquad U_2'=-B_\theta .
\]
The constant \(c_0\) belongs to a species-independent offset in the distribution's angular-momentum argument. The physical vector potential can be regular on axis. A particle of charge \(q_s\) has exact invariants \(K_s(p)+q_s\phi,\ U_1+\alpha p_\theta/q_s,\ U_2+p_z/q_s\). The last two are the rescaled canonical angular and axial momenta. Here \(K_s=(m_s^2c^4+c^2|p|^2)^{1/2}-m_sc^2\). Specular reflection reverses only \(p_r\), so preserves all three. [Weber, existence and cylindrical invariants](https://doi.org/10.3934/krm.2020040)

Take the N-332 orthonormal vectors \(e_1,e_2\) for the round end pair \((B_z,-B_\theta)=(5,0),(z,-v)\), \(v>0,\ z^2+v^2=25+2\mu_0p_h\), exterior cell tilt \(1/\sqrt6\). The incoming vector \(V=(5,0)\) projects to \(u,w>0\) on those axes. Let \(C,g_s\) be the common and tagged smooth cutoff convolutions of the normalized hot Jüttner momenta, \(h=p_h=480652.9902\) Pa at the nominal parameters, and \(\kappa=w^2/(\mu_0 h)\). For \(Y=U+(\alpha p_\theta,p_z)/q_s\) set
\[
 f_s=e^{-q_s\phi/\Theta_h} M_{h,s}(p)
       \big[g_s(e_1\cdot Y)+\kappa(1-g_s(e_2\cdot Y))\big]
       +e^{-q_s\phi/\Theta_c}M_{c,s}(p).
\]
Use the same retuned hot data and 1 eV cold gas as N-328. The Maxwell–Jüttner laws \(M_{j,s}\) include their physical reference densities. Each term depends on the stated invariants. In each species contribution \(b\) with temperature \(\Theta_b\), integration by parts in \(p_r\) gives \(P_{rr,b}=\Theta_b n_b\). Integration in \(p_\theta,p_z\) gives the two components of electric current. With \(P=\sum_b\Theta_b n_b\) and \(\rho=\sum_b q_b n_b\), both evaluated at \((U,\alpha,\phi)\), the equations in SI units are
\[
 j_\theta=\alpha P_{U_1},\quad j_z=P_{U_2},\quad j_r=0,\qquad
 B_z'=-\mu_0\alpha P_{U_1},\quad (\alpha B_\theta)'=\mu_0\alpha P_{U_2},\quad
 -\epsilon_0(\alpha\phi')'=\alpha\rho .
\]
We impose \(\phi(K)=0,\ \phi'(-R)=0,\ B_z(-R)=5,\ B_\theta(-R)=0\). With \(r p_\theta=X p_Y-Y p_X\) in Cartesian transverse coordinates \(X,Y\), the angular invariant and regular radial fields extend through the axis. The radial equations also follow directly from the relativistic current integrals \(q_s\int v f_s\,dp\), with \(v=\partial_p K_s\). The unbounded momentum integrals converge absolutely.

## Uniform curvature bound with relativistic tails

Write \(\bar U\) for the N-332 planar solution and \(d\) for its incoming intercept, so \(\bar U(x)=Vx+d+O(e^{-\sigma|x|})\) as \(x\to-\infty\). Choose \(c_0=d_1-5R/2,\ U_2(-R)=d_2\). Compare the unknown \(U\) with
\[
       U^a(x)=\bar U(x)+(5x^2/(2R),0).
\]
The correction is of order \(R\) at the axis. For \(-R\le x\le0\), \(x+x^2/(2R)\le x/2\). Both \(e_i\) have strictly positive first component since \(V\cdot e_i>0\). On the unit sup-norm tube about \(U^a\), both cutoff arguments therefore go uniformly to their negative asymptotes in the deep core.

The old Gaussian calculation can be replaced by one exponential estimate. Each normalized hot momentum law has a finite \(\exp(\sigma|p|)\) moment for sufficiently small \(\sigma>0\), uniformly over the finite species. Each auxiliary signed momentum in \(g_s\) shares this bound. A cutoff derivative can contribute deep inside only when the sum of a fixed number of signed projections has magnitude at least \(c|x|-C_0\). Coefficients of the actual momentum projections are uniformly bounded for \(0\le\alpha\le2\). Applying an exponential moment bound proves \(C_j(1+|x|)^{m_j}e^{-\sigma'|x|}\) bounds for each fixed number of derivatives that differentiates a cutoff. The same estimate holds for the deviations of the undifferentiated cutoffs from their plateau constants. Differentiating \(\alpha\) introduces only polynomial momentum factors. These estimates justify the incoming intercept above by integration of the planar equations. They hold on the segments used to compare \(\bar U\) and \(U^a\). Constants depend on the fixed species data, centers and cutoff.

At \(\alpha=1,\phi=0\) all hot species have the same density multiplier, and the cold gas is neutral. Thus \(\rho(U,1,0)=\rho_U(U,1,0)=0\) identically. Since \(|\alpha-1|=|x|/R\), the exponential bound gives \(\|\rho(U,\alpha,0)\|_\infty+\|\rho_U(U,\alpha,0)\|_\infty\le C/R\) on the tube. In bounded potentials the cold gas supplies a strictly positive lower bound for \(-\rho_\phi=\sum_b q_b^2 n_b/\Theta_b\), independent of \(R\). Constant barriers for the Poisson equation on the disk with zero Dirichlet wall value now yield \(\|\phi[U]\|_\infty\le C/R\). Existence between the barriers follows by bounded-domain semilinear elliptic iteration with an added positive constant exceeding the local Lipschitz constant of the charge source. Uniqueness follows by the maximum principle. Applying that principle to the difference for two radial inputs gives
\[
 \|\phi[U]-\phi[\widetilde U]\|_\infty\le (C/R)\|U-\widetilde U\|_\infty .
\]

For a fixed potential in this range, the magnetic IVP has the two Volterra kernels from the regular axis,
\[
    K_1(x,y)=\alpha(y)\int_y^x\alpha(t)\,dt,\qquad
    K_2(x,y)=\int_y^x{\alpha(y)\over\alpha(t)}\,dt .
\]
The second ratio is at most one. The kernels are bounded by \(4(x-y)\) for \(R>K\). For \(y\ge-R/2\) their differences from \(x-y\) are bounded by \(C R^{-1}(1+|y|+K)(x-y)\). On \(y<-R/2\) use the direct kernel bounds times the exponential force tails. The correction \(U^a-\bar U\) multiplies an exponentially localized magnetic Hessian in the deep core. The error from omitting the left planar tail below \(-R\) is exponentially small. Thus substitution of \(U^a\) leaves a uniform \(C/R\) residual. The Volterra Grönwall estimate has integrable weight \(C(K-y)(1+|y|)^m e^{-\sigma'|y|}\) on the deep side and a bounded weight on each remaining fixed interval. It gives \(\|U[\phi]-U^a\|_\infty\le C/R\) and \(\|U[\phi]-U[\tilde\phi]\|_\infty\le C\|\phi-\tilde\phi\|_\infty\). The latter constant uses localization of \(P_{U\phi}=-\rho_U\). The coupled map is a contraction for large \(R\). This proves existence and continuous dependence there. Even radial smoothness of the source functions in \(r\) at the axis follows from reversal of \(p_\theta\) in their integrals; the differential equations then bootstrap even regularity of the scalar potentials and the usual regular axial and azimuthal fields.

On every fixed transition window, \(\|B-\bar B\|_\infty+\|\phi\|_{C^1}\le C_K/R\), after measuring fields and potential in fixed SI units. The magnetic estimate follows by integrating the Ampère equations, the derivative estimate for \(\phi\) by the local scalar equation and its uniform sup bound (at the wall use a one-sided interval). On fixed interior fractions the distributions approach their homogeneous hot plus cold limits in weighted moments, since the hot cutoff tail is exponentially small and \(\|\phi\|_\infty=O(1/R)\). At any fixed wall cutoff the species distributions converge in every polynomial momentum moment to their planar wall traces by dominated convergence. [Earlier nonrelativistic filled-axis kernel argument](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-cylinder.md) · [Relativistic planar moment and operating bounds](shaped-wall-reflected-thermal-pedestal.md)

## The leading electric field can be forced by curvature

At fixed front parameters on \((-\infty,K]\), \(R\phi_R\) tends on each fixed collar to the unique bounded solution
\[
  -\epsilon_0\psi''+\chi(x)\psi=x\rho_\alpha(\bar U(x),1,0),\qquad
  \psi(K)=0,\qquad \chi=-\rho_\phi(\bar U(x),1,0)>0 .
\]
Indeed the uniform bound and scalar equation give local \(C^1\) compactness and local convergence of the equation after scaling. The \(U\) variation does not contribute at first order because \(\rho_U(U,1,0)=0\) for all \(U\). The \((R+x)^{-1}\) radial derivative coefficient also tends to zero locally. Uniform positive \(\chi\) gives uniqueness for bounded data at the left infinite end: a bounded homogeneous solution with zero right endpoint is bounded in absolute value on \([-M,K]\) by its uniform sup times an exponential barrier decreasing from the left, and one can send \(M\) to infinity.

There is an observable reason why the forcing need not vanish for this front. Let \(Y_s=p\cdot e/q_s\) be independent signed momenta in a single planar cutoff axis, \(S=\sum_sY_s,\ Z=\sum_s q_s n_s^h Y_s\). The contribution to \(\rho_\alpha\) of this axis is its sign and amplitude times \(e_\theta^2 D(b)\), where \(b=e\cdot U\), \(e_\theta\) is the angular component of the unit vector \(e\), and \(D(b)=\mathbb E[g'(b+S)Z]\). Indeed conditional on \(Y_s\) the mean angular projection \(p_\theta/q_s\) is \(e_\theta Y_s\) by rotational symmetry of the hot law. The cutoffs for other species in \(g_s\) are fixed convolutions. Since \(g'\) is even of integral \(-1\), translation of its first moment and Fubini give
\[
 \int bD(b)\,db=\mathbb E[SZ]=\sum_s q_s n_s^h\,\operatorname{Var}(Y_s)>0 .
\]
For the sign use the two exact integrations by parts
\[
 \langle p_i v_i\rangle=\Theta_h,\qquad
 c^2\langle p_i^2\rangle=\Theta_h(\langle E_s\rangle+\Theta_h),\quad E_s=K_s+m_sc^2 .
\]
The second uses \(\partial_{p_i}(p_i E_s)\). Each fuel mean total energy exceeds the electron mean, since \(\langle K_e\rangle\le\langle p\cdot v\rangle=3\Theta_h\) and even the lighter fuel rest energy exceeds \(m_e c^2+3\Theta_h\). The D and T positive charges and the neutralizing electrons have the same charge magnitude. Thus \(D\) is nonzero somewhere; symmetry gives \(D(0)=0\). The monotone \(a_1\) reaches a nonzero such argument at \(x\ne0\). Choose \(K\) beyond this point. Move the independent reflected center farther inward, so the other \(D(a_2(x))\) tends to zero there while the first contribution stays fixed. The screened problem has \(\psi\not\equiv0\). Its zero endpoint then gives an interval on which the first-order electric field is nonzero. This argument applies to the chosen fixed data and persists on a small parameter neighborhood. It supplies a curvature response for the prescribed family rather than postulating quasineutrality at every radius.

## Match the measured fields and central pressure simultaneously

Hold \(\Theta_h,\Theta_c\) fixed. Let \(h\) scale all reference hot densities in neutral proportions, keeping the hot pressure equal to \(h\). Let \(\eta\) scale the cold reference densities independently in the same neutral proportions. The cold pressure is \(D_c\eta\) with \(D_c>0\). Use \(\gamma\) for the orientation of \(e_1\), and orient \(e_2=\partial_\gamma e_1\); a choice of oriented tangent coordinates gives \(w=V\cdot e_2>0\) locally. The limiting map from \((h,\gamma,\eta)\) to the outgoing field in \((B_z,-B_\theta)\) coordinates and the absolute on-axis radial pressure is
\[
     (a_+e_1-we_2,\ h+D_c\eta),\quad
     a_+=\sqrt{u^2+2\mu_0h},\quad u=V\cdot e_1 .
\]
The first field derivative in \(h\) is \(\mu_0e_1/a_+\). The \(e_2\) component of the angle derivative is \(a_++u\), since \(\partial_\gamma w=-u\). The determinant has magnitude \(\mu_0 D_c(a_++u)/a_+>0\). Choose a small closed parameter neighborhood preserving the strict N-328/N-332 density, temperature, power and field margins. Then choose \(K\ge0.085\) sufficiently far into the cold side and \(R\) sufficiently large at that fixed \(K\). Uniform convergence of the finite planar wall data to the asymptotic outputs, followed by uniform convergence of the cylinder on that wall and in the deep core, keeps the nominal target separated from the image of the parameter boundary. Continuity and local degree give exact attainment by an interior parameter. This is a three-data fit; using only a front height and angle would leave the absolute pressure uncontrolled.

In the resulting exact steady state the **axis guide is 5 T**, the wall has the exact prescribed components \(z,v\), and the **axis radial pressure is \(480652.9902\ {\rm Pa}+p_c^0\)** where \(p_c^0\) is the nominal N-328 cold pressure. The finite wall carries positive cold pressure and hot tails. The measured pressure drop from the axis to that wall approaches 480652.9902 Pa to any prescribed positive tolerance in the ordered parameter choices. At any fixed inner fractional radius all species exceed the hot target density and 15 keV pressure temperature. The edge and incidence inequalities hold strictly and the insulated specular material can stay at 300 K in this model. Solving for \(\eta\) may require an extremely large radius to resolve its small effect on total pressure. These are existence and \(C_K/R\) error estimates with unevaluated constants, over a collisionless nonreacting state.

## What a filled cylinder cannot supply

At \(r\le(1-\delta)R\), for any fixed \(0<\delta<1\), all magnetic cutoff derivatives are bounded by \(C_\delta e^{-\sigma_\delta R}\). The isotropic cold gas has zero ordinary current for any scalar potential. Ampère on the enclosed disk therefore bounds \(|B_\theta(r)|\le C_\delta r e^{-\sigma_\delta R}\), and similarly \(|B_z(r)-5|\le C_\delta R e^{-\sigma_\delta R}\). For axial period \(L\), the circular surface rotation is \(\iota=L B_\theta/(2\pi r B_z)\), so
\[
       |\iota|\le C_\delta L e^{-\sigma_\delta R}.
\]
A power-law period, including homothetic enlargement of a fixed axial aspect ratio, eventually misses any fixed positive rotation target. Independently of tails the exact relation is \(\mu_0 L I_z=4\pi^2r^2 B_z\iota\). Every zero-current circular inner surface has zero transform when \(B_z\ne0\). The solution thus reaches the edge and core temperatures and the magnetic endpoint measurements on one smooth physical benchmark. Bending the periodic straight axis into the actual three-dimensional vessel must generate winding by geometry or change the allowed enclosed currents. Neither kinetic stability nor burn performance follows from stationary specular transport. [Lean deductions](../../PlasmaLean/Design/CylindricalThermalPedestal.lean) · [Original curved magnetic surfaces](shaped-wall-uniform-tilted-collar.md)
