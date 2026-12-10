# A magnetic collar on the prescribed wall and its horizontal force test

The current-free N-220 guide \(H\) can be left exactly intact on both protected magnetic tori and every trapped pocket, with a stronger parallel guide in an open collar of the actual material wall, zero total toroidal plasma current and unchanged toroidal magnetic cut flux. This is an exact construction of smooth magnetic **launch data**. A constant proportional increase on the wall still fails the static horizontal stress test at fixed positive mean pressure. A second construction adjusts the field direction on the outer side, by an amount tending to zero along the long-device family, and satisfies that integral stress test exactly. A further pressure correction confined to the annulus then satisfies every affine force and torque test on the same prepared state.

## Why strengthening the vacuum guide proportionally still fails static balance

Use physical SI units and let \(Z\) be laboratory vertical, \(R\) cylindrical radius and \(n_R=n\cdot e_R\) on the wall \(\Sigma\). Take \(p=0\) on the wall and \(B\cdot n=0\). For a static isotropic equilibrium the test \(X=(x,y,0)=R e_R\) gives

\[
 2\mu_0\int_\Omega p+\int_\Omega B_Z^2
       =\frac12\int_\Sigma |B|^2 R n_R\,dS.                              \tag{1}
\]

Indeed \({\cal T}=(p+|B|^2/(2\mu_0))I-B\otimes B/\mu_0\) has horizontal trace \(2p+B_Z^2/\mu_0\). The multiplier on a dimensional wall total-pressure difference \(q\) in the difference of two versions of (1) is \(\mu_0\int_\Sigma qR n_R\).

Suppose \(B|_\Sigma=(1+c)H|_\Sigma\), or merely that these fields have the same wall strength there. The harmonic comparison field \((1+c)H\) itself satisfies (1) at zero pressure. Therefore \(2\mu_0\bar p\le(1+c)^2\overline{H_Z^2}\). The right side is \(O(\epsilon^2 B_*^2)\) for the N-220 guide with nominal guide strength \(B_*\). A pressure bounded below on a core of fixed positive volume fraction violates this for all sufficiently small \(\epsilon\). Equal magnetic cut flux with the scaled reference is unnecessary. For a prepared field let \(F=J\times B-\nabla p\), \(J=\operatorname{curl}B/\mu_0\). Integration by parts gives

\[
 \|F\|_\infty\ \ge\
 \frac{2\int p+[\int B_Z^2-(1+c)^2\int H_Z^2]/\mu_0}{\int_\Omega R}.
\]

The denominator grows like \(R_{\rm maj}|\Omega|\), so an order-one mean-pressure obstruction is compatible with a pointwise force defect tending to zero. The exterior drive must also supply the changed wall trace. A fixed exterior field \(H\) would require a surface current equal to \(n\times(H-B)/\mu_0\) with \(n\) directed outward. [Stress tensor and full dilation](wall-stress-virial.md)

## Relative magnetic-flux primitive

Let \(u\ge0\) measure inward normal distance and use the normal map \((y,u)\mapsto y-u n(y)\). Choose a collar \(0\le u\le h\) disjoint from the protected sets. In N-220 the entire suspended tori stay in fixed radial collars away from the wall, and the pockets stay in the annulus between them. Smooth convergence of the repeated wall cell to the round cylinder permits a fixed sufficiently small physical \(h>0\) for the whole small-amplitude family. Fix a smooth nonincreasing cutoff \(\chi(u)\) equal to one on an open neighborhood of zero and zero on a neighborhood of \(h\).

Write the pulled-back flux two-form as \(\beta=\iota_H dV=du\wedge\gamma(u)+\sigma(u)\), with \(\gamma,\sigma\) forms on the wall. Tangency gives \(\sigma(0)=0\), and solenoidality gives \(\partial_u\sigma=d_\Sigma\gamma\). Thus the tangential one-form \(\alpha(u)=\int_0^u\gamma(v)\,dv\) satisfies \(d\alpha=\beta,\ \alpha(0)=0\). Define the actual vector field by

\[
 \iota_B dV=\beta+c\,d(\chi\alpha),
\]

extending \(\chi\alpha\) by zero inside. This formula gives smooth, divergence-free \(B\), precisely \((1+c)H\) on the outer plateau and \(H\) at every point of the protected interior. The term \(d\chi\wedge\alpha\) supplies the component omitted by a scalar interpolation. Since \(\alpha(0)=0\), Stokes gives \(\int_D\iota_{B-H}dV=0\) on any meridional cut disk \(D\). Independently, \(\mu_0\int_D J\cdot n_D=\oint_{\partial D}B^\flat=(1+c)\oint_{\partial D}H^\flat=0\). The current is smooth, divergence-free and identically zero in both open plateaux. The boundary wall circulation around a **longitude** does change by the factor \(1+c\). These three statements concern distinct physical quantities. Analyticity of the entire field would prevent such exact agreement on an interior open set. [Relative homotopy identity, Bott and Tu, §4](https://link.springer.com/book/10.1007/978-1-4757-3951-0) · [Protected sets on the actual wall, §§2–4](../2026-12-09-shaped-wall/05_final_manuscript.md)

## Pressure and current in the straight reference

Take minor radius \(a\), \(u=a-r\), axial guide \(B_* e_s\), and \(\Delta=cB_*>0\). In cylindrical coordinates \(\alpha=-B_*(au-u^2/2)d\theta\). The exact straight field is \(B=(B_*+\Delta b)e_s\), with scalar profile

\[
 b=\chi+\frac{au-u^2/2}{a-u}\chi',\qquad
 p_0(u)=\frac{(B_*+\Delta)^2-(B_*+\Delta b)^2}{2\mu_0}.                 \tag{2}
\]

Here the axial direction is \(s\), distinct from laboratory vertical on the bent device. \(J_\theta=-\partial_r(B_*+\Delta b)/\mu_0\) and \(J\times B=\nabla p_0\) exactly. The positive edge increment has a negative interior return somewhere because its meridional magnetic cut flux vanishes. The pressure can overshoot its core value there. To check positivity, choose \(h\le a/4\), \(0\le\chi\le1\), \(0\le-\chi'\le3/h\). For instance convolve a unit-mass uniform density on \([h/4,3h/4]\) with a smooth nonnegative unit-mass mollifier of support radius \(h/16\), and take its decreasing tail as \(\chi\). Then \(-4\le b\le1\). For \(0<\Delta<B_*/4\) the guide remains positive and \(p_0\ge0\) including the return region. The wall plateau is vacuum at \(p=0\). The protected core has \(p_c=(2B_*\Delta+\Delta^2)/(2\mu_0)\).

At \(B_*=5\,\mathrm T\), \(\Delta=0.052\,\mathrm T\) produces \(p_c\simeq207{,}977\,\mathrm{Pa}\). For \(p_c=320435.3268\,\mathrm{Pa}\) the required increment is \(\sqrt{25+2\mu_0p_c}-5\simeq0.07989585\,\mathrm T\). On the actual wall this proportional trace adds \(\Delta |H|/B_*\) in the local parallel direction.

Transfer \(p_0(u)\) to the physical collar and extend its constant plateaux. For fixed \(h/a\), cutoff and Fourier packet, one-cell \(C^2\) convergence of the wall and \(C^1\) convergence of the field in the collar, including the boundary, give

\[
 \|J\times B-\nabla p_0\|_\infty
 \ \le\ C_{h/a}\,\epsilon\,\frac{\Delta(B_*+\Delta)}{\mu_0 a}.           \tag{3}
\]

For this statement the normal-coordinate pullbacks and Euclidean metric must converge in the differentiability orders used for taking one curl. They do so at rate \(O(\epsilon)\) for the fixed smooth wall prescription by normal-coordinate differentiation and fixed-cell smooth Neumann estimates. More explicitly, in nondimensional coordinates \(B-H\) is \(\Delta\) times a bounded operator on the unit guide, obtained by a normal integral, multiplication by the fixed cutoff and one differentiation. The identity \(d(\chi\alpha)=\chi\beta+d\chi\wedge\alpha\) leaves only first derivatives of the guide in its curl. Its \(C^1\) change from the straight profile is \(O_{h/a}(\epsilon\Delta)\). The pulled-back covariant gradient of (2) has the same relative \(O_{h/a}(\epsilon)\) metric error; the straight terms cancel. The estimate has units of \(\mathrm{N\,m^{-3}}\), holds per physical point throughout the device, and vanishes identically on both plateaux. The constant is unevaluated and need not remain bounded as \(h/a\) shrinks. The magnetic tori, rotations and individual pocket dynamics wholly inside the protected region use exactly the original field at launch. No force-balance or stability certificate for the bent equilibrium follows from (3). [Original Neumann field](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Earlier pressure approximation using a Diophantine surface](pressure-continuation.md)

There is a quantitative current cost even on the actual curved domain. Join any smooth wall longitude \(\ell_0\) by inward normals to its copy \(\ell_h\) beyond the transition. Stokes on the intervening ribbon \(S_h\) gives

\[
 \left|\int_{S_h}J\cdot n_{S_h}\,dS\right|
   =|c|\,|\Gamma_H|/\mu_0,\qquad
 \|J\|_\infty\ge |c|\,|\Gamma_H|/(\mu_0|S_h|),
\]

where the parallel longitudes have the same period \(\Gamma_H\) for the closed form \(H^\flat\). For a constant-\(\theta\) longitude, length divided by \(2\pi R_{\rm maj}\) tends to one and \(|S_h|/(2\pi R_{\rm maj}h)\to1\). The lower bound tends to \(\Delta/(\mu_0 h)\). For \(h=0.02\,\mathrm m\) the limiting thresholds are \(2.07\) and \(3.18\,\mathrm{MA\,m^{-2}}\) for the two increments. The corresponding integrated current per unit longitudinal length is \(41.4\) and \(63.6\,\mathrm{kA\,m^{-1}}\). This current runs across a longitudinal ribbon while the electric current through a meridional disk is zero. The construction gives a magnetostatic Ampère current at launch; which particles or conductors can carry it is an additional condition.

## Prescribed parallel strength and current compatibility

Every smooth prescribed tangent increment \(T\) can instead be lifted by the vector potential \(A=u\chi(u)(n\times T)\circ\pi\), with \(\pi\) normal projection. At the wall \(\operatorname{curl}A=(-n)\times(n\times T)=T\). Again the lift is solenoidal, supported in the collar and of zero magnetic cut flux. Its electric normal current is determined **solely by the wall trace**, through \(\mu_0 J_n\,dS=d_\Sigma(B^\flat|_\Sigma)\). Zero current through all meridional cuts with an insulating boundary requires a closed trace of zero meridional period.

For an everywhere parallel boundary field \(B_w=fH_w\), insulation requires \(d_\Sigma f\wedge H_w^\flat=0\). A constant absolute parallel increment has \(f=1+\Delta/|H_w|\). An additive wall magnetic-pressure target has \(|B_w|^2=|H_w|^2+C\), \(C>0\) in \(\mathrm T^2\); its parallel choice gives \(f=\sqrt{1+C/|H_w|^2}\). Both therefore require \(d_\Sigma|H_w|\wedge H_w^\flat=0\). In the N-220 normalized coordinates, \(H_w^\flat=ds+\epsilon d_\Sigma f_1(a,\theta,s)+O(\epsilon^2)\) and \(|H_w|=1+\epsilon\partial_s f_1(a,\theta,s)+O(\epsilon^2)\) in \(C^1\), where \(f_1\) is the first harmonic packet. Its mixed derivative \(\partial_\theta\partial_s f_1(a,\theta,s)\) is not identically zero because a nonzero mixed Fourier mode has no cancellation from another mode at its longitudinal frequency. Thus for all sufficiently small positive amplitudes the parallel choices force a nonzero wall-normal current somewhere. Under an additive strength target, (1) changes by \(C|\Omega|\), since \(\int_\Sigma R n_R=2|\Omega|\). To meet that target with insulation and preserve current neutrality while changing direction requires a wall one-form \(\omega\) with \(d_\Sigma\omega=0,\ \oint_{\rm mer}\omega=0,\ |\omega|_\Sigma^2=|H_w|^2+C\). Existence of this global eikonal solution on the specified wall is open here. [Related boundary Hamilton–Jacobi construction under nondegeneracy hypotheses](https://ems.press/journals/jems/articles/13816001)

## A direction correction that satisfies the horizontal virial exactly

Fix the preceding pressure and proportional collar field \(B^0\). Choose a nonconstant smooth scalar \(\psi\) supported on the outer side of the wall where \(R n_R>0\). Set \(U=\nabla_\Sigma\psi\), and use the vector-potential construction just given with \(T=U\) on a sufficiently thin width \(h_1\le h\); denote its lift by \(L\). Normalize \(\psi\) in metres so \(U,L\) are dimensionless. Set \(B^t=B^0+tL\), where \(t\) is in tesla. Every member is smooth, solenoidal and supported away from the protected interior in its difference from \(H\). Since the added trace is \(t\,d_\Sigma\psi\), all wall periods are unchanged, \(J_n=0\) exactly, the net toroidal electric current remains zero, and the magnetic cut flux stays equal to the original guide's. The added layer may carry a tangential current up to the wall.

Define the signed defect using the right side minus the left side of (1). It is a quadratic polynomial in \(t\) with constant term strictly negative at fixed positive core pressure for small \(\epsilon\). Its quadratic coefficient is exactly

\[
 A_2=\frac12\int_\Sigma R n_R |U|^2\,dS-\int_\Omega L_Z^2\,dV .
\]

The first term is strictly positive. The second is \(O(h_1)\) for the fixed wall and patch, because differentiating \(u\chi(u)(n\times U)\circ\pi\) gives a uniformly bounded amplitude as \(h_1\downarrow0\). Choose \(h_1\) to make \(A_2>0\). The two real roots have opposite signs, so a smooth field solves **this single integrated force condition exactly** with the original protected field and the prescribed pressure.

In the long-device family one may take \(\psi=a\,\eta(\theta)\) with \(\eta\) a fixed smooth nonconstant bump inside \(|\theta|<\pi/3\), present on this outer sector in every cell. For small amplitude \(n_R\) there has a uniform positive lower bound and the integral of \(|U|^2\) is comparable to wall area. At fixed sufficiently small \(h_1/a\), \(A_2/|\Omega|\gtrsim R_{\rm maj}/a\), whereas the absolute constant term per unit volume is bounded by a fixed field-strength squared. The product-of-roots identity bounds the smaller root by \(C\sqrt{a/R_{\rm maj}}\) tesla with dimensional field scales in \(C\), independently of the linear coefficient. Hence the extra field is \(O_L(\epsilon)\) at fixed physical width. Its additional force defect is \(O_{h_1/a}(\epsilon)\) in fixed force units by the product rule and the uniformly bounded \(C^1\) lift. This choice adjusts local direction and wall strength. Other projections of the stress law, force and torque balance, exact pointwise equilibrium, ability to supply the wall trace, kinetic support and stability all require independent tests.

## An annular pressure adjustment closes every affine force and torque test

On the exact N-220 wall choose \(\eta\) **odd** in \(\theta\), nonconstant and supported in the outer sector above. For example take \(\eta(\theta)=\sin\theta\,b(\cos\theta)\) with a smooth bump \(b\) supported where \(\cos\theta>1/2\). Write \(V=|\Omega|\), and denote the field in the preceding construction by \(B^t=B^0+tL\), for both signs of \(t\). Use the unadjusted pressure \(p_0\) to define \(D_h(t)\) as the horizontal defect in (1), and \(D_z(t)\) as the analogous defect for \(X=Z e_Z\):

\[
 D_z(t)=\frac12\int_\Sigma |B^t|^2 Z n_Z\,dS
 -\int_\Omega \left(\mu_0p_0+\tfrac12|B^t|^2-(B^t_Z)^2\right)dV .
\]

By integration by parts, \(D_z(0)=-\mu_0\int_\Omega Z (J^0\times B^0-\nabla p_0)_Z\,dV\). Since \(|Z|\le C a\), (3) implies \(D_z(0)/V=O_h(\epsilon)\) in fixed field-strength-squared units. The bound uses the actual local residual and does not incur a factor \(R_{\rm maj}\). Both the linear and quadratic coefficients of \(D_z/V\) are bounded uniformly in the device length because \(|Z|\le Ca\), \(|\Sigma|/V=O(1/a)\), and \(B^0,L\) are uniformly bounded. Thus

\[
 |D_z(t)|/V \le C_0\epsilon+C_1|t|+C_2t^2
\]

with the corresponding physical units. The horizontal constant \(D_h(0)/V\) stays below a fixed negative threshold at the specified positive core pressure; its magnitude is bounded since it may be computed using the scaled harmonic comparison.

Choose a nonnegative nonzero dimensionless smooth bump \(\phi(u)\) supported strictly in the transition, away from both the nominal core and the outer vacuum plateau, with \(p_0\ge p_{\min}>0\) on its support. Such an open annulus exists by (2). Extend by zero outside the collar. For \(I=\int_\Omega\phi\,dV\) one has \(I/V\ge i_0>0\) at fixed widths in the small-amplitude family, by convergence of the cell Jacobians. Set \(p=p_0+s\phi\), where \(s\) has units Pa. The horizontal and vertical defects change to \(D_h(t)-2\mu_0sI\) and \(D_z(t)-\mu_0sI\). Exactly eliminating \(s\) leaves

\[
                D_h(t)-2D_z(t)=0,\qquad s=D_z(t)/(\mu_0 I).
\]

The constant term of the scalar quadratic divided by \(V\) is strictly negative for sufficiently small \(\epsilon\), and its quadratic coefficient divided by \(V\) is at least \(cR_{\rm maj}/a-O(1)>0\). The latter follows from the outer-sector surface term in \(A_2\) and the bounded vertical coefficient. The real roots have opposite signs. The smaller absolute root obeys \(|t|\le C\sqrt{a/R_{\rm maj}}=O_L(\epsilon)\) in fixed field units, by their product. The displayed bound on \(D_z\) then gives \(|s|=O_{h,L}(\epsilon)\) in fixed pressure units. In particular \(p\) is nonnegative when \(|s|\|\phi\|_\infty<p_{\min}\). Its support and both plateau values, including the prescribed nominal core and zero pressure at the wall, are exactly preserved. Its volume integral may change. The two magnetic-flux and current statements are independent of \(s\). The additional pressure force has norm at most \(|s|\|\nabla\phi\|_\infty\), so the entire force defect still tends to zero at fixed physical widths.

Here these two dilations also suffice for all **Euclidean affine tests**. The axial rotation by \(2\pi/N\) and the proper half-turn \(Q:(X,Y,Z)\mapsto(X,-Y,-Z)\) preserve the actual wall. The former preserves \(H\); the latter reverses it by uniqueness for the nonzero signed longitudinal period. The half-turn sends \((\theta,s_{\rm cell})\) to \((-\theta,-s_{\rm cell})\). Consequently it sends the chosen \(\psi\), its tangent gradient and the lift \(L\) to their negatives, just as it does \(H\). Proper rotations preserve cross product, curl, normal projection, inward distance and the relative flux primitive. Thus \(B^t\) transforms by the same sign as \(H\), while \(p\), the magnetic stress tensor and the scalar wall traction obey the full dihedral symmetry. [Wall generators and signed action on the harmonic field](wall-symmetries.md)

The force-test defect is linear in \(X\) and invariant under this finite group. For an affine test \(X(x)=v+Ax\), replace \(v\) by the average of \(Qv\) over the group and \(A\) by the average of \(QAQ^{-1}\). The first average is zero: the axial rotations leave only a vertical constant, which the half-turn reverses. For \(N\ge3\), commuting with the axial rotation kills the horizontal-vertical blocks and restricts the horizontal block to \(a_1 I+b_1 J\), where \(J\) is the planar quarter-turn. The horizontal half-turn acts as a planar reflection and reverses \(J\), leaving only \(\operatorname{diag}(a_1,a_1,a_2)\). The averaged defect is therefore a linear combination of the two dilations just set to zero. All translations, rigid rotations (including total torque), shears and dilations pass the integrated force test on this **same field and pressure**. Testing arbitrary spatially varying vector fields would be necessary to deduce pointwise equilibrium. The resulting smooth current-neutral states have an \(O_h(\epsilon)\) pointwise residual bound with every affine moment exactly zero.

## Keeping the entire zero-pressure edge current-free

The preceding vector-potential lift permits tangential current inside the zero-pressure plateau. An analytic wall datum makes a genuine vacuum plateau possible on the same prescribed walls. Choose
\[
 \psi=a(\sin\theta+\tfrac12\sin2\theta),\qquad
 \Delta_{\rm Eucl}\Phi=0,\quad \Phi|_\Sigma=\psi,\quad \partial_n\Phi|_\Sigma=0.
\]
Solve this Cauchy problem only near the wall. To see that its width can be chosen uniformly, use the one-cell radial graph coordinate \(v=W(\theta,s)-r\). Regard \(\epsilon\) and the bend \(\kappa\) temporarily as independent real parameters near zero. The fixed finite Fourier graph and the metric \(dr^2+r^2d\theta^2+(1+\kappa r\cos\theta)^2ds^2\) have jointly analytic coefficients there. The coefficient of \(\Phi_{vv}\) is \(g^{vv}=|\nabla v|^2\ge1\) at the real wall. Neumann data give \(\Phi_v=-(g^{v\theta}\psi_\theta+g^{vs}\psi_s)/g^{vv}\) at \(v=0\). Apply Cauchy–Kowalevski with the two parameters as additional tangential variables, which the equation does not differentiate. A finite cover of the compact \((\theta,s)\) cell at parameter zero, followed by uniqueness on overlaps, gives a single periodic analytic solution on a common smaller product collar and parameter neighborhood. The physical relation \(\kappa=1/\lceil L\epsilon^{-2}\rceil\) can now be imposed. Graph distance and normal distance are uniformly comparable there. Derivatives through any fixed finite order are uniformly bounded on a still smaller collar. This proves a positive, unevaluated physical width for the packet; a particular required width in centimetres would need its own estimate. [Cauchy–Kowalevski theorem](https://www.cambridge.org/core/books/abs/partial-differential-equations/cauchykovalevsky-theorem-and-its-generalization/AA499BFA0C523D2A3A4559D9BA78DC80)

Fix the common layer width \(h\) inside that analytic collar and below the protected-set clearance. Apply the relative-primitive construction to \(\iota_{\nabla\Phi}dV\), with the **same** cutoff \(\chi\) as in (2), to obtain the dimensionless lift \(L\). Thus \(L=\nabla\Phi\) wherever \(\chi\) is identically one and \(L=0\) past the transition. The part with \(p_0=0\) is precisely the outer plateau: where \(\chi<1\), (2) and \(\chi'\le0\) give \(b\le\chi<1\) and \(p_0>0\). The pressure adjustment is supported where \(p_0\ge p_{\min}\). Consequently **throughout the zero-pressure plateau** \(B^t=(1+c)H+t\nabla\Phi\) is curl-free and divergence-free. The current vanishes there, including on the material, and on the protected core. It is smooth through both ends of the transition. The lift has zero magnetic cut flux, and its single-valued potential leaves all wall circulation periods invariant. Uniqueness of the collar solution gives the same odd half-turn and even cell-rotation symmetry as the boundary datum.

This analytic \(\psi\) acts around the whole poloidal circle. Its **signed** outboard work suffices: in the straight limit \(U=\nabla_\Sigma\psi=(\cos\theta+\cos2\theta)e_\theta\) and \(\int_0^{2\pi}\cos\theta(\cos\theta+\cos2\theta)^2\,d\theta=\pi\). It follows by cellwise convergence that the surface term of \(A_2/V\), divided by \(R_{\rm maj}/a\), tends to \(1/2\). The bulk term and both vertical coefficients remain bounded at fixed \(h\). The same quadratic and pressure adjustment therefore give all affine tests exactly, preserve zero total toroidal plasma current and the protected field, and have the stated \(O_h(\epsilon)\) local force bound on this vacuum-collar version.
