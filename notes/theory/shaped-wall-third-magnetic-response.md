# The third magnetic derivative excludes the two-band launch

| Field | Value |
| --- | --- |
| ID | N-452 |
| Kind | Boundary current calculation, Fourier obstruction and a mixed-stress correction |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 prescribed wall and harmonic guide, N-417 launch populations, N-443 kinetic current response, N-447 two-band collar |
| Requires | The explicit N-447 two-band preparation with sufficiently close smoothing of the stated cold belts, a fixed species split of the pressure flux, the weak N-220 degree-five shape at any physical dilation and smooth kinetic–Maxwell evolution through the indicated derivatives. |
| Produces | Failure of third-order scalar force balance for this preparation for every choice of the third pressure derivative. A mixed covariance of cubic order in depth removes the particular boundary obstruction. |
| Status | Lean verifies the anisotropy estimates, principal curvature algebra, both projected mode signs and persistence of the determinant. The physical current, surface derivatives, Fourier identification and realization of the correction are manuscript calculations. |
| Last updated | 21 December 2026 |

The two-band cold launch passes the first two differentiated tests at the actual material. Its current begins changing in the gas. The resulting magnetic force at third order in time has nonzero curl even at the boundary. **No scalar pressure history can balance that force** on any positive interval beginning at ignition, with the regularity and launch specified here. The calculation also locates a free third normal derivative of the particle distribution that can remove this test. [Two-band launch](shaped-wall-grazing-notch.md) · [Current equation](shaped-wall-inflow-pressure-layer.md) · [Lean reductions](../../PlasmaLean/Design/ThirdMagneticResponse.lean)

## A tangential vector determined at the wall

Let \(z\) be inward distance, \(N=\nabla z\), \(L=\nabla_T N\), \(\kappa=\operatorname{tr}L\), \(s_2=\operatorname{tr}(L^2)\), \(Jv=N\times v\), and \(H\) the initial harmonic field. Let \(j_1=\partial_t j(0)\) be the derivative of the true conduction current. Initially \(E=E_t=B_t=B_{tt}=0\) on the collar, so \(E_{tt}=-j_1/\epsilon_0\), \(B_{ttt}=\operatorname{curl}j_1/\epsilon_0\). Set \(X=\operatorname{curl}\operatorname{curl}j_1\). Differentiating scalar force balance three times gives
\[
             \mu_0\epsilon_0\nabla p_{ttt}=X\times H .
\]
Taking a spatial curl gives \([H,X]=0\) since both fields are solenoidal. This test needs commuting spatial and time derivatives, or the smooth initial expression for \(X\) and the distributional curl of the differentiated pressure equation. Both \(H\) and \(X\) are tangent at the wall, as shown below for \(X\). Their bracket there is intrinsic to the material, so neither the third pressure derivative nor an extension of \(X\) outside the vessel enters the test.

Use the charge-weighted velocity covariance \(\Sigma=\sum_s q_s\int v_s\otimes v_s f_s\,d^3p\). Write \(V=\det(I+zL)\) and \(P(z)=\int_0^z V(y,u)\,du/V(y,z)\), with the division outside the integral. The N-443 first current identity for the constant split \(F_s=-a_s P N\) gives
\[
 j_1=-\operatorname{div}\Sigma+gP JH(y,z),\qquad
 g=\frac{3}{c^2}\sum_s q_s^2 a_s/m_s^2 .
\]
The momentum, particle flux and matched tilt vanish at launch, which removes the BGK current source. The coefficient \(g\) may vanish. Extend tangent vectors by parallel translation along each normal ray. For the precise N-447 data,
\[
 \Sigma=aI+bN\otimes N+z(c_1N\otimes N+d)
       +\tfrac12 z^2(N\otimes U+U\otimes N),\qquad
 c_1=-b\kappa,\quad d=\tfrac b4(\kappa I_T+2L).
\]
Here \(a,b\) are constants, \(U\) is tangent and \(d\) acts tangentially. The signed two-band flux term is odd under full momentum reversal and contributes zero. The quadratic correction is odd in the normal velocity and contributes only the displayed mixed entries. To compute the linear term on a shell with angular factor \(A(u)\), \(u=\omega\cdot N\), its contribution to \(b\) has angular multiplier \(\pi\int(3u^2-1)A\,du\) on \([-1,1]\). Integration by parts gives \(\int u(1-u^2)A'=\int(3u^2-1)A\). The zero curvature moment \(\int(1-u^2)A'/u=0\) gives \(\int(1-u^2)^2 A'/u=-\int(3u^2-1)A\). The tangent fourth angular moment has factor \(\pi/4\) times the sum of the three pairings of tangent indices. These yield \(c_1,d\). The magnetic part of the even slope integrates to zero against the second velocity tensor by full reversal.

The wall value of \(j_1\) is zero since the first kinetic time derivative there is even and zonal. Also \((\partial_N j_1)_T=0\). Indeed the even normal slope of that time derivative is the N-447 prescribed slope applied to the differentiated wall trace, whose curvature moment vanishes at each radius. Its tangential vector integral vanishes by the same angular identity, and the odd normal slope contributes zero. Thus all tangential derivatives of \(j_1\) and the tangential part of its normal derivative vanish. Consequently \(\operatorname{curl} j_1=0\) on the wall, \(X\cdot N=0\), and
\[
 X_T=\nabla_T\alpha-\beta,\qquad
 \alpha=\partial_N(j_1\cdot N),\qquad \beta=(\partial_N^2 j_1)_T .
\]
This follows from \(\operatorname{curl}\operatorname{curl}=\nabla\operatorname{div}-\Delta\) on Cartesian components, since the wall value of \(j_1\) vanishes and the curvature contribution to the Laplacian is purely normal.

## Differentiate the actual parallel surfaces

Put \(L_z=L(I+zL)^{-1}\), \(\kappa_z=\operatorname{tr}L_z\). The normal divergence of the covariance is
\[
 c_1+(b+zc_1)\kappa_z-z\,d:L_z+\tfrac12z^2\operatorname{div}_{T,z}U .
\]
Its tangential divergence is \(z\operatorname{div}_{T,z}d+zU+\tfrac12z^2(\kappa_z I_T+L_z)U\). In an orthonormal principal frame the derivative in each tangent direction acquires the factor \((1+zk_i)^{-1}\) under parallel continuation. Codazzi symmetry gives \(\sum_i k_i\nabla_i L_{ij}=\partial_j s_2/2\). Hence
\[
 \operatorname{div}_{T,z}d=\tfrac b4[3\nabla_T\kappa-z(L\nabla_T\kappa+\nabla_T s_2)]+O(z^2).
\]
Harmonic tangency implies \((\partial_N H)_T=-LH\) by symmetry of \(\nabla H\). Substituting \(P=z-\kappa z^2/2+O(z^3)\) gives
\[
\begin{aligned}
 U&=-3b\nabla_T\kappa/4+gJH,\\
 \alpha&=b(3s_2/2+5\kappa^2/4),\\
 \beta&=\tfrac b2(L\nabla_T\kappa+\nabla_T s_2)-(\kappa I_T+L)U-g(\kappa JH+2JLH).
\end{aligned}
\]
The first equality uses the vanishing tangential normal derivative of \(j_1\). With \(LJ+JL=\kappa J\), the boundary test becomes
\[
 X=bY+gZ,\qquad
 Y=\nabla_Ts_2+\tfrac14(7\kappa I_T-5L)\nabla_T\kappa,\qquad
 Z=J(3\kappa I_T+L)H .
\]

## Two independent projections on the prescribed material

Use unit minor radius and unit leading field in the N-220 cell with coordinates \(\theta,s\). Physical dilation and field scaling only multiply the two bracket columns by nonzero constants. Use the quarter turn with \(Je_s=e_\theta\) in the limiting orthonormal frame, absorbing a possible overall orientation sign into \(g\). Bending contributes at order \(\epsilon^2\). The wall radius is \(1+\epsilon h+O(\epsilon^2)\), and the field potential in the straight frame is \(s+\epsilon f+O(\epsilon^2)\). In the wall coordinate basis the contravariant components are \(H^\theta=\epsilon f_\theta+O(\epsilon^2)\), \(H^s=1+\epsilon f_s+O(\epsilon^2)\). These expansions hold through the finite derivative orders used here by the fixed smooth graph and pulled-back Neumann estimates of N-220. [Prescribed cell and field](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Fixed packet](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

At first order the inward normal is \(-e_r+\epsilon(h_\theta e_\theta+h_s e_s)\). In the orthonormal tangent frame the zeroth shape matrix is \(\operatorname{diag}(-1,0)\), with first variation \(\nabla^2 h+\operatorname{diag}(h,0)\). Consequently \(\delta\kappa=(\Delta+1)h\), \(\delta s_2=-2(h+h_{\theta\theta})\). The zeroth field \(Y\) vanishes, and \(Z\) has coordinate components \((-3,0)\). Its first component variation is \(3h+3\delta\kappa+h_{ss}-3f_s\), including the coordinate length correction \(3h\). Therefore
\[
 \delta[H,Y]^s=\partial_{ss}[\delta s_2-7\delta\kappa/4],\qquad
 \delta[H,Z]^\theta=6h_s+3h_{\theta\theta s}+4h_{sss}-3f_{ss}+3f_{\theta\theta}.
\]
For the specified packet \(h\) is a sum of cosines, \(f\) a sum of sines. The \(Y\) bracket has only cosines to first order, since both components differentiate a scalar variation twice. The \(Z\) bracket has only sines, since both component variations of \(Z\) are cosine series and the zeroth data are constant.

Select a nonzero second azimuthal harmonic \(f=A\sin(2\theta-ns)\) at the wall. One exists since the interpolation system for \(c_{2,0}\) matches a nonzero value row. Write \(h=H_0\cos(2\theta-ns)\) for that mode. The graph condition \(h_s=f_r\) gives \(R=nH_0/A=nI'_2(n)/I_2(n)\ge2\) by the positive radial series. The two displayed bracket projections onto cosine and sine have respective first-order coefficients
\[
 -n^2[6+7(3+n^2)/4]H_0,\qquad
 A[(-6-4n^2)R+3(n^2-4)] .
\]
The last bracket is at most \(-24-5n^2\). Both diagonal entries are nonzero, while the off-diagonal projections vanish at this order. After dividing each column by \(\epsilon\), the projected determinant has a nonzero limit. For every sufficiently weak positive shape it follows that \([H,X]=0\) requires **both** \(b=0\) and \(g=0\), uniformly over the relative scaling of the two terms.

## The actual charged anisotropy and a way to change the boundary test

Measure \(b\) in units \(e_{\rm charge} n e_{\rm V}/m_e\), where \(e_{\rm V}\) converts one eV to joules. Electrons contribute their tangent-minus-normal velocity variance with a positive sign. In the unsmoothed N-417 cold fill with logarithmic length three, \(r_0>4.7\times10^{-27}\ {\rm kg\,m/s}\), so \(K_0>7\times10^{-5}\) eV. The band \(2r_0\le r\le4r_0\) has count fraction \(3\log(2)/10>0.2\) and \(|u|\le1/8\). Its azimuthally averaged directional difference \((1-3u^2)/2\) exceeds 0.47. The speed squared in electron energy units is at least \(8K_0/1.0061^2\). All other centered belts add nonnegative anisotropy. More than 99% of the electron count is cold since the high component has \(\gamma\ge1000\) and full-count pressure per particle above \(10^8\) eV. For D the opposing contribution is at most \((3/2)(0.004+50/1000)/3600\), by the cold pressure bound, high-shell Lorentz factor and the mass ratio. Thus \(b>2.8\times10^{-5}\) in these units before smoothing. All the N-447 smoothing, positive floors, notches and retuning can be taken sufficiently small to keep \(b>0\). This proves the third-order exclusion for this actual family, even with perfect magnetic cancellation of the pressure counterflows. [Belt populations and energy weights](shaped-wall-conservative-edge-trace.md)

The exclusion identifies a specific way to alter the preparation. Add a term of order \(z^3/6\) in a compact positive radial band of one species, with angular dependence \(u(\omega_T\cdot A(y))\chi(u^2)\). Here \(\chi\) is smooth, nonnegative, nonzero on a band separated from grazing and the poles. All radial scalar and first vector moments vanish by the two reflection parities. The only covariance entries are the mixed ones. Their common multiplier is a nonzero signed radial integral times \(\pi\int u^2(1-u^2)\chi(u^2)\,du\), so normalize to give exactly \(z^3(N\otimes A+A\otimes N)/6\) in \(\Sigma\). Positivity and electron occupation persist after shrinking the compact collar. This changes \(\beta\) by \(-A\) and leaves \(\alpha\) fixed. Taking \(A=-X\) cancels the entire wall vector and its intrinsic bracket. The second normal data at the material are unchanged. If needed the N-447 choice of \(\nu_t\) can be recomputed in the collar to maintain \(p_{tt}\). The correction removes only this boundary test. A full third-order solution requires the interior magnetic force to be a gradient and the differentiated kinetic and conductor conditions to hold as well.
