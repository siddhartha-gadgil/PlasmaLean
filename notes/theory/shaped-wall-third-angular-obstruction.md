# Third reflection excludes a single narrow grazing correction

| Field | Value |
| --- | --- |
| ID | N-453 |
| Kind | Third classical reflection obstruction at a strictly convex material point |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 shaped magnetic wall, N-443 curvature condition, N-447 notched material, N-450 angular susceptibility |
| Requires | The smooth N-447 two-band initial preparation through its first two normal derivatives, each corrected angular profile flat near grazing and with one change from increasing to decreasing at absolute normal cosine below one half. The field is the stated harmonic launch, with zero electric field, zero initial charge and current, constant initial matched BGK rate, specular material and sufficiently regular momentum integrals. |
| Produces | Incompatibility of third differentiated reflection with the second time derivative of scalar force balance for these data, even with free higher normal derivatives. A three-coefficient geometric condition for general flat angular profiles, and a positive two-scale local angular repair of the scalar test at one point. |
| Status | Lean verifies the transport and angular algebra, principal curvature coefficients, signed integral comparison, strict obstruction and the two-scale linear system. The kinetic differentiation and surface identities, compact support argument and two-scale limiting construction are manuscript derivations. |
| Last updated | 21 December 2026 |

The positive two-band preparation in N-447 passes two derivatives of both scalar force balance and specular reflection. **The next reflection condition fails for the centered angular profiles corrected with one narrow flat notch.** The test applies at ignition on the actual compact wall. It uses the measured second kinetic time derivative on the wall, even if one is free to redesign the third and higher normal derivatives inside the gas. It requires classical compatibility through the initial corner. [Second-order preparation](shaped-wall-grazing-notch.md) · [Angular sensitivity](shaped-wall-material-angular-resolution.md) · [Lean proofs](../../PlasmaLean/Design/ThirdAngularObstruction.lean)

## What the second kinetic derivative fixes

Use N-447's inward distance \(z\), normal \(N\), shape operator \(B=\nabla_T N\), trace \(\kappa\), Gaussian curvature \(G=\det B\), and magnetic guide \(H\). Here \(B\) denotes geometry. At a fixed species and radius \(r>0\) write \(V=|v_s|\), \(u=\omega\cdot N\), \(t=\omega-uN\). The launch streaming plus magnetic operator divided by \(V\) is \(u\partial_z+T_z\), where \(T_z\) differentiates tangentially at fixed Cartesian momentum in direction \(t\) and rotates \(\omega\) with velocity \((q_s/r)\omega\times H\). Put \(T=T_0\),
\[
 L=(q_s/r)H\times N,\qquad K=T u=B[t,t]+L\cdot t.
\]
All material expressions use \(H\cdot N=0\). A prime on spatial coefficients denotes the normal derivative along the ray. Since \(B_z=B(I+zB)^{-1}\), \(K'=-B^2[t,t]+L'\cdot t\).

For one radial factor of the initial gas write \(A(u)\) for its even angular profile, suppressing the nonnegative radial multiplier. Write \(g=A'/u\), zero on its grazing plateau, and \(J_j(A)=\int_{-1}^1 u^j(1-u^2)g(u)\,du\) for \(j=-2,0,2\). N-447 enforces \(J_0=0\) for each factor. The initial normal slope has even part \(S=-gK\). The extra inflow slope \(O\) is odd, zonal, homogeneous along the wall in these coordinates, and \(uO\) is a radial multiple of N-447's two-band function with \(J_0(uO)=0\). The second normal derivative is odd under normal reflection. This last property includes the quadratic correction of N-447 and the second derivative of the inflow amplitude. We work linearly, summing the radial factors and treating the inflow separately.

Let \(f_i=\partial_t^i f|_{t=0}\), using time in this subscript. At the wall \(f_1=\nu_0(M-f_0)-VuO\), where \(M\) is the matched target. This is even and zonal, with \(J_0(f_1)=0\). The wall value of \(M_t\) vanishes since count and total energy derivatives vanish by the launch flux conditions, and the differentiated total momentum vanishes by the zonal even trace. The initial target is constant throughout the collar. Differentiating the kinetic equation in \(z\) gives
\[
 (\partial_N f_1)_{\rm odd}=-V P-\nu_0 O,\qquad
 P=A'K'+(TS)_{\rm odd}.
\]
In this formula \(u\partial_z^2 f_0\) and \(TO\) are even. The odd part of \(TK\) is \(-u(2Bt+L)\cdot(Bt+L)\). Indeed the tangential projection of \(Tt\) is \(-u(Bt+L)\) at the wall, while covariant derivatives of \(B,L\) along \(t\) give even terms. Thus
\[
 P=ug\{B^2[t,t]+(L'+3BL)\cdot t+|L|^2\}-g'K^2.
\]
Here \(g'\) is the pitch derivative. Both \(P\) and \(g\) vanish on a common open grazing band.

Second reflection gives \((\partial_N f_1)_{\rm even}=S[f_1]\), canceling \(Tf_1\) in the wall value of \(f_2\). Since the first field derivatives vanish, the result is
\[
 f_2=V^2uP+\nu_0 VuO+\nu_t(M-f_0)-\nu_0 f_1
\]
with the first term summed over the initial angular factors. All terms after the first have zero \(J_0\) and are zonal. The coefficient \(\nu_t\) may vary along the wall. Tangential variation of a scalar coefficient times an even zonal profile gives a reflection-even streaming term, so only the pitch derivative enters the reflection-odd equation.

## The nonzonal term and its pressure slope

The third reflection test sets the odd part of \(f_3\) to zero. The second field derivatives vanish on the wall since \(E_t=0\) throughout the launch collar and \(j_t=0\) at the wall. The twice differentiated matched collision source is even there: the normal momentum and its first two time derivatives vanish by the first two specular conditions, and the matched target respects that parity. At \(u\ne0\) the required even normal slope of \(f_2\) is therefore \(-(Tf_2)_{\rm odd}/u\). Integrating the zonal terms gives zero by \(J_0=0\) and tangential reversal. For the other term the polar integral, apart from \(V^2\) and the overall minus sign, is
\[
 I=\frac1{2\pi}\int_{S^2}\frac{T(uP)}{u}\,d\omega
   =\frac1{2\pi}\int_{S^2}(\kappa u+K/u)P\,d\omega.
\]
The odd integrand discarded by taking the full integral averages to zero, and the plateau avoids any singular division. To check the second equality **pointwise in the surface location**, the rotation generator integrates to zero on the sphere. The streaming contribution to \(\int TP\) is \(\operatorname{div}_T\int tP+\kappa\int uP\), since \(\operatorname{div}_T t=-\kappa u\) at fixed Cartesian \(\omega\). The vector integral vanishes identically by oddness of \(P\) in \(u\). This removes its entire surface divergence, including derivatives of the magnetic and geometric coefficients.

Write \(x=u^2,\ w=1-x,\ t=\sqrt w\,e\), with \(e\) a unit tangent vector of uniform azimuth. Denote its average by brackets. Set \(a=B[e,e],\ c=B^2[e,e],\ d=L\cdot e,\ f=(L'+3BL)\cdot e\). Integrate the term \(-g'(\kappa uK^2+K^3/u)\) by parts in \(u\) after azimuthal averaging. The endpoints have \(K=0\). At zero the plateau gives no boundary term. Using \(|L|^2=2\langle d^2\rangle\), the resulting coefficient of \(g\) is the azimuthal average of
\[
\begin{split}
 &\kappa x(wc+2d^2)+w^2ac+wa|L|^2+wdf\\
 &+\kappa(w^2-4xw)a^2+\kappa(w-2x)d^2
 -(6w^2+w^3/x)a^3-3(4w+w^2/x)ad^2\\
 &=w\left[ac+a|L|^2-9ad^2+df+\kappa(a^2+d^2)-4a^3
   +x(\kappa c-ac-5\kappa a^2+5a^3)-(a^3+3ad^2)/x\right].
\end{split}
\]
All terms independent of \(x\) in the bracket integrate to zero by \(J_0=0\). In particular this removes the normal derivative of the magnetic field. Since \(c=\kappa a-G\), the first three azimuthal moments of \(a\) are \(\kappa/2,(3\kappa^2-4G)/8,\kappa(5\kappa^2-12G)/16\), by integration in principal axes. This gives
\[
 \boxed{I=C J_{-2}(A)+D J_2(A)},\qquad
 C=-\frac{\kappa(5\kappa^2-12G)}{16}
   -\frac38(\kappa |L|^2+2B[L,L]),\qquad
 D=-\frac{\kappa(3\kappa^2+20G)}{16}.
\]
The full slope \(\partial_N p_{tt}\) is minus the sum of \(I\) weighted by \(2\pi r^2 (rV/3)V^2\) times the radial multiplier and integrated in \(r\). The two curvatures and the magnetic factor have dimensions of inverse length, so that the result has pressure per length per time squared. The constraint involves only three fixed integrated moments, since the magnetic part of \(C\) separates with radial multiplier \(q_s^2/r^2\). [Curvature convention and signed radial moments](shaped-wall-inflow-pressure-layer.md)

## A strictly convex point rules out a single notch

At a point of maximal distance from any fixed interior center, the smooth enclosing sphere touches the compact wall. The second derivative of squared distance along surface geodesics gives \(B\le-I/R\) for the inward normal and supporting sphere radius \(R\). Write the eigenvalues of \(B\) as \(-p,-q\) with \(p,q>0\). The magnetic contribution to \(C\) is nonnegative. Its geometric contribution is strictly positive and \(0<D\le4C\), since \(4(5\kappa^2-12G)-(3\kappa^2+20G)=17(p-q)^2\).

For the centered, flat-at-grazing profiles of N-447 choose the decreasing cutoff of the notch within the flat part of the original belt, with support below \(1/2\) in absolute pitch. Thus \(y=(1-u^2)g\) is nonnegative inside \(|u|\le\sqrt{\tau}\) and nonpositive outside, for some \(0<\tau<1/4\). The notch restores \(J_0=\int y=0\). For any nonconstant such factor, \(J_2<0\) by strict sign on open subsets away from the crossing. From \((\tau-x)y\ge0\) and \(0<x\le1\),
\[
          -J_2=\int(\tau-x)y\le\int(\tau-x)y/x=\tau J_{-2}.
\]
Consequently \(I>0\) on each nonconstant factor. Every radial factor contributes zero or a positive quantity, and the occupied anisotropic high shell supplies a strictly positive integral. The forced slope is strictly negative. Scalar equilibrium through the second time derivative requires \(\nabla p_{tt}=0\) because the harmonic launch has \(B_{\rm magnetic,t}=B_{\rm magnetic,tt}=0\) throughout the collar. This contradiction excludes a third-order classical specular continuation satisfying that force balance. The obstruction persists for arbitrary smooth changes starting at order \(z^3\) that retain the stated launch moments and field conditions. Those changes preserve the wall trace \(f_2\) and its tangential derivatives. Altering the even part of the second normal derivative can change the argument.

## A repair of this scalar condition at one point

Fix one point and one compact anisotropic radial band away from zero, so \(C>0\) and \(D/C\) stays bounded at the strictly convex point. For a positive even profile \(A\) constant near zero, take a smooth even bump \(U\) equal to one near zero, nonincreasing for \(u>0\) and supported on \([-1,1]\). Add signed multiples of \(U(u/\sigma)\) and \(U(u/(2\sigma))\). Enforce both \(J_0=0\) and \(J_{-2}+(D/C)J_2=0\) on the modified profile. For scale \(s\), the two rows of its response column are
\[
       s^{-1}a_0+O(s),\qquad s^{-3}a_{-2}+O(s^{-1}),
 \quad a_j=\int_{-1}^1 v^{j-1}U'(v)\,dv<0\quad(j=0,-2).
\]
The determinant is \((-3/8)a_0a_{-2}\sigma^{-4}+O(\sigma^{-2})\). The resulting amplitudes are \(O(\sigma)\) uniformly on that radial band. They depend smoothly on the radial parameter. For small positive \(\sigma\) the strict angular floor remains positive. Renormalizing to the original angular integral preserves both homogeneous equations and the radial measurements. The candidate stays flat near grazing, and the corrections can be made small in the material power measurement. It meets this single scalar condition at the selected point. The geometry at another point generally changes \(D/C\). Higher pointwise reflection and a common force-balanced trajectory still require independent tests. [Original angular construction](shaped-wall-grazing-notch.md)
