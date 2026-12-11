# A second grazing compatibility excludes the repaired two-lobe launch

| Field | Value |
|---|---|
| ID | N-373 |
| Kind | Time-dependent boundary compatibility, energy elimination and curved-wall kinetic exclusion |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 material and guide, N-362 reflected transport, N-366 grazing geometry, N-369 repaired rotation families |
| Requires | A fixed sufficiently weak N-220 device, its actual guide as the stationary magnetic wall trace, zero electric field and kinetic source on the tested gas-side collar and occupied shell, and a classical specular history smooth through grazing. The angular launch is prescribed at only one instant. |
| Produces | The repaired two-lobe launch at every finite positive degree and in every laboratory orientation cannot be a time slice or smooth initial endpoint of such a pulse. The later angular shape and all interior modes are unrestricted. |
| Status | Manuscript derivations of curved transport and actual tangent-direction coverage. Lean checks jet elimination, analytic continuation on the angular covering space, the native lobe test and the contradiction on a bounded trajectory. |
| Last updated | 11 December 2026 |

N-369 gives a smooth preparation with nominal pressure, sub-cap material incidence and zero first normal scalar force error. The repaired angular law still fails **kinetic continuation itself** on the original sufficiently weak shaped wall. The contradiction uses a single species with a nonempty interval of occupied radii and applies to any positive duration. A smooth self-consistent interior magnetic field with the same material trace obeys the same test. [Repaired preparation](shaped-wall-rotation-orbits.md) · [First pressure derivative](shaped-wall-convex-angular-pressure.md)

## Which normal derivatives a future angular law can change

Let \(s\) denote outward signed distance, \(W=\{s=0\}\), \(n=\nabla s\), and \(S=Dn|_{TW}\). Fix momentum radius \(r>0\), charge \(q\), \(g=q/r\) and speed \(V=V(r)>0\). An arclength-parametrized characteristic has position derivative \(\omega\) and angular derivative \(g\omega\times B\). Near grazing use
\[
 \omega=zv+un,\qquad z=\sqrt{1-u^2},\qquad |v|=1,\quad v\in T_yW,\quad Jv=n\times v .
\]
Identify tangent vectors along each normal ray by ambient parallel translation. On the unit tangent bundle \(UW\), let \(X,Y\) be the intrinsic horizontal lifts along \(v,Jv\), and \(Z\) the derivative rotating \(v\) toward \(Jv\). Write
\[
 k=\langle Sv,v\rangle,\quad l=\langle Sv,Jv\rangle,\quad b=B\cdot Jv,\quad
 m=B\cdot v,\quad a=k+gb.
\]
Thus \(a\) is the signed normal acceleration at exact grazing. The scalar \(b\) denotes a transverse magnetic component, while \(\widehat b=B/|B|\) below denotes the unit guide.

Use subscripts \(s\) for the corresponding quantities on the parallel surface \(W_s\), and \(B_n=B\cdot n\). Relative to the fixed \(UW\), \(X_s\) is the horizontal lift of \((I+sS)^{-1}v\). Indeed the differential of normal projection sends \(v\) to this vector, and ordinary parallel transport on the offset surface has only normal ambient derivative of \(v\), making it parallel on the base along the projected path as well. Consequently \(X_0=X\) and \(\partial_sX_s|_0=-kX-lY\). On a momentum shell the full arclength transport operator in these coordinates is
\[
 {\cal L}=V^{-1}\partial_t+u\partial_s+zX_s+
 (z^2k_s+gz b_s)\partial_u+
 \big[u(gm_s/z-l_s)-gB_n\big]Z .                                           \tag{1}
\]
Differentiate \(u=\omega\cdot n\) to obtain its coefficient. For the \(Z\) coefficient take the \(Jv\) component of the derivative of \(zv=\omega-un\) and divide by \(z\). The magnetic term gives \(gu m_s/z-gB_n\) and the derivative of the normal gives \(-u l_s\). This accounts for the changing tangent frame.

At the stationary material, the angular trace is specular at every time. Write it as \(f|_W=h_0(t,y,v)+u^2 h_2(t,y,v)+O(u^4)\). Its first normal gas derivative need not be specular. Write \(f_s|_W=g_0+u g_1+O(u^2)\). Put \(D=V^{-1}\partial_t+X,\ c=gm-l\). At the wall \(B_n=0\), so the coefficients of \(u^0,u^1,u^2\) in \({\cal L}f=0\) give, in order,
\[
 Dh_0=0,\qquad g_0=-2ah_2-cZh_0,\qquad g_1=-Dh_2+\tfrac12 Xh_0.            \tag{2}
\]
The odd term \(g_1\) is not assigned at launch: the future time derivative of \(h_2\) can affect it. Differentiate \({\cal L}f=0\) in \(s\) at fixed framed direction and set \(s=u=0\). The free derivative \(f_{ss}\) is multiplied by \(u\), and the normal derivative of the angular acceleration multiplies \(\partial_uf|_0=0\). The remaining terms are exactly
\[
 Dg_0+a g_1-kXh_0-lYh_0-g(\partial_n B_n)Zh_0=0.                          \tag{3}
\]
Now \([Z,X]=Y\), giving \(D(Zh_0)=-Yh_0\). The stationary trace gives \(Da=Xa,\ Dc=Xc\). Solenoidality and \(B_n=0\) give \(\partial_n B_n=-\operatorname{div}_W B\). No normal derivative of the tangential magnetic field enters. Also \(Za=2l-gm\); Euclidean Codazzi and the magnetic divergence relation give
\[
 -Xc-g\partial_n B_n=(\nabla_v S)(v,Jv)+g\langle\nabla_{Jv}B,Jv\rangle=Ya .
\]
Substituting (2) in (3) yields the second boundary compatibility
\[
 3aDh_2+2(Xa)h_2=(a/2-k)Xh_0-(Za)Yh_0+(Ya)Zh_0.                          \tag{4}
\]
For an unmagnetized sphere it reduces to \(Dh_2=-Xh_0/6\), agreeing with the first correction in the exact arc-to-chord length ratio \(\arcsin(u)/u\). For a constant grazing value it is the N-366 pitch transport law. When \(a\ne0\), (4) fixes the future time slope of \(h_2\). When \(a=0\), that slope disappears and the remaining equation tests only launch data. [Earlier short-flight calculation](shaped-wall-glancing-pitch-rigidity.md)

## Using a real interval of occupied momenta

Fix the launch time. Subtract any homogeneous isotropic radial background, which solves the zero-electric-field magnetic Vlasov equation for every smooth \(B\). Divide by the shell's positive radial multiplier on an open radius interval. Then its launch coefficients \(h_0,h_2\) are independent of radius while \(g=q/r\) varies over an open interval. No such factorization at later times is required.

There is a nonempty open subset of \(UW\) where \(b\ne0\) and \(g=-k/b\) lies in the physical interval. The actual weak N-220 wall has \(k(\widehat b,\widehat b)<0\) somewhere: in minor-length units it is \(-\epsilon h_{\sigma\sigma}+O(\epsilon^2)\), since the mixed curvature and the guide's meridional tilt are both \(O(\epsilon)\). The fixed, nonzero graph coefficient has both signs of \(h_{\sigma\sigma}\). At this point the large meridional principal curvature is positive. For any interior value of \(g\), \(a<0\) at \(\pm\widehat b\), while one of the two strongly curved directions has \(a>0\) by choosing the sign of its magnetic summand. An intermediate direction has \(a=0\) and \(b\ne0\). Continuity of \(-k/b\) then gives the open subset, without an assumption on root multiplicities. [Actual wall curvature and Fourier data](shaped-wall-convex-angular-pressure.md)

On this open set multiply (4) by \(b\) and use \(g=-k/b\):
\[
 2(bXk-kXb)h_2+bkXh_0+(bZk-kZb)Yh_0-(bYk-kYb)Zh_0=0 .                  \tag{5}
\]
All its terms are real analytic throughout \(UW\). They involve only material geometry, the actual analytic harmonic guide **trace**, and the prescribed launch angular law. The rational expression defining the repaired lobe has a strictly positive denominator at every normal. No analyticity of its radial multiplier, the unknown normal gas derivatives, the self-consistent field away from the wall, or the subsequent time evolution enters. In the actual angular covering \((\theta,\sigma,\psi)\in\mathbb R^3\), \(v=\cos\psi\,\widehat b+\sin\psi\,J\widehat b\). The identity principle on this connected covering space extends (5) to every wall point and direction.

Set \(v=\widehat b\), where \(b=0,\ Zb=-|B|,\ Xb=\langle\nabla_{\widehat b}B,J\widehat b\rangle\), and \(Yb=\langle\nabla_{J\widehat b}B,J\widehat b\rangle\). Cancel \(k(\widehat b,\widehat b)\) where it is nonzero, then extend the resulting analytic equality across the wall by the same identity principle. With \(\tau=J\widehat b,\ \kappa_g=\langle\nabla_{\widehat b}\widehat b,\tau\rangle\), put \(U(y)=h_0(y,\widehat b(y))\). The coefficient \(Yb/|B|\) is exactly the angular derivative of \(\widehat b(y)\) along \(\tau\). The chain rule therefore gives the scalar launch condition
\[
                         \tau U=2\kappa_g h_2(y,\widehat b(y)).             \tag{6}
\]
Its integral curves belong to the material geometry. Their lengths impose no time requirement on the plasma pulse.

## The required angular zero cannot stay on a compact material

For the two fixed orthonormal laboratory axes \(e_1,e_2\), set \(w_i=e_i\times n,\ s_i=|w_i|^2,\ z_i=v\cdot w_i,\ C=L(2L+3)\) and \(D_L=s_1^{L+1}+s_2^{L+1}>0\). At grazing its repaired launch has
\[
                h_0=\frac{\sum_i F_i}{D_L},\qquad
                F_i=z_i^{2L}[s_i+C(s_i-z_i^2)] .
\]
At signed pitch \(u\), replace \(z_i\) by \(\sqrt{1-u^2}\,z_i\). The \(u^2\) coefficient in its numerator is \(G_i=-LF_i+Cz_i^{2L+2}\). Since \(0\le z_i^2\le s_i\), one has \(0\le z_i^{2L+2}\le F_i\), giving \(|h_2|\le(L+C)h_0\) even at the zeros. For \(L\ge1\), \(F_i=0\) precisely when \(z_i=0\). At \(v=\widehat b\), \(z_i=e_i\cdot\tau\). Thus
\[
              U(y)=0\quad\Longleftrightarrow\quad \tau(y)=\pm(e_1\times e_2).
\]
Follow the unit-speed \(\tau\) flow from any such zero. Equation (6) gives \(|dU/ds|\le2\|\kappa_g\|_\infty(L+C)U\). Grönwall propagates zero along every finite forward interval of this complete compact-wall trajectory. Its tangent could only take the two unit directions on a fixed laboratory line. The spatial projection of the trajectory on that line stays bounded but has derivative of absolute value one everywhere, impossible by the mean value theorem on a sufficiently long interval. It remains to establish that the true shaped surface has a zero for every laboratory orientation. [Native lobe zero and compact-orbit certificate](../../PlasmaLean/Design/ResonantGrazingLaunch.lean)

## The director on the actual guide takes every laboratory direction

Write \(e_R,e_\phi,e_z\) for the ambient cylindrical frame, \(e_r=\cos\theta\,e_R+\sin\theta\,e_z\), and \(e_\theta=-\sin\theta\,e_R+\cos\theta\,e_z\). The actual one-cell boundary expansion gives
\[
 n=e_r+O(\epsilon),\qquad
 \widehat b=e_\phi+\epsilon[h_\sigma e_r+f_\theta(1,\theta,\sigma)e_\theta]+O(\epsilon^2).
\]
Here \(f\) is the original harmonic packet and \(h_\sigma=f_r(1)\). The first estimate holds also with one \(\theta\) derivative. The fast coordinate is \(\sigma=N\phi\) modulo \(2\pi\), with \(1/N=O(\epsilon^2)\). [Actual boundary expansion](shaped-wall-gyrotropic-wall-compatibility.md) · [Packet with distinct frequencies](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

Fix any unit direction \(d\). Choose a longitude \(\phi_0\) with \(d\cdot e_\phi(\phi_0)=0\), and choose \(\theta_0\) with \(d=e_\theta(\theta_0,\phi_0)\). Across a full fast cell containing \(\phi_0\), \(d\cdot e_\phi=O(\epsilon^2)\). For each \(\sigma\) solve \(n(\theta,\sigma)\cdot d=0\) near \(\theta_0\), using that the reference \(\theta\)-derivative of \(e_r\cdot d\) is one. The uniform derivative and value estimates give a continuous branch \(\theta=\theta_0+O(\epsilon)\). Along it \(e_r\cdot d=O(\epsilon)\) and \(e_\theta\cdot d=1+O(\epsilon)\), so
\[
                 \widehat b\cdot d=\epsilon f_\theta(1,\theta_0,\sigma)+O(\epsilon^2).
\]
At every \(\theta_0\) this trigonometric polynomial in \(\sigma\) has zero mean and is nonzero. Indeed its cosines have phases \(j\theta_0-\nu\sigma\), the positive frequencies \(\nu\) are distinct and at least one coefficient \(ju_\nu(1)\) is nonzero. Its maximum is consequently positive and its minimum negative. Both extrema depend continuously on $\theta_0$, giving a common sign margin by compactness. Independently the existing 384-bit interval arithmetic gives $23<2u_2(1)<24$ for the $(2,2)$ mode: multiply the exported coefficient $f[2,2]$ by twice the first component of the packet's radial-values routine at $(2,2,1)$. The modulus of the normalized complex Fourier coefficient consequently exceeds $23/2$ for every $\theta_0$. For a mean-zero real function this modulus is at most $\int |f_\theta|=2\int(f_\theta)_+=2\int(f_\theta)_-$ in normalized measure, giving a strict $23/4$ margin for both signed extrema. For all sufficiently small positive \(\epsilon\) the actual \(\widehat b\cdot d\) takes opposite signs along the branch. At an intermediate point both \(n\) and \(\widehat b\) are perpendicular to \(d\). Since \(n\times\widehat b\) is close to \(e_\theta\), its sign gives \(\tau=d\). This proves full directional coverage, uniformly in the laboratory axes, \(L\) and momentum. The weak-shaping threshold used for this sign argument has not been numerically evaluated.

Take \(d=e_1\times e_2\) to complete the contradiction. The conclusion holds at every uniform physical dilation of each sufficiently weak admitted member: the curvature and magnetic scales move the resonant directions, but the open-set argument works at each ratio. Isotropic additions to the shell can be subtracted. The hypotheses use zero electric field in the collar, which by Faraday gives \(\partial_tB=0\), and no collision or kinetic source there. A one-sided time endpoint suffices if the required mixed derivatives exist up to it. A radius-dependent angular preparation, a different wall guide, an angular remainder without the required zero, a boundary source, or evolution singular at grazing remains outside this exclusion.

**Verification manifest.** The module ResonantGrazingLaunch checks the second jet elimination, removal of the rigidity parameter, real analytic continuation on the Euclidean cover, the guide-direction equation, direct differentiation of the repaired lobe, its relative second-pitch bound, the zero criterion for the native N-369 numerator, and the bounded-trajectory contradiction. The derivations of (1)–(3) from the curved transport equation, the geometric identifications, and the uniform sign argument on the physical cell are manuscript proofs. [Lean declarations](../../PlasmaLean/Design/ResonantGrazingLaunch.lean)
