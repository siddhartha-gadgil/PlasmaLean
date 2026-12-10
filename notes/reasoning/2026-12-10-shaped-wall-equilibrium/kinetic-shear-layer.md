# A smooth kinetic slab with the prescribed magnetic shear

The two magnetic end vectors and the positive bulk pressure of the [close-wall seed](close-wall.md) admit an exact stationary, neutral, collisionless Vlasov–Maxwell slab. Two independent scalar transitions suffice. One releases the bulk normal pressure. The other reverses a small transverse component of the vector-potential derivative. This second reversal takes place in the auxiliary equation for the vector potential; individual particles encounter ordinary smooth fields everywhere. The peak normal pressure can approach the prescribed bulk pressure to relative accuracy \(O(s)\) as \(s\to0\), at the cost of a wider transition. A second construction using an off-axis Gaussian trades a larger peak pressure for smaller width.

## The canonical-momentum construction

Take right-handed slab coordinates \((x,y,z)\), with \(x\) normal and \(y\) the local poloidal direction. Put \(E=0\), \(A=(A_y,A_z)\), \(B=(0,-A_z',A_y')\), \(P_0=B_i^2/\mu_0\). A prime here is a physical \(x\) derivative. Choose a potential scale \(L>0\), write \(u=A/L\), \(X=B_i x/L\), and use dots for \(X\) derivatives. Then \(\dot u=A'/B_i\). For \(t=\sqrt s>0\), \(c=\sqrt{1-3t^2/4}\), and \(h=t^2/8\), the two desired velocities in this auxiliary plane are

\[
 V_-=(1,0),\qquad V_+=(c,-t),\qquad |V_+|^2-|V_-|^2=2h.
\]

They give the physical fields \(B_i e_z\) and \(B_i(c e_z+t e_y)\). Fix species with \(m_s,\Theta_s>0\), nonzero charges of both signs and positive constants \(N_s\) satisfying \(\sum q_sN_s=0,\ \sum \Theta_sN_s=P_0\). Let \(M_s\) be the centered Maxwellian with density \(N_s\) and temperature \(\Theta_s\) in energy units. Take \(L^2>\max m_s\Theta_s/q_s^2\) and write \(\sigma_s^2=m_s\Theta_s/(q_s^2 L^2)<1\). For

\[
 u_s=u+\frac{m_s}{q_sL}(v_y,v_z),\qquad f_s=M_s(v)\,g_s(u_s),
\]

the canonical momenta and particle energy are conserved, so the steady Vlasov equation holds. Suppose convolution of \(g_s\) with a centered two-dimensional Gaussian of covariance \(\sigma_s^2 I\) gives the same dimensionless function \(p(u)\) for every species. Then \(n_s=N_s p(u)\), \(\rho_q=0\), and the normal momentum flux is \(P_{xx}=P_0p(u)\). Integration by parts in the two tangential velocities gives \(j_t=\nabla_A P_{xx}\), with \(j_x=0\). Static Maxwell therefore reduces exactly to

\[
       \ddot u=-\nabla p(u),\qquad
       \tfrac12|\dot u|^2+p(u)=\tfrac12+h .
\]

This is Channell's pressure-potential construction. Exact asymmetric slabs already occur in the literature. The application here is an elementary positive distribution matching the two specific end vectors, hot pressure and asymptotic exterior vacuum simultaneously. [Channell (1976)](https://doi.org/10.1063/1.861357), [Mottez (2003)](https://arxiv.org/abs/physics/0401145), [Allanson et al. (2017), §2](https://doi.org/10.1002/2017GL074168).

## Exact matching by separation

Let \(D=|V_-+V_+|\). Choose the orthonormal basis \(e_1=(1+c,-t)/D,\ e_2=(t,1+c)/D\), and write \(u_i=e_i\cdot u\) in this section. The incoming and outgoing \(e_2\) velocities are \(w=t/D\) and \(-w\). The two \(e_1\) velocities \(a_\pm=V_\pm\cdot e_1\) are positive with \(a_+^2-a_-^2=2h\). Put \(k=w^2/2\). With \(\Phi\) the standard normal distribution function, set

\[
 p(u)=h\Phi(-u_1)+2k\Phi(u_2),\qquad
 g_s(U)=h\Phi\!\left(\frac{-e_1\cdot U}{\sqrt{1-\sigma_s^2}}\right)
        +2k\Phi\!\left(\frac{e_2\cdot U}{\sqrt{1-\sigma_s^2}}\right).
\]

Gaussian addition gives the required convolution. Each distribution is nonnegative and bounded by \((h+2k)M_s\). The two one-dimensional energies are

\[
 \tfrac12\dot u_1^2+h\Phi(-u_1)=\tfrac12a_-^2+h,\qquad
 \tfrac12\dot u_2^2+2k\Phi(u_2)=k.
\]

Choose \(\dot u_1>0\). It runs monotonically from \(-\infty\) to \(+\infty\) in \(u_1\) with limiting velocities \(a_-,a_+\). For the second coordinate set \(u_2=0,\ \dot u_2=0\) at any chosen \(X_T\). Since \(\ddot u_2=-2k\Phi'(u_2)<0\), the solution is smooth through its turning point, increasing before and decreasing after \(X_T\). The time from \(u_2=-Z\) to the turn is finite for finite \(Z>0\):

\[
 \frac{C_Z}{w},\qquad C_Z=\int_{-Z}^0\frac{dy}{\sqrt{1-2\Phi(y)}} .
\]

The integrand has an integrable inverse square-root singularity at zero, and \(C_Z=Z+O(1)\) as \(Z\to\infty\). Thus \(u_2\to-\infty\) at both ends, with the required limiting velocities \(+w,-w\). Combining the two components gives exactly \(V_-\) and \(V_+\). The distribution tends to \(hM_s\) at the hot end and zero at the exterior end, pointwise in velocity and in every finite velocity moment by domination. The hot pressure is isotropic and equals \(P_0h\). The normal pressure and the density are positive everywhere at finite \(x\). This argument works for all \(0<t<2/\sqrt3\) as a slab endpoint problem; the shaped ideal branch has its own smallness requirements.

**Pressure and thickness.** The normal pressure along the solution never exceeds \(P_0(h+k)\), since \(u_2\le0\). At the turn it is at least \(P_0 k\), with

\[
   \frac{k}{h}=\frac4{(1+c)^2+t^2}=1+\frac{t^2}{8}+O(t^4).
\]

The two component centers are freely translatable. For any \(\eta>0\), place the turn sufficiently far downstream that, at a chosen dividing point, \(h\Phi(-u_1)\le\eta h\) and \(2k\Phi(u_2)\le\eta h\) on the incoming leg. The front decreases to its right and the reflected part is smaller to its left. The global peak is then at most \(P_0(\max(h,k)+\eta h)\). This proves the infimum \(P_0 k\) for the peak in this family. Taking \(\eta=O(t^2)\) realizes relative overshoot \(O(t^2)\).

For coincident centers \(u_1(0)=u_2(0)=0\), both tails satisfy \(|u_1|\ge Z,\ u_2\le-Z\) whenever

\[
 |x|\ \ge\ \frac{L}{B_i}\max\!\left(\frac{Z}{a_-},\frac{C_Z}{w}\right).
\]

There the pressure error from its respective end value is at most \(P_0(h+2k)\Phi(-Z)\). The \(e_2\) speed error is at most \(2w\Phi(-Z)\), and the \(e_1\) speed error at most \(h\Phi(-Z)/a_-\), by the one-dimensional energies. At fixed fractional accuracy the physical width is \(O(L/(B_i t))\). Separating the centers to achieve relative overshoot \(O(t^2)\) adds at most \(O((L/(B_i t))\sqrt{\log(1/t)})\) for small \(t\), by the same tail estimate. Also \(\sup |j|\le P_0(h+2k)/(L\sqrt{2\pi})\), so Ampère's integral across any interval carrying a fixed fraction of the net \(O(B_i t)\) field change forces width of order at least \(L/(B_i t)\) for this current budget. The transition can have anisotropic stress and species drift.

## What a planar absorbing edge would receive

Truncate the preceding collisionless slab at a material edge \(x=x_e\) on the exterior side. Keep its electromagnetic fields prescribed. Start with \(0\le f_s(0)\le f_{s,\mathrm{eq}}\) on the retained half-space, with zero incoming edge data and no interior sources. If there is also an inner boundary, its inflow must obey the same upper bound. Following Lorentz characteristics until their previous boundary hit or the initial time proves \(0\le f_s(T)\le f_{s,\mathrm{eq}}\) for every \(T>0\). This comparison applies to the outgoing trace and to both number and kinetic-energy flux.

Write \(v_{0s}=\sqrt{\Theta_s/(2\pi m_s)}\). The fixed equilibrium has a Maxwellian factor in \(v_x\), independent of the two canonical arguments. Its stationary outward half-range number flux is \(v_{0s}n_s\). The energy of the normal motion in this flux is \(\Theta_s\) per particle. In the tangential directions Gaussian integration by parts twice yields

\[
 \int (v_y^2+v_z^2) f_{s,\mathrm{eq}}\,dv
 =\frac{\Theta_s}{m_s}\big(2n_s+\sigma_s^2\Delta_u n_s\big).
\]

Consequently the equilibrium outward kinetic-energy flux is exactly
\(v_{0s}\Theta_s(2n_s+\sigma_s^2\Delta_u n_s/2)\). The correction from the tangential second moments matters in the tail. If the edge is beyond both centers with \(u_1(x_e)\ge Z,\ u_2(x_e)\le-Z,\ Z\ge1\), put \(\phi=\Phi'\). Since \(z\phi(z)\) decreases for \(z\ge1\), the actual time-dependent fluxes obey

\[
 \Gamma_s^{\rm out}\le v_{0s}N_s(h+2k)\Phi(-Z),\qquad
 Q_s^{\rm out}\le v_{0s}\Theta_s N_s(h+2k)
       \left(2\Phi(-Z)+\frac{\sigma_s^2}{2}Z\phi(Z)\right).
\]

For coincident centers the previous physical standoff guarantees this \(Z\); for separated centers apply the respective travel-distance bounds from each center on the outgoing side. Multiplication by pulse duration bounds cumulative number and energy per unit area. Absorption changes charge and current. This fixed-field comparison supplies no self-consistency or stability theorem after absorption, no recycling model, and no collisional transport estimate.

## The off-axis Gaussian also works

To test the proposed shorter transition, return to unrotated canonical coordinates \((u,z)\), and put

\[
 p=h\Phi(-u)+bG(u,z),\qquad
 G=\exp(-((u-d)^2+(z-1)^2)/2)
\]

for any fixed downstream offset \(d>0\). Its positive Maxwellian preimage replaces \(G\) by \((1-\sigma_s^2)^{-1}\exp(-|U-(d,1)|^2/(2(1-\sigma_s^2)))\), and the front by the scalar preimage above. Use \(u\) as the independent coordinate, set \(W=\dot z\), and specify \(z(0)=0,\ W(0)=l\). The energy and transverse equation give

\[
 a=\dot u=\sqrt{1+2h(1-\Phi(-u))-2bG-W^2},\qquad
 \frac{dz}{du}=W/a,\qquad \frac{dW}{du}=-bG_z/a .
\]

For small \(|h|+|b|+|l|\) this defines a global scattering solution with \(a>1/2\). Indeed \(|G_z|\le C\exp(-(u-d)^2/2)\) uniformly in \(z\), so a bootstrap gives \(|W-l|\le C'|b|\) on the entire graph. Both limits \(W_\pm\) exist and depend \(C^2\) on the parameters. For the latter point, on each half-line the linearized \(W\) equation has coefficients bounded by an integrable Gaussian times constants, while the \(z\) equation integrates a bounded multiple of the \(W\) variation and Gaussian multiples of the \(z\) variation. Substitution and Grönwall give bounded first derivatives of \(W\) and at most linear growth of those of \(z\), since the Gaussian times \(1+|u|\) is integrable. The second variational equations have extra polynomial factors times Gaussians in the \(W\) equation and bounded terms in the \(z\) equation, giving the same bounds. Dominated convergence then differentiates both scattering limits.

At zero parameters \(\partial_l W_-=1,\ \partial_l(W_+-W_-)=0\), while

\[
 \partial_b(W_+-W_-)=-\int_\mathbb R G_z(u,0)\,du=-\sqrt{2\pi/e}.
\]

The implicit function theorem with \(h=t^2/8\) therefore gives \(W_-=0,\ W_+=-t\) and \(b=t\sqrt{e/(2\pi)}+O(t^2)>0\). The energy fixes the positive longitudinal endpoint speed \(c\). All moment profiles and end fields are exact. Since \(|z(u)|\le C t|u|\) and the longitudinal Gaussian suppresses its tails, \(\sup G(u,z(u))=e^{-1/2}+O(t)\). The peak pressure is \(P_0[t/\sqrt{2\pi}+O(t^2)]\), an amplification of order \(1/t\) over the hot pressure. In potential coordinates the tail pressure error is at most \(P_0(h+b)\exp(-(|u|-d)^2/2)\) for \(|u|\ge d+1\); endpoint speed errors satisfy the same estimate up to a fixed constant, in units of \(B_i\). Because \(a>1/2\), the width to a fixed fraction of the peak is \(O(L/B_i)\). A fixed fraction of the much smaller hot pressure requires \(O((L/B_i)\sqrt{\log(1/t)})\). No asymptotic separation of the Gaussian and front is needed.

Both models use two exact tangential canonical momenta. A genuinely three-dimensional toroidal continuation needs a substitute for these slab symmetries or a different solution method for the stationary kinetic equation. The absorbing-edge estimate uses the separable model only. The smooth layer, the [sharp-interface obstruction](kinetic-interface.md), and the stability of the ideal sheet refer to different hypotheses. Matching the flat end fields does not establish curved equilibrium, collisional closure, interfacial stability, or whole-device thermal performance.
