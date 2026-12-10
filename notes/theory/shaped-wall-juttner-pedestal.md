# A relativistic thermal pedestal at the fixed-guide magnetic traces

| Field | Value |
|---|---|
| ID | N-323 |
| Kind | Exact collisionless slab equilibrium and dimensional material-incidence bound |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-242 compact kinetic pedestal, N-318 fixed-pressure magnetic traces, N-320 thermal preparation, N-322 prompt wall incidence |
| Dependency requirement | Freeze the two actual N-318 tangent fields at one point of the wide third interface, and use the N-320 hot densities and temperature as the inner asymptote |
| Produces | Exact neutral slab with an ordinary volume current, a full relativistic thermal spectrum, a quantitative normal-pressure profile, and total gross kinetic-energy incidence below 15 W/m² at 41 cm beyond half pressure |
| Status | Manuscript Vlasov–Maxwell construction and distributional estimates. Lean checks the pressure moment on a normal momentum fibre, planar Ampère reduction, magnetic geometry margins, relativistic rigidities, quartic tail integral and dimensional bounds. |
| Last updated | 11 December 2026 |

There is a stationary one-dimensional way to carry the tilted pressure jump with thermal D, T and electrons. It sustains a smooth transition from **480652.9902 Pa** to zero as asymptotic pressures. A specular plane **0.41 m outside the pressure midpoint** receives less than **15 W/m² of gross kinetic energy** in this equilibrium, including the unbounded tails of all three species. This replaces the sharp edge of the N-322 experiment and changes the liner position. It uses each pair of tangent vectors from the weakly shaped vessel as end data for a plane. The shaped vessel itself still needs a curved kinetic equilibrium and a permissible material support at the required distance. [N-242 compact slab](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-kinetic-layer.md) · [N-318 endpoint fields](shaped-wall-fixed-guide-tilted-sheet.md) · [N-322 sharp-edge incidence](shaped-wall-thermal-sheet-first-contact.md)

## How much field is available to turn the particles?

Let \(n\) denote the slab normal pointing towards the cold side. For the wide core the round limiting traces are \(B_-=5e_s\) and \(B_+=ze_s+v e_\theta\), with \(z>0\). Put \(b=25+2\mu_0 p_h\). N-318 gives \(z^2(1+A^2/32)=b\) for \(0.68<A<0.70\). At \(p_h=480652.9902\) Pa and \(1.256\times10^{-6}\le\mu_0\le1.257\times10^{-6}\), one has \(26.207<b<26.209\). Hence \(z>5.08\) T and \(d=|B_+-B_-|=\sqrt{b+25-10z}<0.64\) T. Define \(U_\pm=-n\times B_\pm\), \(e=(U_+-U_-)/d\), \(u=U_-\cdot e\) and \(U_0=U_--ue\). The identity \(ud=5(z-5)\) gives \(u>0.625\) T in the round limit. Thus \(u>0.62\) T everywhere on each sufficiently weakly shaped N-318 interface, with its *actual* endpoints. The exact strength jump gives \((u+d)^2-u^2=2\mu_0p_h\). This is a strictly increasing branch of the scalar front for a finite prescribed pressure.

## A neutral solution with the correct hot species

Take \(n_D^h=n_T^h=5\times10^{19}\) and \(n_e^h=10^{20}\) in m⁻³, charges \(q_D=q_T=-q_e=e_0\), and \(\Theta=15\) keV for each species. In formulas multiplying SI density and energy, \(\Theta=15(1.602176634\times10^{-16})\) joules. Normalize \(M_s(p)\propto\exp[-K_s(p)/\Theta]\) to integrate to \(n_s^h\), where \(K_s=\sqrt{m_s^2c^4+c^2|p|^2}-m_sc^2\). Let \(Y_s=p_e/q_s\) be the signed component along \(e\) under \(M_s/n_s^h\), independently for the three species. Choose smooth nonincreasing \(g\), equal to zero on \([0.001,\infty)\) in tesla-metres, and satisfying \(g(-a)=1-g(a)\) with values in \([0,1]\). Set
\[
 C(a)=\mathbb E\,g(a+\textstyle\sum_sY_s),\quad
 g_s(a)=\mathbb E\,g(a+\textstyle\sum_{r\ne s}Y_r),\quad
 f_s(x,p)=M_s(p)g_s(a(x)+p_e/q_s).
\]
Fubini gives \(n_s(x)=n_s^h C(a(x))\), so charge neutrality and \(E=0\) hold exactly. Every signed momentum marginal is symmetric and has positive density on the whole line. Consequently \(0<C(a)<1\) for every finite \(a\), \(C(0)=1/2\), \(C(-a)=1-C(a)\), and its limits are 1 and 0. The hot pressure and the exterior vacuum occur at infinity. A finite cut through this profile has positive density and a pressure strictly below \(p_h\).

Take the tangential vector potential \(U_0x+a(x)e\), so \(B=n\times(U_0+a'e)\). The energy and the canonical momentum \(p_e+q_sa(x)\) are exact constants along particle paths. Each \(f_s\) solves stationary relativistic Vlasov. The normal velocity is \(v_{n,s}=\partial_{p_n}K_s\). Integrating \(-\Theta p_n\partial_{p_n}f_s\) by parts gives
\[
 P_{nn,s}(a)=\int p_n v_{n,s}f_s\,d^3p=\Theta n_s^h C(a),\qquad
 P(a)=\sum_s P_{nn,s}=p_hC(a).
\]
The cutoff is independent of \(p_n\), and the exponential tail removes the end terms on each fibre. Thus each species retains its own normal temperature. Tangential stress components can differ. Integrating \(q_s\Theta\,\partial_{p_e}f_s\) gives \(q_s\int v_{e,s}f_s=\partial_a P_{nn,s}\). Momentum reflections annihilate the currents perpendicular to \(e\). This yields the physical current \(j=P'(a)e\), including its sign. The density and all moments used here are smooth by dominated differentiation. The first integral
\[
 a(0)=0,\qquad a'=\sqrt{u^2+2\mu_0p_h(1-C(a))}
\]
gives a unique increasing global solution by inverse quadrature. It obeys \(a''=-\mu_0 P'(a)\), the exact planar Ampère equation. The magnetic field tends to \(B_-\) and \(B_+\) since \(a'\) tends to \(u\) and \(u+d\). It lies on their straight segment and obeys their common upper magnitude bound. Total normal stress \(P+|B|^2/(2\mu_0)\) is constant, and the integrated volume current is \(n\times(B_+-B_-)/\mu_0\). This uses the classical pressure-potential construction with a positive common density factor obtained by convolving the other species' marginals. [Mottez on tangential kinetic equilibria](https://arxiv.org/abs/physics/0401145) · [Allanson et al. on asymmetric current sheets](https://arxiv.org/abs/1709.02659)

## Wall incidence with the entire relativistic tail

For \(x\ge0\), \(C(a(x))\le1/2\) and \(\mu_0p_h>0.603\,{\rm T^2}\). Thus \(a'(x)\ge\sqrt{0.62^2+0.603}>0.99\) T. At \(x=0.41\) m, \(a>0.4059\) T m. For \(K\le750\) keV the rigidity \(|p|/e_0=1000\sqrt{K(K+2M)}/c\) T m with \(M=m_sc^2\) in keV. Taking \(c>2.99\times10^8\) m/s and rest-energy upper bounds \(1877000,2810000,512\) keV respectively gives \(R_D=0.18,R_T=0.22,R_e=0.004\) T m as strict upper bounds. The moderate-energy triple therefore has \(a+\sum_sY_s>0.001\), where \(g=0\). Every contribution at the wall requires at least one of the three independent hot sampling variables to exceed fifty temperatures. These auxiliary variables enter through the exact equilibrium integral; the construction does not require a three-particle physical collision. [N-320 thermal variables and mass intervals](shaped-wall-hot-core-thermal-retention.md)

Write \(X=K/\Theta,\ \tau=\Theta/M\le0.03\). Its normalized density is
\[
 Z^{-1}x^{1/2}(1+\tau x)\sqrt{1+\tau x/2}\,e^{-x},\qquad
 Z\ge\int_0^1x^{1/2}e^{-1}dx>2/9.
\]
For \(x\ge1\) the density is at most \(5x^3e^{-x}\), using \(\sqrt{1+t}\le1+t/2\). Put
\[
 J(t)=\int_t^\infty x^4e^{-x}dx
      =(t^4+4t^3+12t^2+24t+24)e^{-t}.
\]
Uniformly across the three masses, \(\mathbb E X\le1+5J(0)=121\), \(\mathbb E[X\mathbf1_{X>50}]\le5J(50)\), and \(\mathbb P(X>50)\le J(50)/10\). For a tagged species \(s\), independence of the *other two* momenta gives
\[
 \mathbb E[X_s\,g(a+\textstyle\sum_iY_i)]
 \le 5J(50)+121\,\frac{2J(50)}{10}<10^{-13}
\]
using \(e^{-50}<3\times10^{-22}\). This retains the correlation of each particle's own energy with its cutoff. At the wall the gross incoming kinetic flux is \(\sum_s\int (v_n)_+K_sf_s\,d^3p\). Bounding \((v_n)_+\le c<3\times10^8\) m/s gives, in W/m²,
\[
 Q_{\rm in}\le3\times10^8\,\Theta_{\rm J}
       (5\times10^{19}+5\times10^{19}+10^{20})\,10^{-13}<15.
\]
A specular plane preserves the exact equilibrium because reflection changes \(p_n\) alone. All incoming particles count in this estimate, including repeat arrivals. This controls the stationary gross incident kinetic flux for every finite duration. An absorbing or emitting liner would require its own incoming boundary condition and evolution.

The same calculation bounds the *particle density fraction* at the outer plane by \(3J(50)/10<10^{-15}\). On the hot side \(a'\ge0.62\) T throughout. At \(x\le-0.66\) m, \(a<-0.4092\) T m, and reflection symmetry of \(C\) gives \(P>(1-10^{-15})p_h\). The pressure at the midpoint is exactly half the specified hot pressure. The \(0.66\) m hot clearance and \(0.41\) m cold clearance are sufficient distances in the plane; tighter integrals over signed momenta could shorten them. The planar wall may be placed farther out.

The shaped interface has variable tangent directions and metric. Extending these planar solutions around it changes both Ampère's law and the constants of kinetic motion. A \(0.41\) m gap also requires an independent stability and hardware calculation, since the ideal N-318 proof supplies a device-dependent close liner. No three-dimensional C1–C5 witness or reacting energy gain follows from the slab. [Finite-curvature comparison](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-cylinder.md) · [Lean deductions](../../PlasmaLean/Design/JuttnerPedestal.lean)
