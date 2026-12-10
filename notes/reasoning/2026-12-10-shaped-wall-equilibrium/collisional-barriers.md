# Finite-time thermal loss through a magnetic surface with collisions

The stepped-pressure branch has a smooth, nonvanishing magnetic field on the **interior** of its plasma interface. One can count actual full-particle exits in collisional test-particle models by killing each trajectory at its first contact with that interface. The following estimates apply in a prescribed static field and do not reflect the particles. They also apply to an interior KAM torus as a control surface. An exit of the latter counts outward crossing into the rest of the plasma. [Same-device stability and interior tori](close-wall.md)

## A corrected coordinate for the full Lorentz equation

Let \(b=B/|B|\), \(\Omega=q|B|/m\) signed, and take \(E=0\). Let \(X\) be physical position, \(V\) physical velocity, \(u=|V|\). The elastic Lorentz deflection model in Itô convention is

\[
 dX=V\,dt,\qquad dV=(\Omega V\times b-\nu V)\,dt+
             \sqrt{\nu}\,u(I-\widehat V\widehat V^{T})\,dW .
\tag{1}
\]

Here the rate \(\nu=\nu(u)>0\) corresponds to the angular generator \((\nu/2)\Delta_{S^2}\). Its drag cancels its quadratic variation in \(d|V|^2\), so the initial speed stays fixed up to absorption. The coefficient may be speed dependent, including singular as \(u\downarrow0\), because each \(u>0\) is treated on its own sphere. A Maxwellian gives \(u=0\) zero probability. This elastic heavy-scatterer model is the leading electron–heavy-ion deflection operator under its mass-ratio ordering. Applying it to an ion as an effective test-particle operator requires an independently justified scattering rate. [Fu, Zhang and Qin, Eq. (4)](https://doi.org/10.1016/j.jcp.2021.110767)

Let \(z\) be a smooth length-valued defining function for the surface, positive into the enclosed region. Extend it smoothly to a positive constant in the deep interior, preserving a collar \(0\le z\le h_0\). Write
\[
 G=(I-bb^T)\nabla z,\qquad
 A=\frac{\nu G+\Omega\, b\times G}{\nu^2+\Omega^2},\qquad
 Y=z(X)+V\cdot A(X).
\]
At a fixed speed \((\nu I-\Omega\, b\times)A=G\). Itô's formula gives the **exact** decomposition
\[
 dY=\big[(V\cdot b)(b\cdot\nabla z)+V\cdot(\nabla_V A)\big]dt+dM,\qquad
 d[M]_t=\nu u^2\left|(I-\widehat V\widehat V^T)A\right|^2dt .
\tag{2}
\]
Here \(\nabla_V A=(V\cdot\nabla_x)A\). There is no spatial Brownian motion in \(X\), hence no spatial Itô correction. The collision frequency in \(A\) cancels the collisional drag as well as the rapid perpendicular streaming. No gyroradius truncation or asymptotic orbit expansion is used.

Denote \(A_0=\|A\|_\infty,\ A_1=\|\nabla_x A\|_\infty\), \(D=(\nu^2+\inf|\Omega|^2)^{1/2}\). For example
\[
 A_0\le\|G\|_\infty/D,\qquad
 A_1\le\frac{\|\nabla G\|_\infty+\|\nabla b\|_\infty\|G\|_\infty}{D}
         +\frac{\|G\|_\infty\|\nabla\Omega\|_\infty}{D^2},
\]
using operator norms. These follow by differentiating the two scalar coefficients as the real and imaginary parts of \((\nu-i\Omega)^{-1}\). At fixed geometry, speed and rate, multiplying \(B\) by \(\Lambda\) gives \(A_0,A_1=O(\Lambda^{-1})\), while the bracket in (2) is \(O(\nu u^2 T/\Lambda^2)\). In SI, \(\Omega\) is in inverse seconds, \(uA_0\) is a length and \(u^2 A_1\) a speed. As a normalization check, in a uniform field with \(z\) a perpendicular Cartesian coordinate, \(A\) is constant. An isotropic fixed-speed process has mean bracket rate \(2\nu u^2/[3(\nu^2+\Omega^2)]\); the bounded difference \(Y-z\) gives the exact long-time one-coordinate diffusivity \(\nu u^2/[3(\nu^2+\Omega^2)]\). This explicitly recovers collision-induced cross-field diffusion.

## Two first-exit estimates

Let \(\tau\) be first contact with \(z=0\). Stop all terms at \(\tau\). For a continuous martingale starting at zero with bracket bounded by \(Q\) by time \(T\), its range exceeds \(d>0\) with probability at most \(\min(1,2\exp[-d^2/(8Q)])\), by the exponential martingale inequalities for its two signs. Use the value one when \(d\le0\); when \(Q=0<d\) use zero. Suppose the birth has \(z(X_0)\ge h\), \(0<h\le h_0\). If it exits, it makes a final excursion from \(z=h\) to zero contained in the collar, whether or not it visited that collar previously. Bounding the range over the whole time interval avoids treating the last visit as a stopping time.

**Any smooth magnetic interface.** Tangency and smoothness imply \(|b\cdot\nabla z|\le C_1 z\) within the collar when \(z\) is the inward distance there. Set \(a=u C_1\), \(L_a(T)=\int_0^T e^{at}\,dt\). The range bound with
\[
 d=h-2e^{aT}u A_0-u^2 A_1 L_a(T),\qquad
 Q=\nu u^2 A_0^2 L_{2a}(T)
\tag{3}
\]
is an upper bound on \(\Pr(\tau\le T\mid X_0,V_0)\). Indeed within the excursion the drift of \(Y\) is at least \(-aY-auA_0-u^2A_1\). Apply the integrating factor \(e^{at}\); the endpoint errors in \(Y-z\) and the integrated term \(auA_0\) sum to at most \(2e^{aT}uA_0\). The stochastic integral with this integrating factor has bracket at most \(Q\). For every fixed \(T,u,h>0\) the probability bound tends to zero as the field is amplified at fixed shape and rate. No rotational-transform assumption on the **plasma edge** is needed.

**A surface with a controlled normal coordinate.** Suppose \(|b\cdot\nabla z|\le C_2 z^2\) on the collar. Then use instead
\[
 d=h-2u A_0-T(u C_2 h^2+u^2 A_1),\qquad
 Q=\nu u^2 A_0^2 T .
\tag{4}
\]
This follows by integrating (2) only on the final excursion and bounding its martingale increment by the whole martingale range. On a rectified interior KAM torus \(B=c(\iota\,\partial_\theta+\partial_\zeta)\), choose oriented normal distance \(r\) pointing into the enclosed region and the area density \(J\) of the surface chart. The rescaled defining function \(z=r Jc/C_*\) has \(B\cdot\nabla z=O(r^2)\), by the divergence identity for its normal first jet. Choose the positive constant \(C_*\) to normalize \(z\) as a length. When comparing field amplitudes scale \(C_*\) with \(B\) so \(z\) remains the same. This construction is proven for the marked straightenable tori. The stable free interface itself would require independent control of such a rectification. [Surface normal-jet derivation, §1](pressure-continuation.md)

For \(C_2>0\), \(h\) of order \(1/(u C_2 T)\) makes the normal-streaming term a fixed fraction of the buffer. On a compact speed band with finite bounded \(\nu\), fixed geometry, normalized fixed units and \(|B|\) scaled by \(\Lambda\), times \(T=c\sqrt{\Lambda}\) with \(c>0\) sufficiently small leave \(d\) comparable to \(h\); the exponent in (4) grows as a positive multiple of \(\sqrt{\Lambda}\). This long-time claim concerns the enclosed KAM control volume. A smoothly foliated collar with \(b\cdot\nabla z=0\) allows (4) with \(C_2=0\) and a fixed buffer. The local geometric and dimensional constants must be evaluated before drawing a physical time scale from either estimate.

## Whole-distribution number and energy

For a uniform or otherwise specified spatial law independent of Maxwellian velocities with variance \(\sigma_T^2=k_BT_{\rm plasma}/m\), put \(f_h=\Pr(0<z(X_0)<h)\). For a smooth bounded spatial density the coarea formula gives \(f_h=O(h)\), with its actual geometry and density constant. Write \(P(u)\) for the bound from (3) or (4), and use the normalized Maxwell speed law \(w(u)=\sqrt{2/\pi}\,u^2\sigma_T^{-3}\exp[-u^2/(2\sigma_T^2)]\). The actual cumulative number and kinetic-energy loss fractions under absorption satisfy
\[
 \mathcal L_N\le f_h+(1-f_h)\int_0^\infty w(u)P(u)\,du,\qquad
 \mathcal L_E\le f_h+(1-f_h)\int_0^\infty
             \frac{u^2}{3\sigma_T^2}w(u)P(u)\,du .
\tag{5}
\]
No selection of pitch, trapped orbits or favorable initial gyroangle occurs. One can certify a finite speed band and charge its entire complement using the exact Maxwell number or energy tail. At fixed \(T\), taking a small fixed \(h\) and then large field makes both losses arbitrarily small by dominated convergence in (3). For the sharp plasma edge this controls all births in the core, including those near the sheet through their explicit fraction \(f_h\). Two nested surfaces give an annular radial-band test by summing the two first-exit bounds for the predeclared annular birth law. Equations (3)–(5) bound cumulative first exits and their energy. Peak flux density on a material patch requires spatial and temporal information about the exit distribution.

## A quantitative test on the stable branch

The inward coordinate \(z_0=(a^2-r^2)/(2a)\) gives a sharper bound for the straight reference plasma of radius \(a\) and constant guide \(B_i e_s\). Here \(\|G\|_\infty=1\), \(b\cdot\nabla z_0=0\), and
\[
 V\cdot(\nabla_V A)=-\frac{\nu |V_\perp|^2}{a(\nu^2+\Omega_i^2)}.
\]
The term proportional to \(\Omega_i\) drops out because \(V_\perp\cdot(b\times V_\perp)=0\). Thus use \(A_0\le1/\sqrt{\nu^2+\Omega_i^2}\) and the smaller drift bound \(u^2\nu/[a(\nu^2+\Omega_i^2)]\) in (3) with \(C_1=0\). Uniform spatial births have \(f_h=2h/a\) for \(h<a/2\).

For example, independently prescribe
\[
 |\Omega_i|a/\sigma_T\ge 10^4,\quad \nu a/\sigma_T=0.1,\quad
 T\sigma_T/a=100,\quad h/a=0.02,\quad U/\sigma_T=5 .
\tag{6}
\]
This pulse lasts ten scattering times. For \(u\le U\), \(d/a\ge0.0189975\) and \(Q/a^2\le2.5\times10^{-6}\), giving a crossing probability below \(4\times10^{-8}\) outside the discarded birth collar. The Maxwell number and energy tails above \(U\) are below \(1.6\times10^{-5}\) and \(1.4\times10^{-4}\), respectively. The latter equals the number tail plus \(\sqrt{2/\pi}(U/\sigma_T)^3e^{-U^2/(2\sigma_T^2)}/3\). Both full-reference loss fractions in (5) are therefore **below 4.1%**. Most of this upper bound is the explicit 4% collar charge.

The same numerical threshold also works with Coulomb test-particle speed dependence. In units \(a=\sigma_T=1\), take \(\nu(u)=c/u^3\), \(c=0.1\), and keep the other inputs in (6). Direct maximization gives
\[
 \sup_{u>0}\frac{u^2\nu(u)}{\nu(u)^2+\Omega_i^2}
 =\frac{5^{5/6}}{6}\,c^{2/3}|\Omega_i|^{-5/3}<3.0\times10^{-8}.
\]
The maximum occurs at \(u^6=5c^2/\Omega_i^2\). This controls both the quadratic drift and the bracket, including at arbitrarily small speeds. For \(u\le5\), \(Q<3.0\times10^{-6}\), \(d>0.018996\), and the safe-band crossing bound is below \(7\times10^{-7}\). The same 4.1% whole-core number and energy ceilings follow. The duration is ten deflection times for particles of speed \(\sigma_T\).

These strict comparisons transfer to the shaped, pressure-bearing stable core at fixed allowed stability parameter and sufficiently small wall amplitude. Write its interface as \(r=R(\theta,s)=a+O(\epsilon)\) in high fixed one-cell norms. Add \(\chi(r)(R^2-a^2)/(2a)\) to \(z_0\), with \(\chi=1\) near the interface and zero near the axis. The resulting \(z\) is smooth at the axis and zero at the actual interface. The core field and its derivatives on the fixed-cell pullback converge to the straight guide. The local physical metric and its derivatives converge to the flat metric, with bend \(O(\epsilon^2)\). Hence \(\|\nabla(b\cdot\nabla z)\|_\infty=O(\epsilon/a)\) in fixed units. Since \(b\cdot\nabla z=0\) at the true interface, inward integration gives \(C_1=O(\epsilon/a)\) in its collar. The relevant quadratic drift uses only \(\operatorname{sym}\nabla A\), which converges to the straight matrix at each fixed positive speed. The other suprema in (3) and the uniform whole-core collar fraction converge to their straight bounds. Bounded convergence under the Maxwellian number and energy integrals suffices for the singular rate. These estimates use one repeated cell; the volume and birth probabilities are normalized on the full device. Thus (6) gives the same strict \(4.1\%\) bound for some sufficiently small positive wall amplitudes on this stable family with either stated elastic rate. An evaluable upper threshold on \(\epsilon\), and compatibility of (6) with physical species densities, rates and material constraints, have not been established. [Same-wall harmonic core and stability conditions](close-wall.md)

## A bath that can accelerate the particle

For the speed-changing linear test-particle Fokker–Planck model take constant \(\nu>0\), a fixed bath variance \(\sigma_T^2\), and
\[
 dV=(\Omega V\times b-\nu V)\,dt+\sqrt{2\nu\sigma_T^2}\,dW,\qquad dX=V\,dt .
\]
The same \(A\) and drift in (2) apply. The bracket rate is at most \(2\nu\sigma_T^2 A_0^2\). Stop also if \(|V|\ge U\), replace \(u\) by \(U\) in the drift and endpoint bounds, and use the new bracket. Write \(P_U\) for the resulting range bound. With Maxwellian initial velocities at the bath temperature, \(R=|V|^2\) satisfies
\[
 dR=(-2\nu R+6\nu\sigma_T^2)\,dt+\sqrt{8\nu\sigma_T^2 R}\,dW_1 .
\]
It has the same stationary scalar law as the squared norm of a stationary three-dimensional Ornstein–Uhlenbeck process. This holds for arbitrary spatial magnetic variation because \(V\cdot(V\times B)=0\). To bound speeds after the first exit in an auxiliary process, extend the smooth interior field boundedly across the boundary. This extension never enters the killed trajectory. [Uhlenbeck and Ornstein, velocity relaxation](https://doi.org/10.1103/PhysRev.36.823)

For the **maximum** \(S_T=\sup_{t\le T}|V_t|\), not just a single-time Maxwellian tail, set \(C_T=2^{3/2}e^{3/2}\max(1,\lceil\nu T\rceil)\). The radial generator shows \(e^{-3\nu t/2}\exp(R_t/(4\sigma_T^2))\) is a nonnegative supermartingale. Apply the maximal bound separately on intervals of length at most \(1/\nu\), using the stationary initial mean \(2^{3/2}\) on each. Their union gives \(\Pr(S_T\ge U)\le C_T\exp[-U^2/(4\sigma_T^2)]\). Consequently
\[
 P_{\rm loss}\le \min\{1,\ f_h+P_U+C_T e^{-U^2/(4\sigma_T^2)}\},\qquad
 \frac{\mathbb E[|V_\tau|^2\,1_{\tau\le T}]}{3\sigma_T^2}
 \le \frac{U^2 P_{\rm loss}+4\sigma_T^2 C_T e^{-U^2/(4\sigma_T^2)}}{3\sigma_T^2}.
\]
In the second formula any valid upper bound for \(P_{\rm loss}\) may be substituted. Integrating the maximum-speed tail above \(U^2\) bounds the excess energy, including energy received from the bath before a hit. For fixed \(T\), choose \(U\), then \(h\), then field amplitude to make both bounds as small as desired. The energy balance of a finite material plasma must also account for exchange with this bath.

## Electric fields, large-angle kicks and physical scope

For constant-rate elastic scattering with an electric acceleration \(a_E=qE/m\), add \(a_E\cdot A\) to (2). A deterministic speed bound is \(U=u_0+\|a_E\|_\infty T\). For a static electrostatic potential \(\Phi\), conservation of \(m|V|^2/2+q\Phi(X)\) sharpens it for all times to \(U^2=u_0^2+2|q|\,\operatorname{osc}(\Phi)/m\). In (3)–(4) include \(\|a_E\|_\infty A_0\) in the drift rate, and bound exit energy using this \(U\). The assumption \(E_\parallel=0\) alone does not bound perpendicular drift, electric work or externally imposed acceleration. The all-time electric speed bound uses a bounded static potential. Speed-dependent coefficients in \(A\) need their velocity derivatives included when energy changes.

Independent rate-\(\nu\) Poisson isotropic velocity resets at fixed \(u\) give another elastic model. Its linear velocity generator still gives \(-\nu V\), so the corrected drift is unchanged. Position remains continuous, while \(Y\) jumps by at most \(2uA_0\). Its compensated jumps have predictable bracket rate at most \(4\nu u^2 A_0^2\). For (4) the martingale range bound becomes \(\min(1,2\exp[-d^2/(8(Q+2uA_0 d/6))])\) for \(d>0\), with \(Q=4\nu u^2A_0^2T\), by the bounded-jump exponential martingale bound. In (3) multiply the jump cap by \(e^{aT}\) and weight \(Q\) by \(L_{2a}(T)\) in place of \(T\). A model with direct **position** jumps requires counting jumps that leap past the interface. For an independent Poisson channel of rate \(\lambda\), adding \(1-e^{-\lambda T}\) pessimistically charges all paths on which it acts. [Freedman, tail bounds for martingales](https://doi.org/10.1214/aop/1176996452)

These are finite-time thermal-loss bounds for named kinetic models on a prescribed field. They cover both charge signs with separate masses, temperatures and rates. A physical field amplification also changes the MHD pressure scale, coil requirements and possibly the density and collision rates. Those parameters must be tested jointly. A physical realization of C2 or C5 still needs an evaluated margin at the declared operating point, appropriate collisions for both species, and fluxes and heating consistent with the evolving equilibrium. Neither the two test-particle operators nor fixed-field loss estimates establish ambipolarity, nonlinear multispecies Landau transport or an independently maintained burn.
