# Two original winding targets with exactly cancelling sheet currents

The two-interface model admits a zero-net-current, positive-core-pressure branch with both N-220 rotational transforms, under the same fixed-domain shape and invariant-curve regularity assumptions as the companion constructions. Fix \(R=1,\ b=0.999,\ A_c=A_o=1,\ A_s=0\). Choose a sufficiently large **finite** \(\Lambda\), then a sufficiently small fixed \(\delta=b-a>0\), set \(K^2=\Lambda\delta\), and only then reduce the prescribed outer wall amplitude \(\epsilon\). The selected interfaces have a noncentral limiting displacement of order \(\delta\). The projected periodic translation stiffness has **negative sign** throughout the sufficiently large \(\Lambda\) regime proved here. This distinguishes exact equilibrium and field-line winding from ideal stability. [Eccentric force and free-boundary reduction](eccentric-response.md) · [N-220 winding targets and margins](../2026-12-09-shaped-wall/packet-certificate.md)

## The limiting interface penalty

Use the quadratic fixed-period static form and units of the eccentric response calculation, including the radial surface-area factors. Fix one nonzero longitudinal Fourier index \(n\), use angle around the common center \(d\), and write \(v_a,v_b\) for the two radial displacements. The core and exterior axial responses have radial Neumann derivatives \(i n A v_a,\ i n A v_b\) at their respective plasma faces, with one common Fourier convention and the appropriate outward-normal signs. The actual N-220 outer derivative is \(g=A\partial_z h\). Denote the two harmonic energies by \(E_c(v_a)\) and \(E_o(d;v_b,g)\); these include the fixed outer excitation in the exterior term. For minimization of the forced static quadratic response the middle contributes its Neumann energy and the two local radial-pressure terms. This follows directly by varying the quadratic form, giving the stress equation. Equivalently the negative fixed-period stationary shape energy in the companion calculation is one half of this minimized form up to a center-independent constant. In particular the second-order center force is \(+\frac12\nabla_d\min E\), with the same sign convention as there. For the magnetic part in a region carrying a fixed closed form \(\beta\) and its Neumann correction \(d\chi\), the identity \(\int|\beta+d\chi|^2=\int|\beta|^2-\int|d\chi|^2\) explains this sign. Applying it to \(\beta=K\,d\theta_d\) also gives the two local radial-strength terms by differentiating the domain integrals.

In a middle angular mode \(m\), take \(q=\log(r/a)\) and \(\tau=\log(b/a)\). Its potential satisfies
\[
 u_{qq}=(m^2+n^2r^2)u,\quad
 u_q(0)=imK v_a/a,\quad u_q(\tau)=imK v_b/b .
\]
For fixed \(m,n\), the bottom-left entry of the transfer matrix is \((m^2+n^2 b^2)\tau+O_{m,n}(\tau^2)\), the two diagonals are \(1+O_{m,n}(\tau^2)\) and the top-right entry is \(\tau+O_{m,n}(\tau^3)\). Substituting the two specified derivatives into the endpoint work \(\mathrm{Re}[\overline u\,u_q]_0^\tau\), using \(\tau\sim\delta/b\), gives
\[
 E_{s,m}\longrightarrow
    \Lambda\,\frac{m^2}{b(m^2+n^2b^2)}|v_{a,m}-v_{b,m}|^2 .
 \tag{1}
\]
The local static terms \(-K^2|v_{a,m}|^2/a^2+K^2|v_{b,m}|^2/b^2\) vanish in this limit. For \(m=0\) the middle Neumann data vanish identically. The limiting quadratic functional for a fixed \(n\) is thus
\[
 E_\Lambda(d)=\min_{v_a,v_b}\left\{E_c(v_a)+E_o(d;v_b,g)
    +\Lambda\sum_m\frac{m^2|v_{a,m}-v_{b,m}|^2}{b(m^2+n^2b^2)}\right\},
 \tag{2}
\]
with both interface radii equal to \(b\). For \(\Lambda=0\) this gives the mixed Dirichlet problem used to establish the positive small-coupling pinning coefficient. At \(d=0\) an incident angular order \(j=1\) or \(2\) excites only that order. As \(\Lambda\to\infty\), (1) then locks the two displacements together. The common axial Neumann data give matching radial derivatives, and stationarity in their common displacement gives matching potential traces since \(nA\ne0\). The limit is the unique original filled-disk N-220 harmonic, mode by mode.

## The sign at large coupling

For each finite \(\delta\) the scalar second-order wall response is radial in \(d\): longitudinal frequencies are orthogonal and exactly one signed angular order is imposed per positive longitudinal frequency. Rotation changes the individual complex source phase only. At \(d=0\) its translation derivative is therefore scalar, denoted \(H_{\delta,\Lambda}\operatorname{Id}\) in the force normalization. At fixed \(\Lambda\), it converges to \(H_\Lambda\operatorname{Id}\) computed from (2). Indeed a first center derivative at zero shifts angular order \(j\) by at most one and a second derivative by at most two, by rotational covariance of the circular reference. Only finitely many blocks of the forced quadratic systems enter. Their coefficients have limit (1), and their axial parts are strictly positive for \(n\ne0\), including \(m=0\). The same finite-block argument gives convergence of the centered shape Hessian as \(\Lambda\to\infty\) to that of the constrained problem \(v_{a,m}=v_{b,m}\) for \(m\ne0\): use common and relative displacement in each finite block and eliminate the positive relative diagonal tending to infinity. This justifies taking the large-coupling limit of the derivatives, as well as of the centered solutions.

The sign of \(H_\infty\) follows without inverting those blocks. If displacement differences are forbidden also in angular order zero, (2) gives the full-disk energy \(E_{\rm fill}\) at every center. The full harmonic matches the normal traces on any such artificial circle, and stationarity in its common displacement matches potential traces. Unlocking just the complex scalar \(\eta=v_{b,0}-v_{a,0}\), while minimizing over the common displacement, gives by completing the square
\[
 E_\infty(d)=E_{\rm fill}-\frac{|\ell_n(d)|^2}{D_n(d)},\qquad D_n(d)>0
 \tag{3}
\]
for each longitudinal frequency. Both axial Neumann forms are strictly positive for \(n\ne0\); prescribing a nonzero mean relative displacement has positive minimum cost, by the \(H^{-1/2}\) trace lower bound. This proves \(D_n>0\), with smooth dependence on \(d\) near zero by the common-displacement elliptic problem (or equivalently by solving the scalar jump transmission problem on the full disk). The linear work at the locked solution has magnitude
\[
 |\ell_n(d)|=b\,|nA|\,
   \left|\frac{1}{2\pi}\int_0^{2\pi}\phi_{\rm fill}(d+b e^{i\theta})\,d\theta\right|
   =b\,|nA|\,I_0(|n|b)|\phi_{\rm fill}(d)|.
\]
The first identity uses the boundary work of the axial harmonic against the extra mean relative displacement in the normalization of the preceding memo. The second follows by averaging \(\Delta_\perp\phi=n^2\phi\) in polar coordinates about \(d\): the regular angular mean at radius \(r\) equals \(I_0(|n|r)\phi(d)\). The original mode has \(\phi_{\rm fill}(d)\propto I_j(|n||d|)e^{ij\arg d}\). Each nonzero \(j=1\) mode contributes a strictly negative multiple of \(|d|^2\) to (3), while \(j=2\) first contributes at fourth order. N-220 has a nonzero \(j=1\) packet, as its prescribed dipolar jet is nonzero. Summing the energies over distinct \(n\) proves \(H_\infty<0\), and hence \(H_\Lambda<0\) for every sufficiently large finite \(\Lambda\). This also shows by continuity that some intermediate coupling has zero centered stiffness, since the uncoupled value at \(b=0.999\) is positive. Simultaneous target winding and positive stiffness at an intermediate coupling require a separate test. [Original dipolar packet](../2026-12-09-shaped-wall/packet-certificate.md) · [Positive uncoupled Hessian](eccentric-response.md)

## Uniform center estimates as the layer thins

At any fixed large \(\Lambda\) consider \(\delta\to0\). The straight axial forms on the core and exterior give uniform \(H^{-1/2}\) lower bounds for the two displacements at each forced \(n\), for \(a\) near \(b\) and on a fixed small ball of centers well inside the outer clearance. The middle form and its local terms have negative part bounded by
\[
 C K^2\!\sum_{m\ne0}\frac{n^2b^2}{m^2+n^2b^2}|v_{a,m}|^2+C K^2|v_{a,0}|^2 .
\]
This follows from the comparison with the exact \(n=0\) annular mode form in the straight analysis. Since \(K^2=\Lambda\delta\), the negative part is absorbed by half the core axial bound for small \(\delta\). All these estimates concern a finite set of nonzero longitudinal \(n\). [Annular form and comparison](neutralized-sheets.md)

There is a uniform high-angular-regularity estimate despite the thin layer. In coordinates centered at \(d\), subtract the concentric forced-\(n\) operator \(T_\delta(0)\) from \(T_\delta(d)\). The difference \(S(d)\) acts only through the **exterior** Neumann map. It is smoothing, with bounded center derivatives of any fixed order on that small ball, independent of \(\delta\). One proof subtracts the screened exterior-disk solution on the unbounded exterior of the circle \(r=b\), which has the same singular trace operator for all centers. The residual solves a homogeneous inner Neumann problem forced at the distant outer wall. Separation from that boundary and elliptic boundary regularity bound every angular derivative near the inner circle by the original \(H^{-1/2}\) datum. A chart translating a whole collar of the inner circle gives the same statement after center differentiation. Similarly the imposed outer load \(f(d)\) is smooth in the angle and in \(d\).

In centered coordinates \(T_\delta(0)\) is diagonal in angular Fourier order, with two-by-two blocks of inverse norm at most \(C_n(1+|m|)\), by the preceding uniform lower bound. Thus \(T_\delta(0)^{-1}:H^{k+1}\to H^k\) is bounded uniformly for each fixed \(k\). Apply it to \(f(d)-S(d)v_\delta(d)\), first using the uniform weak bound and then differentiating in \(d\). The solution and its first several center derivatives are uniformly bounded in all fixed angular norms, with constants allowed to depend on \(\Lambda\) and the fixed outer gap. In particular \(v_\delta(d)-v_\delta(0)=O_\Lambda(|d|)\) in each such norm. Since the stationary response is its fixed-displacement term plus half its load paired with its solution, the same argument bounds the higher center derivatives of the reduced scalar energy. This supplies a uniform neighborhood for the following center selection.

For \(\kappa/\epsilon^2\to\lambda=2^{37}\) the bend force is
\[
 V_\delta=-[A^2(b^2-a^2)+K^2\log(b/a)]e_x=O_\Lambda(\delta).
\]
The pure-wall force vanishes at zero exactly and has derivative \(H_{\delta,\Lambda}\operatorname{Id}\to H_\Lambda\operatorname{Id}\ne0\). Uniform continuity of that derivative follows from the preceding uniform higher derivatives. Accordingly there is a simple reduced root \(d_\delta=O_\Lambda(\delta)\); at leading order \(d_\delta=\lambda[A^2(b^2-a^2)+K^2\log(b/a)]e_x/H_{\delta,\Lambda}+O_\Lambda(\delta^2)\). It lies on the negative \(x\) side in this sign convention. At each fixed positive \(\delta,K\) the full one-cell complementary derivative is elliptic, with only the common translations removed. The two-stage implicit function theorem gives exact free interfaces for the original wall at sufficiently small \(\epsilon\), as in the companion proof. The limit does not require a \(\delta\)-uniform bound for this full inverse. Core pressure is \(p_c=K^2(a^{-2}-b^{-2})/(2\mu_0)\sim\Lambda\delta^2/(\mu_0 b^3)>0\) in the chosen magnetic units. The middle pressure tends to \(A^2/(2\mu_0)\), and Ampère circulation outside remains identically zero. [Free-boundary and integer-cell specialization](eccentric-response.md)

## Why the second-order core mean stays under control

Expand the core potential about its translated straight disk as \(Az+\epsilon f_1+\epsilon^2 f_2+\cdots\), and its radius as \(a+\epsilon v_1+\epsilon^2v_2+\cdots\). Exact tangency gives, on \(r=a\),
\[
 f_{1,r}=A v_{1,z},\qquad
 f_{2,r}= A v_{2,z}-v_1f_{1,rr}
          +a^{-2}v_{1,\theta}f_{1,\theta}+v_{1,z}f_{1,z}.
 \tag{4}
\]
The radial and angular coordinates here are about the reference core center. The metric bend by \(O(\epsilon^2)\) has no transverse gradient for the pure axial one-form and changes the \(O(\epsilon)\) tangency terms only at order three. The axial form \(dz\) is exactly harmonic on a longitudinally invariant core even when bent. Thus \(f_2\) at the order needed for the mean solves the ordinary straight harmonic equation. An \(O(\epsilon)\) center correction changes the first-order packet at next order through nonzero longitudinal frequencies; a constant-in-\(z\) translation in \(v_1\) also has zero mean product with any linear first-packet term.

Longitudinal averaging kills \(A v_{2,z}\) **exactly**, even if \(v_2\) has large norms from the almost singular static mean blocks. At \(d=0\) all surviving quadratic pairs in (4) have zero angular index, since the centered transmission preserves the unique helicity at each \(n\). The mean core potential is a regular axisymmetric harmonic function of two variables and hence constant. At \(d=d_\delta\), the uniform high-angular-norm bound for \(v_1\), its \(O_\Lambda(|d|)\) variation and disk Neumann regularity give
\[
 \|\nabla_\perp\langle f_2\rangle_z\|_{C^k(\text{original collars})}
       \le C_{k,\Lambda}|d_\delta| .
\]
For example subtract the centered quadratic boundary data, use the bounded disk Neumann inverse on the mean-zero subspace, then restrict to the interior collars. The varying disk radius \(a\) stays in a compact interval about \(b\). This step involves neither the second derivative of the full static inverse nor its limit as \(\delta\to0\). The remaining, oscillatory part of \(f_2\) affects the higher-order return-map remainder. It is bounded for each fixed \(\delta,\Lambda\) before taking \(\epsilon\to0\).

The averaged second-order transverse return field involves this mean gradient and quadratic expressions in \(f_1\) and its longitudinal primitive. There is no first-order mean. At \(d=0\) and fixed \(\Lambda\), the finitely many first-packet coefficients converge as \(\delta\to0\) by (1). As \(\Lambda\to\infty\) their limiting values converge to the N-220 coefficients. At the selected center \(d_\delta\), the extra angular sidebands and the coordinate translation have size \(O_\Lambda(|d_\delta|)\) in every fixed interior norm. Thus for any required finite \(C^k\) tolerance one can first choose finite large \(\Lambda\), then choose fixed small \(\delta\), to put the averaged field within that tolerance of N-220's original integrable twist field on slightly enlarged collars.

Finally the one-cell Poincaré map has the usual second-order averaging expansion, and \(N=\lceil 2^{-37}\epsilon^{-2}\rceil\) iterates converge at fixed \(\Lambda,\delta\) to the time-\(2\pi\,2^{-37}\) averaged map. The core field keeps positive longitudinal component. Its section map has the magnetic-flux intersection property on the filled disk, and its section flux form tends smoothly to the original area form. The exact-map invariant-curve criterion on the two separated original collars therefore gives both prescribed Diophantine maps of the circle, with rotations \(\sqrt2/8,\sqrt2/2\), for all sufficiently small \(\epsilon\). This uses closeness to the original integrable map. No integrability of the eccentric averaged field or diagonal twist formula for its mixed angular modes is required. [N-220 averaging and torus construction](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Certified target brackets](../2026-12-09-shaped-wall/packet-certificate.md)

The same interior convergence in \(C^1\) preserves any of the strict regular-level axial mirror cuts chosen on the original first-strength packet at \(r=1/2\). Taking the first two parameter choices to cover those finite margins as well gives the companion \(k\)-bounce collisionless guiding-centre cohort between the two tori. Its whole-core Maxwellian mass is bounded below by \(c\sqrt\epsilon\) in that specified birth experiment; its constants and the admissible amplitude have no evaluated operating values here. This uses axial reversal and finite-time drift control. Persistence of the original all-time three-dimensional strength pocket requires its higher-order cancellations, which have not been shown. [Regular-level mirror and bounce estimates](stable-core-wells.md)

The negative sign above is the curvature of the static fixed-period center force and hence the sign of its projected periodic translation coefficient. Ideal-MHD instability of the *bent* equilibrium requires an admissible frozen-flux, adiabatic perturbation giving negative energy. In particular the angular-mean displacement difference that produces (3) is precisely a sector where the middle poloidal field has zero normal Neumann data and the ideal energy need not attain its harmonic lower bound. No all-Bloch stability or physical instability result is obtained by identifying the static stiffness alone.
