# Convex angular pressure at the shaped material

| Field | Value |
|---|---|
| ID | N-371 |
| Kind | Instantaneous curved-wall kinetic force identity and whole-wall heat exclusion |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 material graph, N-292 material power bound, N-360 specular derivative, N-369 tangent rotation families |
| Requires | A classical specular gas-side kinetic trace at the tested time, integration of its derivatives against the pressure weight, and the stated parity of its electric, magnetic and source terms. The heat conclusion also assumes the operating mixture, local wall pressure floor and occupation ceiling. |
| Produces | At a strictly elliptic point, a convex pressure-weighted angular law on the tangent momentum disk can satisfy scalar C4 only if it is affine. At the N-220 pressure floor this forces at least 495 kW/m² of gross whole-wall mean power for the sufficiently weak fixed packet if the convexity test holds on the elliptic patch. At the nominal loading, a stated positive force tolerance still forces over 478 kW/m². |
| Status | The manuscript derives the curved-wall kinetic identity and curvature expansion. Lean proves circular angular integration by parts, almost-everywhere vanishing of a convex Hessian, the positive-superlevel area estimate the fixed-parameter curvature determinant, and exact and finite-tolerance kinetic bounds. |
| Last updated | 11 December 2026 |

A distribution can place almost all of its pressure in directions tangent to the material and still fail scalar force balance. For convex angular laws, the failure has a signed local test. The same test covers jointly varying angular and energy spectra, and it needs no choice of beam axes. On the actual weakly shaped torus, the portion of the wall to which the test applies has enough area to violate the 600 W/m² gross power limit even under a whole-wall mean. [Rotation-family preparation](shaped-wall-rotation-orbits.md) · [Normal pressure and gross incidence](shaped-wall-harmonic-pulse-wall-exclusion.md)

## The angular law on a tangent disk

Fix a wall point, an outward normal \(n\), an orthonormal tangent pair \(e_1,e_2\), and a time \(t_0\) of a classical kinetic history on the gas side. For \(r=|\boldsymbol p|>0\), write \(\omega=\boldsymbol p/r,\ u=\omega\cdot n,\ w_i=\omega\cdot e_i\). The vector \(w\) lies in the closed unit disk. Specularity identifies the two directions at each \(w\), making the wall trace a function \(F_s(y,r,w)\) for each species \(s\). Assume it is twice continuously differentiable in the disk coordinates, with sufficient radial domination to differentiate the pressure moments. This regularity holds for smooth specular sphere traces: near its rim, a smooth function even in \(u\) is smooth in \(u^2=1-|w|^2\). The proof also works directly with smooth disk data. The angular average \(\langle\cdot\rangle\) is uniform spherical probability. Define
\[
 W_s(r)=\frac{4\pi}{3}r^3 V_s(r),\qquad
 G(y,w)=\sum_s\int_0^\infty W_s(r) F_s(y,r,w)\,dr,\qquad
 p=\langle G\rangle ,
\]
where \(V_s(r)\) is the relativistic particle speed. Thus \(p\) is a third of the measured raw kinetic stress trace. For the even traces below it suffices for the single aggregate \(G\) to be convex in \(w\). Species can have different angular shapes at every energy, wall point and time.

First suppose \(E=0\) and the wall traces at the prepared instant are also even under full momentum reversal. Specularity is imposed throughout a time interval containing the instant or up to an endpoint with the required one-sided derivatives. The result takes no stationarity of the interior or neighboring-time full parity as a hypothesis. A single snapshot without any boundary transport or differentiated specular law would give no normal pressure derivative. Specular particle reflection and perfectly conducting field boundary conditions also occur in bounded-domain relativistic Vlasov–Maxwell theory. [Nguyen and Strauss, *Stability Analysis of Collisionless Plasmas with Specularly Reflecting Boundary*](https://epubs.siam.org/doi/10.1137/110859695)

## A normal derivative at one prepared time

At fixed Cartesian momentum, decompose the stationary material derivative along a tangent vector \(v\) using
\[
 D_v e_j=\nabla^W_v e_j-\mathrm{II}(v,e_j)n,\qquad
 \mathrm{II}(v,z)=\langle D_v n,z\rangle .
\]
In the Vlasov equation the coefficient of \(\partial_n f_s\) after dividing by speed is \(u\). Solve for this normal derivative on a symmetric angular cut \(|u|>\eta\). The term \(-\partial_t f_s/(V_su)\) integrates to zero under \(u\mapsto-u\) because the material and its reflection are stationary and the specular equality can be differentiated in time. The spatial variation of the framed law \(F_s(y,r,w)\) at fixed \(w\), and the intrinsic parts \(\nabla^W_v e_j\) of its moving-frame derivatives, likewise give odd integrands under this same reflection. The magnetic derivative \(-q_s(\omega\times B)\cdot\nabla_\omega f_s/(r u)\) integrates to zero under full reversal, since the rotational derivative preserves the instantaneous full parity. No spatially constant spectrum or axis is used here.

Only the normal part of \(D_v e_j\) survives. It supplies a factor of \(-u\), cancelling the streaming division and the overall minus sign. Removing the symmetric cut by dominated convergence for the unsplit classical pressure derivative gives the exact wall identity
\[
 \partial_n p=\sum_{i,j}\mathrm{II}_{ij}\Gamma_{ij},\qquad
 \Gamma_{ij}=\langle w_i\partial_jG\rangle
            =\langle u^2\partial_{ij}G\rangle.                               \tag{1}
\]
In particular the result is independent of the choice or regularity of principal directions in a neighborhood. Only the local tangent frame was differentiated. No singular pieces have been assigned separate ordinary integrals across grazing.

The Hessian identity in (1) can be obtained from the disk density \(dw/(2\pi\sqrt{1-|w|^2})\). Integration by parts uses \(\partial_i\sqrt{1-|w|^2}=-w_i/\sqrt{1-|w|^2}\); the boundary flux vanishes. For a proof that avoids a singular density, rotate the momentum between directions \(e_i\) and \(n\), fixing its other tangent component. Along each circle \(w_i=a\sin t,\ u=a\cos t\). The derivative of \(a\cos t\,\partial_jG\) is \(-w_i\partial_jG+u^2\partial_{ij}G\). Its integral over a full period is zero. Uniform sphere measure disintegrates into these uniform circles and the uniform remaining coordinate. This also proves that \(\Gamma\) is symmetric. [Formal circular identity](../../PlasmaLean/Design/ConvexAngularPressure.lean)

For an even zonal law \(A(\omega\cdot a)\) about a unit tangent director, (1) reduces to \(\partial_n p=P_{\rm shell}[A(1)-\bar A]\mathrm{II}(a,a)\) with \(\bar A=\langle A\rangle\), using \(\langle zA'(z)\rangle=A(1)-\bar A\). This reduction uses no convexity. The normalized lobe \((2L+1)z^{2L}\) contributes \(2L P_{\rm shell}\mathrm{II}(a,a)\); a positive mixture of these lobes has strictly positive slope at every strictly elliptic point carrying it. A hollow angular maximum can change this test. For instance \(A(z)=z^{2L}[1+L(2L+3)(1-z^2)]\) has unit mean and unit endpoint value, hence zero first slope, even though it is nonconstant and strongly tangent-concentrated.

## What a convex spectrum permits

At a strictly elliptic point choose a principal frame for the single evaluation, with \(k_1,k_2>0\). If \(G\) is convex, \(\nabla_w^2G\) is positive semidefinite. Equation (1) integrates the nonnegative function \(u^2(k_1G_{11}+k_2G_{22})\). Its integral vanishes only when both diagonal entries vanish throughout the open disk. Indeed the disk measure has positive mass on every open interior subset. The principal-minor condition \(|G_{12}|^2\le G_{11}G_{22}\) then forces the remaining entry to vanish. Integration along segments makes \(G\) affine across the whole disk. Conversely an affine angular law has zero curvature term. With full reversal \(G\) is even and affine forces it to be constant. Pressure-weighted angular isotropy follows, without asserting isotropy of individual species or energy shells. Every nonaffine convex aggregate therefore has strictly positive outward normal scalar pressure derivative there.

With full parity the material current is zero. At the tested time impose the actual normal scalar force equation \(\partial_n p=(j\times B)\cdot n\), as follows from C4 and Ampère with zero displacement current. Any nonaffine convex preparation at an elliptic point now fails C4, even if its angular law immediately changes thereafter. A classical solution continuous in the force residual fails over a positive neighboring duration at such a point, whose length is not quantified. If only the pressure floor and success of C4 are given, the alternative is affine angular data there. Affine data have \(\langle 3u^2G\rangle=\langle G\rangle\) because the odd linear part integrates to zero and \(\langle u^2\rangle=1/3\). The particle normal stress therefore equals the measured scalar pressure. An instantaneous test produces an instantaneous power bound. A time-averaged bound needs the same conditions throughout the times being averaged.

There is also a quantitative statement for weakening C4. Taking $w=w_i$, $u=a\cos t$, $w_i=a\sin t$ on the same circles, differentiate
\[
 u w_i G+\frac13u^3\partial_iG .
\]
The derivative is $(u^2-w_i^2)G+u^4\partial_{ii}G/3$. Summing its vanishing circle averages over $i=1,2$, and using $P_{nn}=3\langle u^2G\rangle$, gives
\[
  3(p-P_{nn})=\langle u^4\Delta_wG\rangle .
\]
Consequently a convex aggregate at an elliptic point satisfies
\[
  \partial_n p-(j\times B)\cdot n\ \ge\
  k_{\min}\langle u^2\Delta_wG\rangle\ \ge\ 3k_{\min}(p-P_{nn})\ \ge\ 0.        \tag{2}
\]
The same statement uses the even aggregate and the magnetic cancellation in the extensions below. Thus a measured force error $e$ permits at most $e/(3k_{\min})$ of pressure anisotropy in this direction.

There is a necessary condition on **nonconvex** candidate spectra as well. Write the spectral decomposition of the even angular Hessian as $H=H_+-H_-$ with $H_\pm$ positive semidefinite, and let $S$ be the outward shape operator at the elliptic point. For the signed normal residual $F$, subtract $3k_{\min}(p-P_{nn})$ from (1). The resulting test is $\langle u^2 (S-k_{\min}u^2 I):H\rangle$. Since $0\le S-k_{\min}u^2 I\le k_{\max} I$, the positive part can only increase it and the negative part costs at most $k_{\max}\langle u^2\operatorname{tr}H_-\rangle$. Hence any pressure-carrying trace with $|F|\le e$ must satisfy
\[
 \left\langle u^2\operatorname{tr}H_-\right\rangle
 \ \ge\ \frac{3k_{\min}(p-P_{nn})-e}{k_{\max}}.                           \tag{3}
\]
This measures how much negative curvature in the angular law is required, with its location in pitch weighted by $u^2$. For example, at $p\ge480000$ Pa and local gross power at or below $100453053$ W/m², the N-292 moment inequalities force $p-P_{nn}>50000$ Pa under the operating material assumptions. At exact balance (3) then requires negative angular curvature of more than $150000\,k_{\min}/k_{\max}$ Pa. A positive lower bound on the size of the required nonconvex part remains whenever the permitted force error is below the corresponding numerator.

The following modifications of (1) clarify the role of parity and Maxwell's law.

- A volume collision or source term whose value on the material is invariant under \(u\mapsto-u\) still contributes zero on the symmetric cut after division by \(V_su\). This holds, for example, for an operator equivariant under simultaneous orthogonal reflection of all the local species' specular momentum laws. An arbitrary source can supply normal force.
- An instantaneous momentum-resolved charge pairing \(\sum_s q_sF_s(y,r,w)=0\) on the wall permits arbitrary electric field in the kinetic identity. On every truncated angular domain, the electric term contains \(W_s q_s(E\cdot\nabla_{\boldsymbol p} F_s)/(V_su)\): the speed cancels, and the remaining radial and angular gradient acts on the identically zero charge sum at fixed material point. This holds for the actual common-momentum D/T/e preparation. For purely magnetic C4 one also needs the normal component of the displacement-current force to vanish. A stationary perfectly conducting wall with \(E_{\tan}=0\) throughout gives \((\partial_t E\times B)\cdot n=0\). If scalar force instead involves \(\rho E\), the same pairing gives \(\rho=0\).
- Some prepared traces with tangential current are included. Suppose the full-reversal odd part of each \(F_s\) is a linear function \(b_s(y,r)\cdot w\). For tangent \(B\), the magnetic term on the symmetric cut reduces, after removing the cut, to \(-\sum_s\int (q_s/r)W_s(n\times B)\cdot\langle\nabla_w F_s\rangle\,dr\) at the wall. Its even part averages to zero. For the affine odd part \(\langle\nabla_w(b_s\cdot w)\rangle=b_s=3\langle w(b_s\cdot w)\rangle\), so it gives exactly \((j\times B)\cdot n\). Thus (1) applies to the **normal scalar force residual** after subtracting that magnetic force. Affine odd parts do not affect normal stress, scalar pressure or one-way energy incidence. In fact only the first tangent-azimuth Fourier harmonic of the odd part contributes to either vector average. Under rotations of the disk, both vector integrals transform in the weight-one representation. Thus arbitrary odd harmonics of order three or higher are also permitted. The curvature term sees only the even part of the aggregate, since the Hessian of its odd part is odd. Under this extension it suffices that the even part be convex: at an elliptic point C4 forces that even part to be constant, again giving equality of normal and scalar stress. For other first-harmonic profiles the difference of the two vector averages gives the exact magnetic residual.

## How much of the actual material is elliptic?

For the fixed N-220 packet use minor-length units \(\ell=1\) and the physical one-cell wall graph \(r=1+\epsilon h(\theta,\sigma)+\epsilon^2k(\theta,\sigma)\). The bend \(1/N=O(\epsilon^2)\). In the \(\mathrm{II}=\langle Dn,\cdot\rangle\) convention the coordinate coefficients are
\[
 \mathrm{II}_{\theta\theta}=1+O(\epsilon),\quad
 \mathrm{II}_{\theta\sigma}=O(\epsilon),\quad
 \mathrm{II}_{\sigma\sigma}=-\epsilon h_{\sigma\sigma}+O(\epsilon^2).
\]
The last expression follows by differentiating \(X_\sigma=e_\sigma+\epsilon h_\sigma e_r+O(\epsilon^2)\) and using \(\mathrm{II}_{\sigma\sigma}=-n\cdot X_{\sigma\sigma}\). The surface metric determinant is \(1+O(\epsilon)\). Restoring units, \(K\ell^2=\epsilon f+O(\epsilon^2)\) uniformly, with \(f=-h_{\sigma\sigma}\). The larger principal curvature stays positive. The explicit graph \(h\) contains 26 real helical cosines at distinct positive longitudinal frequencies \(1,\ldots,26\), each with amplitude \(u'_\nu(1)/\nu\). At least one coefficient is nonzero by the constructed harmonic jet and the positive radial derivative of each nonzero Bessel mode. Thus \(f\) is nonzero, has mean zero on the parameter torus and contains at most \(D=52\) complex Fourier characters. The second-order graph does not enter this count. [Original graph recipe and coefficient count](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [One-cell geometry and nonvanishing mode](shaped-wall-gyrotropic-wall-compatibility.md)

Use probability Haar measure on the cell, and let \(M=\|f\|_\infty>0\). Cauchy–Schwarz on its finite Fourier expansion and orthogonality give \(M^2\le D\int f^2\). Also \(f^2\le M|f|\) and zero mean gives \(\int|f|=2\int f_+\). Hence \(\int f_+\ge M/(2D)\). Splitting at \(M/(4D)\) gives
\[
  |\{f>M/(4D)\}|\ \ge\ \frac{1}{4D}\ \ge\ \frac1{208}.
\]
For all sufficiently small positive amplitudes this set consists only of strictly elliptic points, by the uniform curvature remainder and the fixed positive margin. The ratio of physical normalized area density to the probability parameter measure tends uniformly to one. Its lower bound can be taken as \(0.99\) on the whole cell, and repeating all cells introduces no further factor. The physical material fraction of this elliptic set is at least \(0.99/208\). For the actual packet the next calculation gives the explicit sufficient geometric threshold $0<\epsilon\le10^{-15}$. Uniform dilation of a fixed admissible member preserves these signs and fractions. Other requirements on the confinement solution have their own smallness thresholds.

### An explicit threshold from the actual coefficients

Set $H=1+\kappa r\cos\theta$, $\kappa=1/N\le 2^{37}\epsilon^2$ and $m=e_r-(r_\theta/r)e_\theta-(r_\sigma/H)e_\sigma$. This outward normal before normalization satisfies $m\cdot X_\theta=m\cdot X_\sigma=0$. Differentiating the exact toroidal embedding, the unnormalized second form $b_{ij}=-m\cdot X_{ij}$ has entries
\[
\begin{aligned}
 b_{\theta\theta}&=r-r_{\theta\theta}+2r_\theta^2/r,\\
 b_{\theta\sigma}&=-r_{\theta\sigma}+r_\theta r_\sigma/r+(r_\sigma/H)H_\theta,\\
 b_{\sigma\sigma}&=-r_{\sigma\sigma}+\kappa H\cos\theta
       +\kappa H(r_\theta/r)\sin\theta+2\kappa r_\sigma^2\cos\theta/H .
\end{aligned}
\]
Using the outward-rounded Fourier tables, each of $h,h_\theta,h_{\theta\theta}$ is bounded in absolute value by $2\cdot10^9$, and $h_\sigma,h_{\theta\sigma}$ by $2.4\cdot10^{10}$. Every derivative of $k$ through total order two is bounded by $7\cdot10^{22}$. At least one real cosine coefficient of $f$ exceeds $6\cdot10^{10}$ in absolute value, so $M>3\cdot10^{10}$ by Fourier projection. The following reproduces those comparisons using integer enclosures. Run it from the primary packet's computations directory. [Original coefficient exporter](../reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py)

~~~python
import wall_fourier as wall

h, k = wall.wall_coefficients()
scale = wall.fp.SCALE

def majorant(table, a, b):
    return sum(abs(j)**a * n**b * v.magnitude_upper()
               for (j, n), v in table.items())

assert len(h) == 26
assert majorant(h, 0, 2) < 3 * 10**11 * scale
assert max(majorant(h, a, 0) for a in range(3)) < 2 * 10**9 * scale
assert max(majorant(h, a, 1) for a in range(2)) < 24 * 10**9 * scale
assert max(majorant(k, a, b) for a in range(3)
           for b in range(3-a)) < 7 * 10**22 * scale
assert max(n*n*max(v.lo, -v.hi, 0) for (_, n), v in h.items()) > 6 * 10**10 * scale
~~~

For $0<\epsilon\le10^{-15}$ these bounds give $0.999<r,H<1.001$, $|r_\theta|,|r_{\theta\theta}|<3\cdot10^9\epsilon$ and $|r_\sigma|,|r_{\theta\sigma}|<3\cdot10^{10}\epsilon$. The displayed entries then give $b_{\theta\theta}>0.99$, $|b_{\theta\sigma}|<4\cdot10^{10}\epsilon$ and $|b_{\sigma\sigma}-\epsilon f|<8\cdot10^{22}\epsilon^2$. On the chosen superlevel set $b_{\sigma\sigma}>6\cdot10^7\epsilon$. Hence $b_{\theta\theta}b_{\sigma\sigma}-b_{\theta\sigma}^2>0$. Finally $J=rH\sqrt{1+(r_\theta/r)^2+(r_\sigma/H)^2}$; the same bounds put $\min J/\max J>0.99$. This obtains both the sign and the required normalized area density with one fixed bound on $\epsilon$. Including $\|h_{\sigma\sigma}\|_\infty<3\cdot10^{11}$ from the same coefficient sums gives $b_{\theta\theta}+b_{\sigma\sigma}<2$ on the patch. Its determinant exceeds $5.7\cdot10^7\epsilon$, so the smaller eigenvalue of $b$ exceeds $2.85\cdot10^7\epsilon$. The metric's largest eigenvalue is below $1.01$ by its exact Gram matrix, and $|m|<1.01$. The actual dimensional minimum principal curvature consequently obeys $k_{\min}>10^7\epsilon/\ell$.

Suppose the tested material has the locally neutral N-292 operating mixture, the electron occupation ceiling, passive one-way return and a scalar pressure at least \(429000\) Pa on this elliptic set. The pressure floor at a core readout alone is insufficient without a physical connection to the material. Convexity there and successful scalar C4 force equality of normal and scalar pressures. The N-292 local bound gives gross charged incidence above \(104000000\) W/m² on the set. With nonnegative power elsewhere the whole-wall mean is at least
\[
          104000000\frac{0.99}{208}=495000\ {\rm W/m^2}.
\]
The bound also holds for a time-averaged measurement if its hypotheses hold throughout the averaging interval, or scales with the corresponding area–time fraction. In the limiting sufficiently weak family one may use any fixed threshold \(\tau M\), \(0<\tau<1/(2D)\), for a parameter fraction at least \(1/(2D)-\tau\). Sending \(\tau\) down to zero after the shaping limit gives a lower limit of \(1/104\) for the physical elliptic fraction and \(1\) MW/m² for the corresponding mean under the same material hypotheses. The explicit 495 kW/m² lower bound already applies to each sufficiently weak fixed member. These calculations concern gross incident power in the material frame. [Pressure and heat estimate](shaped-wall-harmonic-pulse-wall-exclusion.md) · [Lean angular, measure and area estimates](../../PlasmaLean/Design/ConvexAngularPressure.lean)

For example, let the actual material scalar pressure reach at least $480000$ Pa on that elliptic set, as at the $480652.9902$ Pa nominal loading. Permit an absolute normal force residual as large as $1.5\cdot10^{12}\epsilon/\ell$ Pa/m, where $\ell$ is the minor length in metres. Equation (2) still gives $P_{nn}\ge p-50000$ Pa. It follows that $P_{nn}\ge429000$ Pa and $429p\le481P_{nn}$. The other N-292 wall bound now gives more than $100453053$ W/m² on the set, or over $478000$ W/m² averaged over the whole wall. The physical tolerance changes with shaping and vessel size. It does not furnish a size-independent absolute force threshold. [Native finite-tolerance kinetic certificate](../../PlasmaLean/Design/ConvexAngularPressure.lean)
