# An incompressible helical displacement rules out the second exterior tilt

| Field | Value |
|---|---|
| ID | N-327 |
| Kind | Explicit ideal perturbation, fixed-clearance exclusion and choice of exterior winding |
| Addresses | G-1, G-8, Q-39 |
| Depends on | N-220 bent core, N-318 fixed-pressure Hamiltonian and marked surfaces, N-326 linked-flux extension for a rigid liner |
| Dependency requirement | A uniform 5 T axial guide and constant 480652.9902 Pa hot pressure in the straight limit, a free sharp sheet on the wide third surface, and the N-318 exterior trace at the indicated one-cell tilt |
| Produces | Negative full-device ideal direction at the second tilt for any fixed positive minimum clearance in the weak-shaping limit, and a higher tilt passing the entire polynomial trial family |
| Status | Lean verifies the polynomial divergence identity and radial integral, limiting sign and quantitative margins at both tilts, and the convergence implication. The curved trial, gauge extension and energy-principle identification use the manuscript arguments. |
| Last updated | 11 December 2026 |

At the N-318 wide core pressure, changing the exterior cell rotation from \(\sqrt2/8\) to \(\sqrt2/4\) makes the rigid helical translation cost positive magnetic energy at resonance. An axial displacement that leaves the same surface motion lowers the core cost enough to make the corrected trial **unstable at both tilts**. For any prescribed positive minimum liner clearance, every sufficiently weakly shaped member at the second tilt admits this negative ideal-energy direction. Choosing \(1/\sqrt6\) for the exterior cell rotation instead gives positive limiting energy throughout the trial family below and retains the original two inner marked rotations. The quantitative statements concern the four-metre length scale and original 5 T guide. [Fixed guide and pressure](shaped-wall-fixed-guide-tilted-sheet.md) · [Rigid translation and linked flux](shaped-wall-tilted-liner-gap.md) · [Lean results](../../PlasmaLean/Design/HelicalTrialTilt.lean)

## A polynomial perturbation of the hot core

In the straight cylinder let \(a=4A\) metres, \(0.68<A<0.70\), let \(u\) be physical axial distance and let \(\phi=\theta-ku\). At real axial wave number \(k\) and arbitrary constant \(b\in\mathbb R\), use the following **real** displacement:

\[
 \xi_r=\cos\phi,\qquad
 \xi_\theta=-(1-bk^2r^2)\sin\phi,\qquad
 \xi_u=bkr\sin\phi .
\]

For \(b=0\) its transverse part is the usual rigid translation in the direction \((\cos ku,\sin ku)\). To verify regularity at the axis, write \(x=r\cos\theta,\ y=r\sin\theta\). Then \(r\sin\phi=y\cos ku-x\sin ku\), and \(r e_\theta=(-y,x)\). The two added terms are respectively quadratic and linear polynomials in \((x,y)\), with smooth axial coefficients. At positive radius the cylindrical divergence is

\[
 r\operatorname{div}\xi
 = [1-(1-bk^2r^2)-bk^2r^2]\cos\phi=0 .
\]

The normal displacement at the circular sheet is \(\eta=\cos\phi\) independently of \(b\). The inner constant field \(B_0 e_u\) has zero bulk current, and the ideal Eulerian magnetic perturbation is \(B_0\partial_u\xi\). The compressional term vanishes. After integrating squared sine and cosine in \(\theta\), \(\int |\partial_u\xi|^2=k^2\int|\xi|^2\). The radial moment has the elementary antiderivative

\[
 \int_0^a r [1+(1-bk^2r^2)^2+b^2k^2r^2] \,dr
 =a^2+\frac{(b^2-2b)k^2a^4}{4}+\frac{b^2 k^4a^6}{6}.
\]

Dividing the core contribution by \(\int_\Sigma\eta^2\,dS\) therefore gives \(a B_0^2 k^2 H_b(t)\) with \(t=(ak)^2\) and

\[
 H_b(t)=1+(b^2-2b)t/4+b^2t^2/6
       =1-t/4+(b-1)^2t/4+b^2t^2/6.
\]

At \(0<t<3/2\), \(H_1(t)<1=H_0(t)\). This elementary trial reflects the corresponding exact cylindrical minimization, whose radial potential is a modified Bessel function. The polynomial calculation suffices for the signs below. [Cylindrical minimizer in the supplied stability study](../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex) · [Modified Bessel derivatives](https://dlmf.nist.gov/10.29)

## The two exterior rotations

The limiting exterior field on the circular sheet is \(z e_u+v e_\theta\), with \(v/a=z\rho/4\) and \(k=\rho/4\) at resonance. Its normal pressure-derivative contribution to \(2\mu_0\delta W/\int_\Sigma\eta^2\) is \(-v^2/a\). The exterior normal perturbation vanishes exactly in the cylinder at this resonance. The resulting coefficient is

\[
        a k^2\big[25 H_b(t)-z^2\big],
 \qquad t=A^2\rho^2,\qquad
 z^2(1+t)=25+2\mu_0P,\quad P=480652.9902\ {\rm Pa}.
\]

For \(\rho=\sqrt2/4\) one has \(0<t\le0.06125\). In this range
\((1+t)H_1(t)=1+3t/4-t^2/12+t^3/6\le1+3t/4\). With \(\mu_0\ge1.256\times10^{-6}\), the bracket is strictly below \(-0.05\ {\rm T^2}\), giving a normalized energy coefficient below **\(-0.001\ {\rm T^2/m}\)**. At the original smaller tilt \(\sqrt2/8\), the strict reduction improves the already negative rigid trial. Both conclusions permit arbitrary supported windings beyond a rigid liner that leaves a fixed positive minimum clearance. They concern the sharp free sheet, and the shaping threshold may depend on that clearance. [Original negative trial and ideal-energy assumptions](shaped-wall-tilted-liner-gap.md)

To pass to the shaped device choose the integer nearest \(N\rho\), put \(k_N=n/(4N)\) and use the same smooth Cartesian polynomial in each bent cross-section with phase \(k_Nu\). The resulting displacement is single-valued on the full torus. The rotating radial frame contributes \(O(1/R_0)\) derivatives. The convergences of the guide, surface, and exterior trace in N-318 imply convergence of the normalized bulk and surface energies, uniformly in the axial starting phase. In particular the true normal displacement converges to \(\cos(\theta-k_Nu)\) in \(C^1\); the altered tangential and axial components are bounded in the required norms. On the actual interface the linked-flux vector potential again has tangential trace \(\eta\,\iota_V dS\). Subtracting \(d[-az\sin(\theta-k_Nu)]\) leaves a remainder tending to zero in \(C^1\), since the limiting normal displacement is unchanged. The fixed-width collar cutoff and exact gauge restoration of N-326 supply a vacuum trial respecting both linked fluxes and having vanishing normalized energy. This argument gives eventual failure of nonnegative ideal energy for each prescribed minimum clearance. It leaves the small stable gap at an individual fixed shape allowed by N-318.

## A third tilt to carry forward

Take the quadratic irrational \(\rho=1/\sqrt6\). The same energy-shell KAM construction fixes this one-cell rotation on the vacuum side. Now \(0.077<t<0.082\) and, using \(1.256\times10^{-6}\le\mu_0\le1.257\times10^{-6}\),

\[
  24.2<z^2<24.34\ {\rm T^2},\qquad
  v^2=t z^2<2\ {\rm T^2}<2(5/3)\mu_0P .
\]

The positive compression margin is the hypothesis used for N-318's thin-liner result. For **every** real \(b\), the completed-square expression gives \(H_b(t)\ge1-t/4\) and hence \(25H_b(t)-z^2>0.14\ {\rm T^2}\). Thus the full one-parameter family of corrected resonant tests leaves this tilt viable. A scalar monotone kinetic front of the N-323 type has its own requirement \(z>5\), which this choice violates. The other allowed displacements at finite clearance and the actual kinetic transition require separate arguments. Neither a measured heating history nor the wall incidence follows from these magnetic coefficients. [Monotone kinetic pedestal](shaped-wall-juttner-pedestal.md) · [Original pressure construction](shaped-wall-fixed-guide-tilted-sheet.md)
