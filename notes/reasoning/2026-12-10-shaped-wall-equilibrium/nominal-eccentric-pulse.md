# A finite-thickness equilibrium at 5 T and a necessary gain duration

The original two-sheet, zero-net-current N-220 branch can balance its bend at the nominal core pressure \(320435.3268\ {\rm Pa}\). The nonlinear calculation places its straight-reference center offset in \([2.655578,2.719026]\,10^{-8}\) times the wall minor radius, towards positive \(x\). The available reference clearance is \(10^{-3}\) times that radius. The reduced center Hessian is positive throughout a disk of radius \(2\,10^{-7}\). These numbers include the **finite** middle thickness \(0.038893410369\le b-a\le0.038893410415\), in units of the wall radius. The thin-middle limit alone underestimates the offset. [Numerical certificate](computations/nominal_eccentric.py) · [Thin-middle calculation](pinning-winding-screen.md)

With the companion shape regularity these strict bounds give a genuine stepped-pressure equilibrium on the unchanged bent wall for all sufficiently small positive wall amplitudes. Its actual center converges to the offset above as the amplitude tends to zero. The positive center Hessian and the strict straight inequality also satisfy the hypotheses of the companion all-Bloch ideal-energy argument. There is no evaluated lower bound on usable amplitude or upper bound on aspect ratio at this pressure. The pulse conclusion below is a necessary duration inequality under stated thermal and startup assumptions. [Free-boundary continuation](eccentric-response.md) · [Full-device ideal-energy hypotheses](eccentric-stability.md)

## Fixed pressure and fixed wall

Take the original \(R=1,\ b=0.999,\ A_c=A_o=1,\ A_s=0,\ K^2=10\delta,\ a=b-\delta\). At \(B_*=5\ {\rm T}\), common \(10\ {\rm keV}\) ion and electron temperatures and singly charged \(n_e=10^{20}\ {\rm m^{-3}}\), determine \(\delta\) from the exact base jumps
\[
 \beta_c=\frac{2\mu_0p_c}{B_*^2}=10\delta(a^{-2}-b^{-2}),\qquad
 \frac{2\mu_0p_s}{B_*^2}=1-\frac{10\delta}{b^2}.
\]
The first right-hand side is strictly increasing for \(0<\delta<b\). Rational bisection includes \(\mu_0\in[1.256637060,1.256637063]\,10^{-6}\ {\rm N\,A^{-2}}\). Thus \(a\simeq0.96010659,\ K^2\simeq0.38893410,\ \beta_c\simeq0.03221367\), and \(a^4>K^2b^2\). The middle pressure is about \(6.07\ {\rm MPa}\). At a one-metre wall minor radius the two sheets each carry about \(15.59\ {\rm MA}\) in opposite toroidal directions; an outer meridional loop has exactly zero circulation. The physical reference gap then measures 1 mm. [Pressure and period laws](neutralized-sheets.md) · [CODATA constants](https://physics.nist.gov/cuu/pdf/all.pdf#page=1)

The reduced shape equations require the radial pure-wall force \(U(d)\) to balance \(F e_x\), where normalization is the axial cell average and cross-sectional integration divided by \(\pi\). For this fixed N-220 datum
\[
 F=2^{37}\big[b^2-a^2+K^2\log(b/a)\big]\in[1.25534,1.26378]\,10^{10}.
\]
This enclosure uses \((b-a)/b\le\log(b/a)\le(b-a)/a\). The factor \(2^{37}\) is fixed by \(N=\lceil2^{-37}\epsilon^{-2}\rceil\); the original second wall packet also contains this factor in its bend-compensation jet. Altering this scaling changes the family of embedded walls and generally the second packet. No such change, change in the first packet, or change in the prescribed outer radius enters this calculation.

## Exact finite-layer boundary condition

Work in one travelling axial sector \(|n|\ge1\), in polar angle about the common center of both moving circles. Quadratic stationary energy is the sum of core/exterior axial Neumann energies, the middle annular Neumann energy, and its two local radial-strength terms. Its minimized center-dependent value \(E\) gives \(U=\frac12\nabla_d E\). Integrating out the two interior regions gives a boundary condition at the eccentric radius \(b\) for the exterior screened harmonic \(u\):
\[
     u=N_e\,\partial_r u,\qquad \partial_r u|_{r_{\rm wall}=1}=g.
 \tag{1}
\]
Here \(\partial_r\) on the inner face points towards increasing distance from the common center. \(N_e\) is real diagonal in centered angular order, at each \(n\). The original incident potential is \(c_{jn}U_j(n,r)e^{ij\theta}\) up to a constant unit phase, so \(g=c_{jn}\partial_r U_j(n,1)e^{ij\theta}\). This is the specified moving-wall tangency derivative. [Original packet and interval coefficients](../2026-12-09-shaped-wall/packet-certificate.md)

For angular order \(m\), write \(\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)\) for the transfer matrix on \((u,ru')\) from \(a\) to \(b\) of the middle screened radial ODE. Its determinant is one. Let \(N_a=I_{|m|}(na)/\partial_r I_{|m|}(nr)|_a\), \(X=a n^2 N_a-K^2/a^2\), \(Y=m^2K^2/a^2\), where \(n\) in Bessel functions denotes its absolute value. At fixed outer displacement the core and middle minimize a quadratic two-displacement form. Its entries are \(J_{aa}=X+YD/C,\ J_{bb}=K^2/b^2+(m^2K^2/b^2)A/C,\ J_{ab}=-m^2K^2/(abC)\). Completing the square gives
\[
 N_{e,m}=\frac{J_{bb}-J_{ab}^2/J_{aa}}{bn^2}
   =\frac{K^2}{b^3n^2}
       \left(1+m^2\frac{XA+YB}{XC+YD}\right).
 \tag{2}
\]
The second formula removes numerical cancellation. The inner displacement divided by the outer one is \(-J_{ab}/J_{aa}\). These formulas follow from the endpoint work with prescribed \(ru'=imK v/r\) on the two annular faces. The strict flat core-plus-middle energy bound implies \(N_{e,m}>0\) for all orders, including \(m=0\). Choosing the trial \(v_a=0\) in the minimum, and dropping the positive \(n^2\) term in the annular potential norm before taking its Neumann dual, gives \(N_{e,m}\le K^2(1+|m|\coth(|m|\log(b/a)))/(b^3n^2)\) for \(m\ne0\). Since \(t\coth t\le t+1\), this implies \(N_{e,m}\le13(1+|m|)\) over the stated pressure interval. The same bound holds from (2) at \(m=0\). This global bound will control the unresolved angular tail. [Core-plus-middle positivity](neutralized-sheets.md)

The checker encloses all radial transfer matrices by dividing \([a,b]\) into 64 equal radial intervals. The first-order system has nonnegative off-diagonal entries \(1/r,\ n^2r+m^2/r\). Entrywise constant lower and upper matrices bound its ordered exponential term by term on each interval. Multiply these interval matrices in radial order. The exponentials use the positive even/odd factorial series for a two-by-two off-diagonal matrix, 12 terms and a geometric tail. All arithmetic uses outward-rounded intervals with denominator \(2^{384}\).

The finite centered coefficient can be checked in two ways. Completing the scalar Robin solution by a fictitious regular disk with \(N_b=I_{|m|}(nb)/\partial_r I_{|m|}(nr)|_b\) gives the equivalent impedance \(P=N_eN_b/(N_b-N_e)\); the checker uses its reciprocal to include transparent modes. Substitution in the source-layer Hessian gives \([3.1078,6.2855]\,10^{17}\). The independent direct Robin Taylor calculation below tightens this interval and also covers nonzero offsets. Checking the centered transmission gives \([0.156471,0.157064]\) turns at \(r=3/4\), and \([0.818830,0.821989]\) at \(r=4/5\); those two radii straddle both targets. A centered calculation supplies no quantitative KAM threshold for the noncentral field. [Source-layer Hessian](pinning-winding-screen.md)

## Nonlinear force and the angular remainder

Use \(d\) for the signed displacement along \(x\). The response energy is even and radial in the two-dimensional center, because the actual wall has one travelling angular order at each occupied longitudinal frequency. At its stationary Robin solution the quadratic energy equals the outer work \(\langle g,u(1)\rangle\). This follows by integration by parts with (1), since the effective interior energy cancels the negative inner boundary work.

Construct a harmonic trial \(u_0+d u_1+\cdots+d^6 u_6\) in polar coordinates about the **fixed outer center**. All \(u_k\), \(k\ge1\), have zero outer radial derivative. Expand (1) on the actual inner circle at \(d+b e^{i\theta}\) using the Cartesian translation series \(\exp(d\partial_x)\). Given a radial coefficient and derivative \((y,z)\) at \(b\) of angular order \(m\), one \(\partial_x\) sends them into orders \(m+\sigma,\ \sigma=\pm1\), with pairs
\[
 \tfrac12\left(z-\sigma m y/b,\quad
 (n^2+m^2/b^2)y-z/b-\sigma m(z-y/b)/b\right).
\]
For each coefficient of \(d^k\), cancel the already known boundary residual by solving the centered circular Robin equation. For a homogeneous outer-Neumann mode with value \(y_m\) at \(b\), its radial derivative is \(-L_m y_m\), with \(L_m=C_o/(bD_o)\) from the transfer from \(b\) to 1. Its outer value is \(y_m/D_o\). The correction therefore divides the residual of order \(m\) by \(-(1+N_{e,m}L_m)\). This gives all outer-work Taylor coefficients through degree six directly, including the correct sign of the nonlinear correction. The exact odd work coefficients vanish by rotation.

For a uniform remainder, use a real verification radius \(r_*=2\,10^{-7}\) and a complex translation parameter \(|d|\le2r_*\). If a term \(u_p\) has maximum starting angular order \(j+p\), write \(N=n+j+p+2\). On its finite state take \(\sum_m(|y_m|+|z_m|/N)\). From the displayed Cartesian derivative formula, one derivative increases this norm by at most \(10N\) when the new derivative weight is \(N+1\). Iteration and division by \(k!\) cost at most \(10^k {N+k-1\choose k}\). Multiplying each coefficient by \(1+|m|\) controls the angular \(H^1\) norm in normalized angular \(L^2\). The bound for \(N_e\) then bounds the Robin residual by a further \(20(N+k+1)^3\). For \(u_p\), start its uncancelled tail at \(k=7-p\), and include \(|d|^p\). Each majorant tail is bounded by twice its first omitted term, as the checker confirms. The series converges to evaluation on the translated circle by analyticity of the finitely many radial harmonics away from their polar origin.

Here is an explicit work bound from that residual, valid also for complex \(d\). Pull the fixed exterior shell to the translated shell by \(X\mapsto X+d\chi(|X|)e_x\) where \(\chi=1\) up to \(b+1/4000\), equals zero at \(1-1/4000\) and beyond, and varies linearly in between. Its Jacobian differs from the identity by at most \(0.0008\). The transformed gradient matrix \(\det J\,J^{-1}J^{-T}\) and transformed mass multiplier differ from the identity coefficients by less than \(0.01\). The Robin form adds the fixed positive \(b\langle N_e^{-1}u,u\rangle\), since the map is a rigid translation in an inner collar. The perturbed variational inverse thus has norm \(<1/0.99\) in the centered energy norm. It depends holomorphically on the translation, by the Neumann series for the inverse. Composition of each smooth trial harmonic with this chart solves the transformed homogeneous bulk equation; the identity follows on the real interval by change of variables and extends holomorphically.

With normalized angular measure on a collar of width \(h=1/4000\), the elementary one-dimensional trace inequality
\[
 |u(1)|^2\le (2/h)\int_{1-h}^1|u|^2dr+2h\int_{1-h}^1|u_r|^2dr
\]
gives outer trace norm \(<90\) against the bulk screened energy for all the forced \(n\ge1\). The exact solution therefore has energy norm at most \(90|g|/0.99\). A test extension \(\psi(\theta)(1-(r-b)/h)_+\) at the inner boundary has bulk norm \(<65\|\psi\|_{H^1}\) for \(n\le26\). Testing the bulk equation against this extension bounds the pairing of the true inner normal derivative with \(\psi\). Green symmetry between the trial error and the oppositely phased true outer load gives an outer-work error at most \(10^4 |g|\,\|\psi\|_{H^1}\), where \(\psi\) is the trial Robin residual. In the complex disk use bilinear Green reciprocity with opposite angular phase, or analytic continuation of the real identity. The extra factors \(1.01\) for the bulk coefficients and \(1/0.99\) for the inverse are included in \(10^4\).

Summed over all 26 longitudinal sectors, this bounds the difference of the true work and its degree-six polynomial by \(0.001334\) throughout the complex verification disk. The computed finite-work difference at \(r_*\) is in \([18591.614,18908.816]\) before this error. Consequently \([E(r_*)-E(0)]/2-Fr_*>6768\). Cauchy's derivative estimate bounds the error in \(E''/2\) throughout \(|d|\le r_*\) by \(0.001334/r_*^2\). Interval evaluation of the polynomial and this error gives
\[
   4.64790\,10^{17}< E''(d)/2 <4.72721\,10^{17}.
\]
The tangential eigenvalue \(E'(d)/(2d)\) has the same bounds by integration from zero. Thus \(E/2-Fd_x\) is uniformly strictly convex on the real disk. Its lower inward energy and positive boundary margin give a unique stationary point there. It lies on the positive \(x\)-axis, and integrating the slope bounds gives the offset interval in the opening paragraph (using the full internal precision). This rules out a clearance-based force exclusion for this particular nominal point. It also supplies the nonzero center derivative needed by the finite-thickness implicit function theorem. The root and its distance were obtained without treating the linearized offset as an exact displacement.

## What the two-region pressure costs in a pulse

Suppose both regions carry isotropic nonrelativistic thermal pressure throughout a flat top, startup accounts for their stored energy, sustaining absorbed power is nonnegative, and all reacting species have the common \(10\ {\rm keV}\) temperature in the project's thermal D–T mixture model. Let \(t=V_s/V_c\to(b^2-a^2)/a^2\simeq0.082660\) as \(\epsilon\to0\), and \(r=p_s/p_c\simeq18.945\). The upper fusion-power density at this temperature scales as \(p^2\) and is reached for pure equimolar D–T. Stored thermal energy density is \(3p/2\). For scientific absorbed gain ten, the one-core reference minimum duration exceeds \(5.9428\ {\rm s}\) using the project's reactivity upper bound. If the middle plateau supplies pressure but no fusion, multiply that clock by \(1+rt\). If both regions can be fully fueled, multiply it by \((1+rt)/(1+r^2t)\). In the straight limit the resulting conservative lower bounds are \(15.2491\ {\rm s}\) and \(0.4972\ {\rm s}\), respectively. The margins ensure that for sufficiently small nonzero shape amplitude the respective necessary durations are **more than 15.2 s and more than 0.49 s**. Additional heating, transport and alpha loss can raise the required time. The branch does not yet have a kinetic interface construction or a pulse realizing either clock. [Thermal fusion and startup accounting](operating-gain.md) · [D–T reactivity fit](https://inis.iaea.org/records/4crxt-2ed10)

Run the reproducible standard-library checker from the repository root:

~~~sh
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/nominal_eccentric.py
~~~

The scalar enclosure uses exact rational inputs and directed dyadic rounding. The continuum shape, ideal stability and gain-model implications use the stated companion arguments. An actual finite operating wall amplitude, irregular sheet kinetics, sustain power and electrical gain require additional data.
