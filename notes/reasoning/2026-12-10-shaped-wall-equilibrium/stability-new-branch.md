# A helical instability of the pressure-supported sheet on the full device

The equilibrium from the [one-cell interface calculation](ift-check.md) has a negative ideal-MHD energy direction on a sufficiently long device at every fixed small \(K\ne0\). It is an external \(m=1\) kink of the free plasma surface. The conducting wall at \(b=1\), with interface \(a=3/4\), narrows the unstable band but leaves an open interval of axial wave numbers. The critical full-period Fourier indices grow in proportion to \(N|K/A|\). They are absent in the one-cell periodic shape solve. The supplied calculation already proves exact instability for \(B_e\ge B_i>0\) at the exterior-field resonance, including \(B_e=B_i\), using \(\kappa I_1/I_1'<\kappa^2\). The bounds below give an explicit open interval, negative margin and continuation to this bent equilibrium. [Supplied continuation study, lines 155–179](../../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex) · [Kruskal and Tuck, original pinch analysis](https://doi.org/10.1098/rspa.1958.0079) · [Bernstein et al., energy principle with a vacuum region](https://doi.org/10.1098/rspa.1958.0023)

## Exact stiffness for one helical perturbation

Use the straight periodic cylinder with axial period \(2\pi N\), conducting wall at \(b\) and freely moving interface at \(a\). Take \(B_-=A e_s,\ B_+=A e_s+(K/r)e_\theta\), \(p_-=K^2/(2\mu_0a^2),\ p_+=0\), with \(A\ne0\). The exterior is a quasistatic electromagnetic vacuum. Assume positive plasma mass density and ideal adiabatic perturbations, with no rigid constraint on the plasma surface. Let the interface normal displacement have amplitude one times \(e^{i(m\theta+ks)}\), \(k=n/N\ne0\). Complex norms represent the sum for the real and imaginary modes. Define the compliance \(L_-(m,k)\) by the trace at \(a\) of the regular inner radial solution of

\[
(r u')'=(m^2/r+k^2r)u,\qquad u'(a)=1 .
\]

Define \(L_+(m,k)\) by the trace at \(a\) in the exterior annulus with \(-u'(a)=1,\ u'(b)=0\). Both are positive inverse lengths of radial derivatives relative to the trace, with units of length. Explicitly \(L_-=I_{|m|}(|k|a)/(|k|I'_{|m|}(|k|a))\). With primes denoting derivatives in \(r\), one can use \(L_+=-U(a)/U'(a)\), \(U(r)=I_{|m|}(|k|r)K'_{|m|}(|k|b)-K_{|m|}(|k|r)I'_{|m|}(|k|b)\); primes on the named Bessel functions here denote derivatives in their arguments.

For unit interface amplitude, the minimum of \(2\mu_0\delta W\) divided by interface area is

\[
\boxed{D_m(k)= A^2 k^2 L_-(m,k)
      +(Ak+mK/a^2)^2 L_+(m,k)-K^2/a^3 .}
\]

Thus \(D_m(k)<0\) is necessary and sufficient for a negative direction in this Fourier sector. All fields of zero normal displacement have nonnegative bulk energy in this equilibrium. The formula also yields a direct check on the two-region static derivative in this sector.

* **Plasma.** The perturbed magnetic field is \(Q=ikA\xi-A(\nabla\cdot\xi)e_s\). Its squared norm integrates to \(A^2\int(k^2|\xi_\perp|^2+|\nabla_\perp\cdot\xi_\perp|^2)\). The thermal part is \(\mu_0\gamma p_-\int|\nabla\cdot\xi|^2\). Use the harmonic potential \(\Phi=u_-(r)e^{i(m\theta+ks)}\) above and set \(\xi_*=\nabla\Phi\). Its normal amplitude is one, \(\nabla\cdot\xi_*=0\), and \(Q=ikA\xi_*\). For any variation \(\eta\) of zero interface-normal trace, the transverse magnetic cross term is proportional to \(\int(\nabla_\perp\Phi\cdot\overline{\eta_\perp}+\Phi\,\overline{\nabla_\perp\cdot\eta_\perp})=0\). Thus this is the minimizer over compressible displacements also. Green's identity gives the first term of \(D_m\).
* **Vacuum.** The boundary perturbation of tangency gives \(\delta B_r(a)=i(Ak+mK/a^2)e^{i(m\theta+ks)}\), with \(\delta B_r(b)=0\). The curl-free response is the gradient of a harmonic potential. Its positive quadratic field energy is the second term by the annular Green identity. In a nonzero axial Fourier sector there is no freely adjustable harmonic-period variation. The solution respects the linked flux constraints.
* **Surface.** The ideal free-interface energy includes the exterior minus interior normal derivative of the equilibrium total pressure, times the squared normal displacement. Here this derivative is \(-K^2/(\mu_0a^3)\). The sign also follows directly by linearizing the Lagrangian normal traction: for the minimizing displacement the inner magnetic pressure variation is \(-A^2k^2L_-/\mu_0\) and the outer field variation is \(+(Ak+mK/a^2)^2 L_+/\mu_0\), augmented by the negative radial evaluation term. [Bernstein et al., vacuum and surface terms](https://doi.org/10.1098/rspa.1958.0023) · [Surface-current calculation for this geometry, §§20.1–20.2](https://magnetohydrodynamics.physics.wisc.edu/lecture20.html)

## An explicit unstable interval at any finite wall separation

For \(m=1\), \(L_-(1,k)\le a\). One can avoid that inequality entirely by testing the rigid transverse displacement \(\xi_r=e^{i(\theta+ks)},\ \xi_\theta=i\xi_r,\ \xi_s=0\). It is regular at the axis, exactly incompressible, and costs precisely \(A^2k^2a\) per unit interface area in the same normalization. In the annulus the unit-trace Dirichlet energy

\[
L_+(1,k)^{-1}=\inf_{v(a)=1}\frac1a
\int_a^b\big(r|v'|^2+(1/r+k^2r)|v|^2\big)\,dr
\]

increases with \(k^2\). The free outer endpoint enforces \(v'(b)=0\). At \(k=0\) the radial solution is proportional to \(r+b^2/r\), giving \(L_+(1,k)\le a C\), \(C=(b^2+a^2)/(b^2-a^2)\). Set \(x=-Aka^2/K\). The rigid trial satisfies

\[
\frac{2\mu_0\delta W_{\rm trial}}{|\Sigma|}\frac{a^3}{K^2}
\ \le\ x^2+C(1-x)^2-1
   =(1+C)(x-1)(x-a^2/b^2).
\]

This is a sufficient instability band for any \(k\) with \(a^2/b^2<x<1\). In particular the proof uses no long-wavelength replacement of a Bessel function. At \(a/b=3/4\) its minimum upper bound is \(-7/32\) at \(x=25/32\), and the band extends from \(9/16\) to \(1\). The exact Bessel test can find additional negative modes. For constant density \(\rho\) and an allowed wave number at that minimum, the Rayleigh quotient of the rigid trial gives a lower bound \( (7/32)K^2/(\mu_0\rho a^4)\) on the supremum of squared ideal linear growth rates. Here \(\int_{\rm core}\rho|\xi|^2/|\Sigma|=\rho a\). For the other discrete modes use their actual negative polynomial margin. A positive finite-pulse output would need its own finite-time perturbation tolerance and initial noise model.

On the full periodic device the sufficient criterion is an integer \(|n|\) in

\[
\frac{N|K|}{|A|b^2}<|n|<\frac{N|K|}{|A|a^2}
\]

with \(k=n/N\) of the opposite sign to \(K/A\). If this open interval has length greater than one it always contains such an integer. Therefore avoiding this particular test in a straight device requires

\[
\beta_{\rm guide}:=\frac{2\mu_0p_-}{A^2}
=\frac{K^2}{a^2 A^2}\ \le\
\left(\frac{a}{N(1-a^2/b^2)}\right)^2 .
\]

At the stated radii this is \(144/(49N^2)\). Equality or smaller beta still requires checking individual integers and the exact spectrum. Bringing the wall closer narrows the helical band continuously. A positive separation fixed in \(N\) cannot remove it for fixed \(K\ne0\).

## Persistence for the repeated bent wall

Fix \(0<|K|\ll |A|\) in the range of the [one-cell implicit-function construction](ift-check.md). Let \(k_0=-(25/32)K/(Aa^2)\) at these radii. It is a fixed noninteger, and \(n_N/N\to k_0\) for the nearest signed integer \(n_N\). On the actual \(N\)-cell torus, use perturbations whose components in the rotating circular frame acquire phase \(e^{2\pi i n_N/N}\) after one cell. They are single-valued after a full turn. A real negative displacement follows by taking real and imaginary parts. This permits a one-cell *quasiperiodic* stability test even though the equilibrium itself is cell-periodic.

Pull the core rigid trial back and forth by the smooth graph and bending charts. Take its normal displacement from the actual pushed-forward vector at the interface. The fixed-\(K\) graph, its local unit normal, the background fields and their first derivatives approach the straight ones in each cell. The kinetic trial is smooth with bounded derivatives. The core and surface terms of the energy per cell converge to their straight values. For the vacuum term multiply the quasiperiodic harmonic potential by \(e^{-i(n_N/N)s}\) and solve on the fixed shell cell with periodic coefficients and an axial derivative shifted by \(i n_N/N\). The weak Dirichlet-energy form is coercive there uniformly for \(n_N/N\) in a compact interval disjoint from the integers. This follows from the Fourier Poincaré inequality at the straight cell and continuity of the elliptic coefficients under the graph pullback. The actual normal boundary forcing converges in the trace-dual norm. The variational Neumann solutions and their energies therefore converge. Harmonic cut/period corrections live in the trivial character since the cell rotation acts trivially on shell cohomology. The complex trial has the same energy on each cell. This gives a strictly negative full-device energy for sufficiently small shape amplitude at fixed \(K\), including the original \(\kappa=1/N\) bending. The estimates do not give uniform coercivity as \(K\to0\). In a joint limit with \(K\) shrinking one must compare the perturbation to the dwindling negative margin.

## The constant shape derivative uses different constraints

The static fixed-period, fixed-pressure interface derivative has constant eigenvalue \(-K^2/a^3\). A rigid-volume constraint removes uniform expansion. Alternatively let the free uniform interface move from \(a\) to \(a'\), and freeze core axial flux and \(pV^\gamma\), shell axial flux, and shell poloidal flux per unit length. These fix \(B_{z,-}(a')a'^2,\ p_-(a')a'^{2\gamma},\ B_{z,+}(a')(b^2-a'^2)\) and \(K_+(a')\log(b/a')\). Differentiating the resulting outer minus inner total pressure at the original equilibrium gives

\[
\mu_0\frac{d[p_{\rm tot}]}{da'}\bigg|_{a'=a}
=2A^2\left(\frac1a+\frac{a}{b^2-a^2}\right)
+\frac{K^2}{a^3}\left(\gamma-1+\frac{1}{\log(b/a)}\right)>0
\qquad(\gamma>1).
\]

This is restoring for the uniform expansion. The helical displacement already has zero mean and is volume-preserving to first order. Its negative energy persists in the physical flux accounting. An exact steady pressure-bearing state and a nondegenerate static one-cell derivative can therefore coexist with a negative-energy perturbation on the actual period.
