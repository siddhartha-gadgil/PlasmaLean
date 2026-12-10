# What pressure contrast costs on the original shaped wall

| Field | Value |
| --- | --- |
| ID | N-274 |
| Kind | Exact energy and wall-work identity, nonlinear adiabatic rigidity and a local magnetic-field bound |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-220 for the field and wall, N-228 for weak stress and cut-flux pairing, N-230 for the fixed-field pressure equation, N-246 for the time-dependent comparison, N-251 for the surface-layer comparison, N-262/N-265 for the circular bore, N-269 for the ideal homogeneous comparison |
| Dependency requirement | A connected stationary scalar-pressure fluid in the original fixed Euclidean vessel, finite magnetic energy and a specified magnetic cut flux. The local test drops the flux and wall-traction conditions. The adiabatic result requires its own conserved pressure moment. |
| Status | The manuscript proves the physical reductions and the compact-stress estimate. Lean checks the integral rigidity theorems, the fifth-power stability bound and the SI implications of the compact test. |
| Last updated | 10 December 2026 |

**The original harmonic field at constant pressure is the only monatomic static ideal-MHD state with its magnetic cut flux, its total internal-plus-magnetic energy and its integrated dilation work on the wall.** Pressure may be higher than the reference in the core and lower at the edge. A second result allows the wall forces, entropy and energy to change. A 320 kPa core-to-edge contrast over the specified parts of the physical bore requires an RMS field departure exceeding **15.7 mT**, assuming a reference strength at most 5.01 T RMS there. Both tests apply at any physical dilation preserving the dimensionless geometry and their stated SI pressure and field levels. [Formal checks](../../PlasmaLean/Design/PressureEnergyRigidity.lean)

## Two measurements determine the magnetic energy excess

Let \(\Omega\) be the connected original N-220 solid torus with volume \(V\), and \(H\) its filled harmonic Neumann field. The reference fluid has uniform pressure \(p_0\ge0\). Let \(B\) be divergence free and tangent to the same wall. Both states satisfy static weak stress balance, including transmission of total traction across any internal plasma interfaces. There are no independent body forces or material supports inside. With SI permeability \(\mu_0\), the momentum flux is \(T=p\,I+(|B|^2I/2-B\otimes B)/\mu_0\). The relative wall traction is \(q n\), with \(q=p-p_0+(|B|^2-|H|^2)/(2\mu_0)\) at the wall. Define the measured mechanical moment

\[
 W=\int_{\partial\Omega}q\,(x-x_0)\cdot n\,dA .
\]

The choice of origin \(x_0\) drops out by net force balance. This moment has units of joules and is available from static traction; it is distinct from energy supplied to move a wall. Equality of this **one moment** suffices for the measurement result. Pointwise equal traction implies it. Wall tangency and fixed copper currents alone do not specify it.

Prescribe equal **magnetic flux through a meridional disk** for \(B,H\). On cutting the torus along the disk, \(H=\nabla\Phi\), with a constant potential jump. Integration by parts against \(B-H\) gives zero from the physical wall and the potential jump times the flux difference from the cut. Thus \(\int H\cdot(B-H)=0\). The magnetic energy excess \(M\), the pressure integral \(P\), and the energy difference \(\Delta E\) satisfy

\[
 M=\frac1{2\mu_0}\int_\Omega |B-H|^2,\qquad P=\int_\Omega(p-p_0),
 \qquad W=3P+M,\qquad \Delta E=\frac{P}{\gamma-1}+M .
\]

The wall identity follows by testing the stress with \(X=x-x_0\). Energy here includes internal and magnetic energy inside the vessel for a static scalar gas with fixed \(\gamma>1\). It excludes independent energy reservoirs such as coils, radiation or bulk motion. Eliminating \(P\) gives the exact identity

\[
 (3\gamma-4)M=3(\gamma-1)\Delta E-W,\qquad
 \boxed{M=2\Delta E-W\quad(\gamma=5/3).}
\]

If \(\Delta E=W=0\) and \(\gamma\ne4/3\), then \(B=H\) almost everywhere. Subtracting the interior weak stress equations now gives \(\nabla(p-p_0)=0\) distributionally. Connectedness and \(P=0\) force \(p=p_0\) almost everywhere. At \(\gamma=4/3\), the two measurements coincide, \(W=\Delta E\); that pair alone cannot separate the two contributions. This degeneracy does not construct a second equilibrium. At a larger prescribed monatomic energy, equal wall work requires \(M=2\Delta E\) and \(P=-M/3\); other constraints decide attainability. [N-228 stress and flux](shaped-wall-stress-obstruction.md) · [N-230 fixed-field equation](fixed-field-thermal-profiles.md)

The measurable tolerances enter linearly. If \(\Delta E\le E_{\max}\) and \(W\ge W_{\min}\), then \(M\le2E_{\max}-W_{\min}\). A two-sided wall-stress error \(\|q-q_{\rm ref}\|_\infty\le q_{\rm err}\) bounds its moment error by \(q_{\rm err}\int_{\partial\Omega}|(x-x_0)\cdot n|\,dA\). The absolute value matters on a torus, especially at large aspect ratio. A constant traction difference \(q_c n\) instead gives exactly \(3Vq_c\). A one-sided upper ceiling on \(W\) gives a **lower** bound on \(M\) at known energy. Unequal cut flux contributes a signed harmonic pairing, so line circulation, net toroidal current and the vanishing normal field at the wall cannot replace the prescribed cut flux in these formulae. [N-251 annular periods and opposing-current trim](shaped-wall-warped-pressure-jet.md)

## Finite-amplitude rigidity under ideal adiabatic transport

In a fixed impermeable vessel the continuity equation and advection of \(p/\rho^\gamma\) give \(\partial_t p^{1/\gamma}+\operatorname{div}(p^{1/\gamma}v)=0\). Equivalently, an orientation-preserving ideal material map with Jacobian \(J\) satisfies \(p_t(F)^{1/\gamma}J=p_{\rm initial}^{1/\gamma}\). This allows initial specific entropy to vary between material labels. Write \(\langle f\rangle=V^{-1}\int_\Omega f\) and choose the uniform comparison \(p_*=\langle p_{\rm initial}^{1/\gamma}\rangle^\gamma>0\). All subsequent estimates use \(p_0=p_*\). They also apply to a single state for which that integral constraint is known independently. [Newcomb's variational formulation](https://www-thphys.physics.ox.ac.uk/people/AlexanderSchekochihin/notes/PlasmaClassics/newcomb62.pdf) · [Zhou et al., equations (2)–(4)](https://doi.org/10.1063/1.4897372)

For a monatomic gas put \(t=(p/p_*)^{1/5}\). Then \(\langle t^3\rangle=1\). The identity

\[
 3t^5-5t^3+2=(t-1)^2(3t^3+6t^2+4t+2)\ \ge\ 2(t-1)^2
\]

proves a nonlinear bound at every \(t\ge0\), including zero pressure. Under the flux constraint, energy and wall work therefore satisfy

\[
 \Delta E\ge M+p_*V\langle(t-1)^2\rangle,\qquad
 W\ge M+2p_*V\langle(t-1)^2\rangle .
\]

The energy estimate does not require static force balance. Adding fluid kinetic energy to a static reference only increases its left side. The wall estimate does require static force balance. Either minimal energy or matched wall work in this adiabatic class forces the pressure and field to coincide with their references. In particular a measured wall-work ceiling bounds the pressure deviation and \(M\) simultaneously. N-269 gave the ideal Hessian near a uniform state. Here the remainder is valid at **arbitrary amplitude**, and the wall statement requires no pointwise sign of \(p-p_*\). [N-269 rigid-wall variation](shaped-wall-reactive-wall-stability.md)

For any \(\gamma>1\) there is a sharp moment-only estimate for a cold volume fraction. Suppose \(p\le p_c<p_*\) on a set of volume \(gV,\ 0<g<1\), and put \(\eta=(p_c/p_*)^{1/\gamma}\). Then

\[
 \frac{\langle p\rangle}{p_*}\ \ge\
 g\eta^\gamma+(1-g)\left(\frac{1-g\eta}{1-g}\right)^\gamma>1 .
\]

Indeed the conditional mean \(m\) of \(u=(p/p_*)^{1/\gamma}\) on that set is at most \(\eta\), and the mean on its complement is \(h=(1-gm)/(1-g)>1\). Jensen's inequality on both pieces gives the right side with \(m\) replacing \(\eta\). Its derivative in \(m\) is \(g\gamma(m^{\gamma-1}-h^{\gamma-1})<0\). Piecewise constant \(u=\eta,h\) attains the bound among measurable profiles with these moments. Realizing such a profile as a smooth equilibrium is an additional condition. For instance, at \(\gamma=5/3\), pressure at most \(p_*/32\) on one quarter of the volume already forces \(\Delta E\ge M+p_*V/16\) and \(W\ge M+p_*V/8\) by the simpler squared-norm estimate.

## A pressure test supported entirely inside the original wall

This estimate requires no frozen entropy, cut-flux specification, wall traction or prescribed layer shape. Use physical Euclidean cylindrical radius \(\rho\), height \(z\), and azimuth \(\phi\). Set \(s=R\phi\), \(\rho=R+r\cos\theta,\ z=r\sin\theta,\ h=\rho/R\). The bore \(r<c=0.9\ell\) must have compact closure inside the wall. The original N-220 wall has \(R=N\ell\); for example the coefficient certificate at \(0<\epsilon\le2^{-41}\) gives \(|w|<0.00034\) in \(r_{\rm wall}=\ell(1+w)\) and \(N\ge2^{45}\). More generally the bore inclusion and \(N\ge10^9\) suffice below. Let \(a=0.4\ell,\ b=0.6\ell\). Assume hot pressure \(p\ge p_h\) on \(r<a\) and cold pressure \(p\le p_c\) on \(b<r<c\). The pressure may vary arbitrarily in the intervening region and elsewhere. [N-265 wall bounds](shaped-wall-electrostatic-sheath.md) · [N-262 bore geometry](shaped-wall-coil-scale.md)

Write \(e_r=\cos\theta\,e_\rho+\sin\theta\,e_z\). Use the Lipschitz test \(X=f(r)e_r/h\) where

\[
 f(r)=\begin{cases}
 r/2 & 0\le r\le a,\\
 a^2/(2r)&a\le r\le b,\\
 a^2(c^2/r-r)/(2(c^2-b^2))&b\le r\le c,\\
 0&r\ge c .
 \end{cases}
\]

In the bore \(dV=hr\,dr\,d\theta\,ds\) and \(\operatorname{div}X=(rf)'/(hr)\). Consequently \(X\) tests a pressure difference and cancels every contribution of the intermediate region. Precisely,

\[
 \frac{1}{V_c}\int_\Omega (p-p_0)\operatorname{div}X
 =\frac{a^2}{c^2}\big(\overline p_{r<a}-\overline p_{b<r<c}\big)
 \ge\frac{16}{81}(p_h-p_c),\qquad V_c=2\pi^2 R c^2 ,
\]

where the two bars use normalized \(r\,dr\,d\theta\,ds\). Thus the result also applies under a lower bound on the difference of these two weighted means. Smooth compactly supported mollifications justify the test for integrable bulk stress by bounded convergence of the derivatives almost everywhere.

Let \(Q_X=(\operatorname{div}X)I-2\operatorname{sym}\nabla X\). For the straight radial test \(f e_r\), the corresponding matrix has eigenvalues \(f/r-f',\ f'-f/r,\ f'+f/r\), all bounded in absolute value by one. In the outer annulus the largest bound is \(a^2c^2/[(c^2-b^2)b^2]=0.8\). In the actual torus the straight derivative is divided by \(h\); the remaining derivative matrix is

\[
 \frac{f}{R h^2}\left(\cos\theta\, e_\phi\otimes e_\phi-e_r\otimes e_\rho\right).
\]

Its trace vanishes. Since \(|f|\le a/2\), \(\|Q_X\|_{\rm op}\le h^{-1}+4|f|/(Rh^2)\le K=1.000001\). Define \(H_{\rm rms}\) and \(\delta\) as the RMS bore norms of \(H\) and \(B-H\), respectively, using physical volume. The difference of the two compact stress tests is exactly

\[
 2\mu_0\int(p-p_0)\operatorname{div}X
 =-\int \left[2H\cdot Q_X(B-H)+(B-H)\cdot Q_X(B-H)\right].
\]

Cauchy–Schwarz gives

\[
 2\mu_0\frac{16}{81}(p_h-p_c)\le K(2H_{\rm rms}\delta+\delta^2).
\]

Thus \(\delta\ge\sqrt{H_{\rm rms}^2+2\mu_0(16/81)(p_h-p_c)/K}-H_{\rm rms}\) for positive contrast. For \(p_h-p_c\ge320000\) Pa, \(H_{\rm rms}\le5.01\) T and \(1.25\times10^{-6}\le\mu_0\le1.26\times10^{-6}\) in SI, the rational inequalities give \(\delta>0.0157\) T and \(\delta^2/(2\mu_0)>97\) J m\(^{-3}\). The reference RMS is a separate input; a circulation normalization alone is insufficient. At matched cut flux the **whole-vessel** magnetic excess therefore exceeds \(97 V_c\) joules, and the static monatomic measurements must satisfy \(2\Delta E-W>97V_c\). The bore term itself is a squared field difference; harmonic orthogonality was proved on the whole vessel. If the cold-volume adiabatic criterion holds too, its internal energy cost adds to this magnetic cost. Numerical comparisons are necessary design tests, without any assumption about where the equilibrium currents flow.

At the four-metre minor scale, the geometry alone gives \(R\ge4(1{,}013{,}916{,}310)\) m. With this bore and the stated pressure and reference-field hypotheses, \(97V_c>10^{14}\) J, so **over 100 TJ of additional magnetic energy** is required at fixed cut flux. This is a difference between same-flux field inventories. The large baseline vacuum inventory has already been counted in N-262 and is separate. A global power or startup charge requires a specified energy recovery and operating ledger. [N-229 repeat bound](shaped-wall-size-bound.md) · [N-262 baseline magnetic energy](shaped-wall-coil-scale.md)

A straight periodic cylinder illustrates the field scale. For any bounded smooth radial \(p(r)\) with sufficiently small range, \(B=B_z(r)e_z\), \(B_z(r)=\sqrt{C-2\mu_0 p(r)}\), solves the exact scalar-pressure equation. At fixed axial flux, the constant \(C\) is unique by strict increase of the cross-sectional mean of \(B_z\). It exists above \(2\mu_0\max p\) when \(\sqrt{2\mu_0(\max p-\min p)}\) is less than the specified positive mean field \(H_0\), by continuity and the unbounded upper limit. As the range shrinks, the mean-value theorem gives \(\|B-H_0e_z\|_\infty=O(\mu_0\operatorname{osc}p/H_0)\). Thus linear departure in small pressure contrast is already the correct order in the flat problem. Curvature and torus closure still enter the original equilibrium equations.

## Scope for a hot core and cold edge

The restrictions concern **pressure contrast**. For a one-temperature mixture, upper and lower density measurements turn them into a temperature test: use \(p_h=k_B n_{h,\min} T_h\) and \(p_c=k_B n_{c,\max} T_c\), with total particle density \(n\) and temperatures in kelvins. On this same wall, any smooth positive temperature \(T(x)\) and density proportional to \(1/T(x)\) give a static ideal-gas fluid with \(p=p_0>0,\ B=H\) and zero flow. This example has nonuniform specific entropy. Its ideal transport class depends on the initial entropy labels. With common spatially uniform specific entropy and fixed composition, \(T\propto p^{(\gamma-1)/\gamma}\), so pressure rigidity does force constant temperature. A general multicomponent kinetic distribution need not obey that equation of state or the frozen moment. Reactions, heat exchange, radiation and particle escape also change the moment. For a true finite-pulse momentum balance the time derivative of momentum and any extra stress enter the compact and affine tests. N-246 states the corresponding transient wall tests. These facts leave open a heat-driven or density-compensated profile under the full operating contract. [N-230 fixed-field profiles](fixed-field-thermal-profiles.md) · [N-246 finite-pulse virial](shaped-wall-finite-pulse-virial.md)
