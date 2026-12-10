# Two finite liner clearances with all-mode ideal stability in the cylinder

| Field | Value |
| --- | --- |
| ID | N-329 |
| Kind | Constructive ideal free-interface stability window at nominal guide field and pressure |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-44 periodic-cylinder energy and Fourier impedances, N-220 geometric scales, N-318 prescribed guide and pressure, N-326 helical instability at the original tilt, N-327 corrected helical trial and revised rotation |
| Dependency requirement | Static scalar-pressure ideal MHD, a sharp free interface in the straight periodic cylinder, a passive rigid perfectly conducting wall, ideal plasma flux freezing and the stated vacuum cut ensemble |
| Produces | Positive half-derivative interface energy at all axial periods with a 19 mm material standoff at one quadratic irrational exterior rotation, or 5 mm at another |
| Status | Lean verifies the two parameter windows, their combined all-helical-mode lower bound, the axisymmetric bounds and the high-frequency symbol. The ideal energy reduction, integration by parts and impedance estimates are manuscript and source inputs. |
| Last updated | 11 December 2026 |

A 5 T ideal plasma cylinder at **480652.9902 Pa** admits a rigid conducting liner **19 mm** outside its free pressure surface. Take exterior cell rotation \(\rho=1/\sqrt6\), minor radius \(a=4A\) metres and \(0.68\le A\le0.70\). Every axial period and every admissible perturbation satisfy the static energy inequality below. A second tilt, \(\rho=\sqrt{3/20}\), admits a **5 mm** liner clearance. Both results persist throughout the respective intervals of smaller positive clearances. These explicit choices solve the spectral stability question for two cylinder benchmarks of the proposed change in exterior rotation. The shaped torus at a fixed physical standoff requires an independent perturbation estimate. [Original shaped pressure configuration](shaped-wall-fixed-guide-tilted-sheet.md) · [Instability at its original tilt](shaped-wall-tilted-liner-gap.md) · [Lean certificate](../../PlasmaLean/Design/TiltWindow.lean)

## Equilibrium and energy

Let the solid plasma \(r<a\) have field \(5e_z\) T, pressure \(P\), and adiabatic exponent \(5/3\). Let the vacuum \(a<r<b\) have field \(ze_z+v(a/r)e_\theta\), with positive \(z,v\). The geometric tilt and pressure balance prescribe
\[
 t=A^2\rho^2,\quad S^2=25+2\mu_0 P,\quad
 z^2=\frac{S^2}{1+t},\quad v^2=t z^2 .
\]
Here \(S^2\) lies in \([26.20,26.21]\ {\rm T}^2\) throughout the nominal permeability interval. Both rotations give \(1.6<v^2<2.0\ {\rm T}^2\), \(z^2<25\ {\rm T}^2\) and \(2(5/3)\mu_0P>2.0\ {\rm T}^2\). In particular the two traces are nonparallel and the core compression inequality has slack. The equilibrium boundary is free, the outer conductor does no perturbative work and the plasma axial and vacuum axial and azimuthal fluxes are frozen on their material cuts. [Cylinder model and cut conditions](../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex) · [Bernstein, Frieman, Kruskal and Kulsrud](https://doi.org/10.1098/rspa.1958.0023)

For periodic axial length \(L\), write \(\eta=\xi_r(a)=\sum\eta_{mn}e^{im\theta+ik_n Z}\), \(k_n=2\pi n/L\). In the following, \(F\), in tesla squared, is the coefficient of \(|\eta_{mn}|^2\) in \(2\mu_0a\,\delta W/(2\pi aL)\). It includes the **negative surface term** \(-v^2\). All other terms in the energy are the plasma and vacuum magnetic energies and the nonnegative gas compression. Every mode has \(F\ge0.0004\,{\rm T}^2\). More precisely, with eigenvalue weights in minor-radius units,
\[
 2\mu_0a\,\delta W\ \ge\ (2\pi aL)
 \,(0.00004\ {\rm T}^2)\sum_{m,n}(1+|m|+a|k_n|)|\eta_{mn}|^2 .
\]
The constants are uniform over the stated tilts and their corresponding gaps, all core radii in the bracket, and all \(L\). Displacements with zero interface trace retain the nonnegative bulk energy and may be neutral. Resistive and kinetic modes use other evolution equations.

## Two elementary test potentials

Set \(M=|m|\), \(\kappa=a|k|\), \(h=b/a\), \(\ell=\log h\), \(D=(h^2-1)/2\). For \(M\ge1\), test the divergence-free plasma magnetic perturbation \(Q=\nabla\times(\xi\times5e_z)\) against the gradient of \((r/a)^M e^{im\theta+ikZ}\). Its outward normal trace is \(5ik\eta\). Per unit inner-boundary area the test gradient has squared norm \(a^{-1}[M+\kappa^2/(2(M+1))]\), obtained by integrating its radial, angular and axial derivatives. The divergence theorem and Cauchy–Schwarz then bound the magnetic contribution to \(F\) below by \(25\kappa^2/[M+\kappa^2/(2(M+1))]\). For \(k=0\) this is the valid lower bound zero.

The linear vacuum condition supplies normal data \(i(kz+mv/a)\eta\) on the interface and zero on the outer wall. The radially constant test potential \(e^{im\theta+ikZ}\) has squared gradient norm \(a^{-1}(M^2\ell+\kappa^2D)\) per unit interface area. The same dual bound gives a contribution of at least \((Mv-\kappa z)^2/(M^2\ell+\kappa^2D)\), allowing the less favorable sign of the helicity. Nonconstant vacuum modes have no additional harmonic part. The nonnegative vacuum energy is crucial when the tilted exterior and core compete.

Set \(u=\kappa/(M\sqrt t)\), \(e=z^2/25\). After division by \(v^2\) these estimates give
\[
 \frac{F}{v^2}\ge
 \frac{u^2}{e(1+t u^2/4)}
 +\frac{(1-u)^2}{\ell+t u^2D}-1 .
\]
Indeed the exact denominator of the core test after this scaling is \(e[M^{-1}+t u^2/(2(M+1))]\). Keeping \(M+1\ge2\) yields the factor \(1/4\), which matters at this specified pressure. The squared difference covers both the exactly resonant case \(u=1\) and all nonresonant modes arbitrarily close to it.

For \(0\le u\le1\), use \(x^2/\alpha+(1-x)^2/\beta\ge1/(\alpha+\beta)\). For \(u\ge1\), the core term alone is at least \(1/[e(1+t/4)]\). Thus for all \(u\),
\[
 F\ge v^2\left(\frac1C-1\right),\qquad
 C=e(1+t/4)+\ell+tD .
\]
At fixed \(S^2\) the first term \(S^2(1+t/4)/[25(1+t)]\) decreases with \(t\). Bound it at the minimum tilt, bound \(tD\) at the maximum tilt and use \(\log h\le h-1\). The following are outward endpoint estimates.

| Cell rotation squared | Maximum clearance \(b-a\) | Upper bound on \(h\) | Upper bound on \(C\) |
| --- | ---: | ---: | ---: |
| \(1/6\) | 19 mm | 1.007 | 0.999713 |
| \(3/20\) | 5 mm | 1.002 | 0.999547 |

Both give \(C<3999/4000\), hence \(F\ge0.0004\,{\rm T}^2\). This is a sufficient clearance window. Its endpoint need not be the largest stable clearance. [Earlier low-pressure window and cylinder impedance bounds](cylinder-interface-stability.md)

## Axisymmetric perturbations and high frequencies

For \(m=0,\ k\ne0\), the core test potential \(e^{ikZ}\) gives \(F_{\rm core}\ge 2(5\,{\rm T})^2\). Its gradient norm squared per unit area is \(k^2a/2\) and the normal trace still has amplitude \(5|k||\eta|\). For the double-zero mode, the axial magnetic perturbation is \(Q_z=-5\operatorname{div}_\perp \xi_\perp\). Its disk mean is \(-10\eta/a\) by the divergence theorem. Jensen's inequality gives the same magnetic floor. Gas compression contributes at least \(2\mu_0\gamma P\) to that mode, and the frozen vacuum cut terms contribute \(z^2/D+v^2/\ell\). This proves \(F\ge50-v^2>48\,{\rm T}^2\) in both cases and covers an expanding or contracting uniform cylinder.

To obtain the half-derivative estimate, the positive Fourier part for \(M\ge1\) also satisfies
\[
 F+v^2\ge\frac{25\kappa^2+(Mv-\kappa z)^2}{M+\kappa}.
\]
The solid Neumann multiplier uses \(I_{M+1}/I_M<1\) and the exterior one uses \(K_{M-1}/K_M\le1\); restricting exterior trial potentials to a finite annulus only improves the dual energy bound. At \(\kappa=0\) the same bound follows from the cylindrical harmonic test or the exact exterior value \(\coth(M\ell)/M\). With \(z^2\le25\) and \(v^2\ge1.6\), the numerator is at least \(0.38(M+\kappa)^2\). This follows by combining \(v^2 M^2\le2(Mv-\kappa z)^2+2\kappa^2z^2\) and \((M+\kappa)^2\le2(M^2+\kappa^2)\). For \(M+\kappa>9\) this lower bound dominates the asserted weighted gap. The constant floor suffices when \(M+\kappa\le9\). For \(m=0,\ k\ne0\) the exact core term \(25\kappa I_0/I_1\ge25\kappa\) gives the remaining high-frequency estimate. Parseval's identity and the nonnegative bulk excess give the full energy inequality. [Derivation of the high-mode impedances](../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex)

The original N-318 tilt at \(\rho^2=1/32\) has \(z^2>25\) on this radius bracket. Its long-period helical trial can have negative energy even at a fixed small positive gap. N-327 excludes the intermediate choice \(\rho^2=1/8\) and identifies \(1/6\) as surviving its optimized polynomial trial. The present two-field bound supplies the remaining modes on the cylinder. These results apply to the prescribed end fields in the straight geometry. Transferring a 19 mm clearance to an actual nonaxisymmetric torus requires constructing an enclosing magnetic liner at that clearance and controlling the full-device trace operators as the axial period grows. A sharp ideal sheet and a smooth kinetic transition would in addition require different energy analyses. [Curved fixed-clearance instability](shaped-wall-tilted-liner-gap.md) · [Revised helical trial and alternative rotation](shaped-wall-helical-trial-tilt.md)
