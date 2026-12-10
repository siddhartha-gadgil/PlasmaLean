# The magnetic distance between a burning pulse and a static equilibrium

| Field | Value |
| --- | --- |
| ID | N-288 |
| Kind | Quantitative exclusion of nearby equilibria and an optimized compact stress test |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220, N-265 for the physical bore, N-274 for compact Euclidean stress tests, N-275 and N-279 for the two burns, N-280 for the exact gate obstruction, N-284 and N-285 for the finite operating history |
| Dependency requirement | A compact round bore inside the actual vessel, the measured hot and cold pressure means defined below, and a bound on the harmonic guide strength. The numerical distances use a measured or justified 1 mT upper bound on RMS departure of the pulse field from the guide. |
| Produces | RMS distance from every static scalar-pressure equilibrium compatible with two pressure measurements, a lower bound on missing stress, and a radial test attaining the optimal straight shear bound |
| Status | The radial derivative and capacity, logarithm bounds, Hilbert-space stress comparison and SI distance inequalities compile. The weak reduction from the toroidal geometry and the PDE estimate for the actual pulse are analytic arguments. The physical dilation sufficient for 1 mT has no numerical evaluation. |
| Last updated | 10 December 2026 |

At the four-percent core-burn crossing, a static scalar-pressure equilibrium consistent with two pressure measurements would need a field **more than 36 mT RMS from the dense-edge pulse**, or **more than 69 mT RMS from the dilute-edge pulse**. Each measurement is allowed a 10 kPa error. The dilute-edge model also stays more than **27 mT RMS** from every such equilibrium throughout the predeclared 1.5-second operating point. These statements use a 5.01 T RMS guide ceiling and at most 1 mT of actual guide response over the bore. Wall traction, cut flux, transition pressure and the proposed equilibrium's plasma currents may vary freely. [Lean inequalities](../../PlasmaLean/Design/BurnEquilibriumDistance.lean) · [Finite operating point](shaped-wall-protected-pulse-performance.md)

## A pressure measurement inside the vessel

Use the physical distance \(r\) to the central circle of major radius \(R=N\ell\). The bore \(r<c=0.99\ell\) has compact closure inside the N-265 wall. Set \(b=0.80\ell\) and \(a^2=2b^2\log(c/b)\), so \(a\simeq0.5223\ell<0.65\ell\). Write \(h=1+(r/R)\cos\theta\), \(e_r=\nabla r\) and \(V_c=2\pi^2 R c^2\). In the compact displacement \(X=f(r)e_r/h\), choose

\[
 f(r)=
 \begin{cases}
 r/2 & 0\le r\le a,\\
 a^2/(2r)& a\le r\le b,\\
 r\log(c/r)& b\le r\le c,\\
 0&r\ge c.
 \end{cases}
\]

The function is continuous, Lipschitz and regular at the axis in Cartesian cross-section coordinates. In \(dV=h r\,dr\,d\theta\,ds\) with \(s=R\phi\), its divergence is \((rf)'/(rh)\). The inner disk has positive weight, the intervening region has weight zero, and the outer annulus has negative weight since \(2\log(c/r)-1<0\). Integration over \(r\) shows the absolute weights of the disk and annulus agree. Thus

\[
 V_c^{-1}\int p\operatorname{div}X=\alpha(\bar p_h-\bar p_c),\qquad
 \alpha=a^2/c^2>0.277 .
\]

The hot and cold bars denote the averages under their respective positive weights \(|\operatorname{div}X|dV\). Pointwise core and edge estimates suffice. The annular weight used here differs from the constant radial divergence in N-274. Both measurements lie wholly in the protected regions of N-275 and N-279. [Original compact test and physical volume element](shaped-wall-pressure-energy-rigidity.md)

## Why use a logarithmic return

In a straight tube the eigenvalues of \(Q_X=(\operatorname{div}X)I-2\operatorname{sym}\nabla X\) are \(f/r-f'\), \(f'-f/r\) and \(f'+f/r\). Their absolute values are at most one in all three pieces. On the outer annulus the radial shear \(f/r-f'\) is exactly one. For any absolutely continuous radial return from \(b\) to \(c\) with \(f(c)=0\), a bound \(f/r-f'\le K\) implies \((f/r)'\ge-K/r\). Integration gives \(f(b)/b\le K\log(c/b)\). A divergence-free intermediate region with the stated core normalization fixes \(f(b)=a^2/(2b)\). The logarithmic return therefore attains the largest possible \(a^2/(Kc^2)\) for this class at these outer radii. This argument optimizes the straight radial test. Other displacement fields and other stress measurements remain available.

In the ring torus the division by \(h\) cancels curvature from the pressure measure. The remaining operator error is bounded as in N-274 by \(4|f|/(Rh^2)\) in addition to the straight bound \(h^{-1}\). Here \(\max|f|=a/2\) and \(N\ge2^{45}\), so \(\|Q_X\|_{\infty,\mathrm{op}}\le1.000001\). Compactly supported smooth approximations of the Lipschitz test converge in the weak stress pairing with integrable stress. [Bore and winding bounds](shaped-wall-electrostatic-sheath.md)

## What an equilibrium must change

Use volume divided by \(V_c\) to measure RMS magnetic fields on the bore. Let \(H\) be its restriction of the harmonic guide, \(B_{\rm p}\) the physical pulse field, and \(B\) a proposed static equilibrium field. The latter may have its own current and boundary field. Subtracting the vacuum stress identity from the equilibrium's compact weak test gives

\[
 2\mu_0\alpha(\bar p_h-\bar p_c)+
 \langle B,Q_X B\rangle-\langle H,Q_XH\rangle=0 .
\]

Here the inner product uses normalized physical volume. Static MHD gives this identity also for piecewise smooth states with force-balanced interfaces. An independent force or a material membrane in the bore contributes its own work. These stress and force tests use only interior quantities. [Weak static MHD and boundary stress](https://arxiv.org/abs/2108.05977)

Suppose the two observed pressures differ by \(g\), their combined absolute error is at most \(e\), and the unknown extra stress contributes at most \(P_*\) pascals in the normalized weak test. Write \(d=\|B-B_{\rm p}\|_{\rm rms}+\|B_{\rm p}-H\|_{\rm rms}\). The triangle inequality and the Cauchy–Schwarz inequality for the magnetic stress give the necessary bound

\[
 2\mu_0\alpha(g-e)\le 2\mu_0P_*+
     \|Q_X\|_{\infty,\mathrm{op}}(2\|H\|_{\rm rms}d+d^2).
\]

The theorem `necessary_error_budget` proves this bound in a real Hilbert space. The result applies to tightly wound currents, high spatial frequencies and unknown pressure in the entire transition. It requires a bound on the RMS field itself. Smoothing a measured field before computing its RMS error could discard magnetic stress.

| Pulse and interval | Lower bound on observed hot minus cold pressure | Field error required of an unforced equilibrium |
| --- | ---: | ---: |
| Dense edge, at four-percent core burn | 559,347 Pa | >36 mT RMS |
| Dilute edge, at four-percent core burn | 1,039,999 Pa | >69 mT RMS |
| Dilute edge, throughout the 1.5 s operating point | 429,999 Pa | >27 mT RMS |

The table takes \(P_*=0\), \(e=20\) kPa, \(\mu_0\ge1.25\times10^{-6}\) in SI, and the two field ceilings stated above. At the core burn gate the protected pressure is above 1.04 MPa. The dense cold edge has 480,652.9902 Pa and the dilute cold edge has less than 1 Pa. At every time in the shorter operating point the hot fuels each retain at least \(0.865n_0\) and have pressure temperature above 13.75 keV. Electrons remain at \(2n_0\) and at least 15 keV. Together these exceed 430,885 Pa even before adding any ash. In particular the 27 mT gap holds from the beginning of the very pulse that attains the absorbed-gain target. The dense branch starts pressure matched, so the dense four-percent result concerns its later state. [Pressure-matched launch and full-gate pressures](shaped-wall-isobaric-causal-burn.md) · [Fixed-time kinetic performance](shaped-wall-protected-pulse-performance.md)

The compiled theorem `performance_excludes_close_static` also obtains the 27 mT exclusion directly from the finite-pulse operating predicate. The rounded design floors alone give at least 429,000 Pa of thermal D, T and electron pressure on every core readout. In this pulse the protected core is homogeneous, so its measured thermal pressure supplies the same lower bound for the positive weighted hot mean. The dilute annular pressure below 1 Pa and the field-response ceiling are independent measurements. This version therefore applies even without using the sharper 430,885 Pa kinetic estimate.

## Dilation reduces the local force density

For either model the fixed-time comparison of N-275 and N-284 gives \(\sup|B_{\rm p}(t,x)-H(x)|\le C_B/s\) for \(s=\ell/L_0\) and any fixed reference length \(L_0\), with the SI field normalization included in \(C_B\). Freeze the comparison at \(x\). Its homogeneous field is the constant value \(H(x)\), its electric field vanishes, and the corresponding local difference has weighted Sobolev norm \(O(1/s)\) uniformly through the burn. Local point evaluation gives the claimed field bound, including the cold collar where the difference is zero. A sufficiently large admissible dilation therefore achieves 1 mT. No particular finite number for that sufficient dilation follows from the continuation proof. The 5.01 T guide bound must be selected or measured for the same bore. [Local comparison and its scale](shaped-wall-slow-profile-transport.md)

The same estimate for one additional spatial derivative gives \(\nabla B_{\rm p}=O(1/s)\) and \(\nabla p_{\rm tr}=O(1/s)\), with \(p_{\rm tr}=\frac13\sum_s\int p\cdot v_s f_s\,d^3p\) the lab-frame charged scalar trace. At each point the frozen reference used for differentiation is spatially constant. The weighted momentum norm controls the pressure moment. The trace agrees with the observed isotropic scalar pressure on both protected regions. Consequently the absolute local force density of that scalar proxy is \(O(1/s)\) in N/m³. Yet its compact stress residual divided by bore volume exceeds **150 kPa** at the dense-edge crossing and **283 kPa** at the dilute-edge crossing when the pulse has at most 1 mT guide response. These last comparisons use the observed pressures without measurement error. Equivalently, at least this much normalized weak work must come from any additional balancing stress on that same field. There is no discrepancy in units: the test displacement has length proportional to \(\ell\). A small dimensional force density across an increasingly large bore can conceal a finite magnetic distance to every equilibrium consistent with the measurements. Simulations often use normalized force-error measures at a given device size. The bounds here apply to this specified pulse and normalization. [Force errors in 3D equilibrium calculations](https://arxiv.org/abs/2203.17173)

The estimates exclude both explicit kinetic pulses and their indicated neighborhoods as common static witnesses. A pressure-supporting field outside the excluded neighborhood, a changed edge preparation or an explicitly modeled additional force requires a new common-state calculation.
