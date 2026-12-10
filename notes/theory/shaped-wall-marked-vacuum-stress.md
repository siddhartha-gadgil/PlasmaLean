# Two retained magnetic surfaces determine vacuum traction on an arbitrary pressure core

| Field | Value |
|---|---|
| ID | N-316 |
| Kind | Three-surface vacuum rigidity, tolerance to winding error, and finite-volume pressure and flux constraints |
| Addresses | G-1, G-2, G-4, G-8, Q-20, Q-30, Q-39 |
| Depends on | N-220 marked magnetic tori and wall, N-228 affine stress, N-236 mean-graph harmonic response, N-253 marked volumes, N-274 energy and flux pairing, N-308 protected interior traction, N-313 annular harmonic periods |
| Status | Lean checks the radial operator, sign and strict minimum principle, the period-to-work inequality, full integrated Gram identity, spectral flux estimate and SI consequences. Shape response, elliptic uniformity and transmission of physical traction are manuscript arguments. |
| Last updated | 11 December 2026 |

**Retaining the two original N-220 magnetic surfaces as geometric sets fixes the exterior vacuum field up to a scalar, even if both windings and both drive periods are free.** This holds when the region from the inner mark to the wall is entirely current-free, with no intervening sheet or material support. One poloidal harmonic field can be tangent to the inner mark and the wall, but a signed normal component prevents it from being tangent to the intermediate mark. A bounded-strength exterior then rules out a macroscopic hot pressure core for sufficiently weak shapes, with arbitrary fields, currents and balanced sheets inside the inner mark and completely free core cut flux. With just one retained mark, an upper bound on the absolute full-device winding already gives the same weak-shaping pressure exclusion. [Original geometry](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Annular period and winding test](shaped-wall-helical-pressure-matching.md) · [Lean proofs](../../PlasmaLean/Design/MarkedVacuumStress.lean)

## Why an intermediate mark fixes the second vacuum period

Use dimensionless minor coordinates and \(s=N\phi\). Let \(T_a,T_b,W\) denote the inner and outer original marks and the vessel wall, with fixed limiting minor radii \(a<b<1\). In the current-free annulus \(T_a\) to \(W\), every tangent vacuum field has the form \(cH+dG\), where \(H\) is the filled harmonic guide and \(G^\flat=d\theta+du\) has meridional period \(2\pi\) and zero longitudinal period. This follows from harmonic Neumann uniqueness in the two period classes and does not impose extra symmetry. Since \(H\) is already tangent to \(T_b\), it suffices to prove that \(G\) has a nonzero normal reading there.

Write \(U=U_j(n,r)>0\) for the regular modified Bessel solution in the packet, \(L=n^2+j^2/r^2\); thus \(U''+U'/r-LU=0\). Divide the following linear response by the nonzero signed potential coefficient in \(H\). For the positive-frequency mode with phase \(\varphi=j\theta-ns\), the surface's nonzero-frequency radial displacement is \(\epsilon U'(r)\cos\varphi/n+o(\epsilon)\). The harmonic potential correction for \(G\) on the **entire** annulus is \(\epsilon k(r)\sin\varphi\), with
\[
 k''+k'/r-Lk=0,\qquad k'(a)=-\frac{jU'(a)}{na^2},\quad
 k'(1)=-\frac{jU'(1)}{n}.
\]
On the intermediate graph the coefficient of the physical defining-function residual \(G^r-R_\theta G^\theta-R_sG^s\), in the same sine convention, is \(\epsilon m(b)+o(\epsilon)\), where
\[
 m(r)=k'(r)+c_0(r)U'(r),\qquad c_0(r)=j/(nr^2).
\]
The **plus** sign comes from subtracting the angular derivative of the cosine displacement against \(G_0^\theta=1/r^2\). Zeroth-order longitudinal speed is zero. Integrating \(R_s=(H^r-R_\theta H^\theta)/H^s\) gives the oscillatory displacement in each fixed required differentiability norm. Each exact longitudinal mean graph is permitted to differ from its limiting circle by \(o(1)\), with no asserted \(O(\epsilon)\) rate. On the two mean boundaries the \(d\theta\)-period field and its trace on the mean intermediate graph are independent of \(s\); these backgrounds make no contribution to the selected nonzero frequency. Pulling the oscillatory displacements back to fixed annuli and differentiating the uniformly invertible mean-zero Neumann problem gives the stated round-shell first variation. Evaluation on the displaced intermediate graph includes its slope term above. The \(O(\epsilon^2)\) bend is independent of \(s\) at fixed radius. This is the same mean-domain reduction used for the physical shell trace in N-236. [N-236 first variation](../reasoning/2026-12-10-shaped-wall-equilibrium/fixed-shell-rank.md)

There is a sign for every mode \(j\ge2,\ n>0\). For any radial solution of the above Bessel equation its derivative \(y\) satisfies
\[
 \mathcal L y=y''+(1/r-L'/L)y'-Qy=0,\qquad
 Q=L+1/r^2+L'/(rL)>0 .
\]
Indeed \(L'=-2j^2/r^3\), so \(Q\ge n^2+(j^2-1)/r^2\). As \(c_0'=-2c_0/r\),
\[
 \mathcal Lm=\frac{4c_0}{r}
 \left[\left(\frac1r+\frac{L'}{2L}\right)U'-U''\right]<0.
\]
The positive series for \(U\) has powers \(r^{j+2k}\). Termwise \(U''\ge(j-1)U'/r\ge U'/r\), and \(L'<0,\ U'>0\). With \(m(a)=m(1)=0\), any negative minimum in the interior would give \(\mathcal Lm\ge0\). An interior zero of a nonnegative solution gives the same contradiction. Thus **\(m(b)>0\) for every fixed \(a<b<1\)**. The actual first packet contains the nonzero \((2,2)\) mode: its wall cosine amplitude lies strictly between 15 and 16, and \(U'(1)>0\). Hence the physical normal mode is nonzero for all sufficiently small positive \(\epsilon\). The conclusion is \(d=0\) exactly, irrespective of the new rotational transforms or the new meridional period. No uniform separation result is claimed for a third torus approaching an endpoint as \(\epsilon\to0\). [Actual packet and certificate](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Modified Bessel series](https://dlmf.nist.gov/10.25)

## One retained mark with imperfect winding information

Alternatively let \(D\) be the solid inside **one** original mark \(T\), with source-free annulus \(T\) to \(W\). It suffices to know the signed full-device rotation of the actual vacuum field there to within \(\Delta\) of the original signed lifted value. An absolute upper bound on its magnitude is sufficient for bounded \(\Delta\); a lower threshold alone is insufficient in this one-mark case. Use the dimensionless N-313 normalization for \(H,G,c,d\), and reinsert a fixed field scale \(B_*\) for SI stresses. Orient the field so its toroidal section speed is positive. N-313 gives
\[
 |d|\le\frac{\Delta |c|\ \|ds(H)\|_\infty}
                  {N\min_T\lambda(G)-\Delta\|ds(G)\|_\infty}.
\]
The numerator slowness factor is uniformly bounded; \(\min\lambda(G)\) is bounded away from zero. For \(\Delta=o(\sqrt N)\) this implies \(|d|\le C|c|\Delta/N\). Assume \(|c|\) uniformly bounded, for example by calibration of its longitudinal period. A uniformly bounded field strength on the mark also suffices in this comparison range since the two harmonic basis fields converge there to independent, uniformly nonsingular directions.

The difference of boundary tractions from the static reference \((B_*cH,p_e)\) is \(B_*^2[c d\,H\cdot G+d^2|G|^2/2]n/\mu_0\), with \(p_e\) the uniform exterior pressure. This formula permits a free current sheet on \(T\) if it transmits total traction. For the horizontal displacement \(X=R e_R\), its absolute lever obeys \(\int_T|X\cdot n|\,dA/|D|\le C N\), because \(R=O(N\ell)\), area \(O(N\ell^2)\), volume comparable to \(N\ell^3\). Retaining this large factor matters.

On the mark \(|G|=O(1)\) and \(H\cdot G=o(1)\) by convergence to the axial and poloidal basis fields. This convergence already suffices for **every bounded** \(\Delta\). A rate follows by using the longitudinal mean graphs as above. Their harmonic field \((d\theta+du)^\sharp\) has zero physical longitudinal component by translation symmetry, zero longitudinal period and the diagonal bent metric. The oscillations of both boundaries are \(O(\epsilon)\) in \(C^{2,\alpha}\); this follows for the mark by the tangency equation, high fixed-norm KAM convergence and bounded integration over one cell. A radial interpolating pullback changes the metric and conormal coefficients by \(O(\epsilon)\). Uniform Schauder estimates for the mean-zero scalar Neumann correction give \(O(\epsilon)\) change of the harmonic one-form in \(C^0\); undoing the pullback also costs \(O(\epsilon)\) in the longitudinal component. The mean graph itself need not be \(O(\epsilon)\) close to a circle. The filled \(H=ds^\sharp+O(\epsilon)\) uniformly. Thus \(\|H\cdot G\|_\infty=O(\epsilon)\) in this fixed-mark family.

The physical horizontal work difference per volume therefore satisfies
\[
 \mu_0 |W_h|\le C B_*^2 c^2 \left(\Delta\epsilon+\frac{\Delta^2}{N}\right).
 \tag{1}
\]
The known finite lever, cross term and period bound may be used before taking limits. Since \(N=\lceil2^{-37}\epsilon^{-2}\rceil\), (1) tends to zero also for \(\Delta=o(\sqrt N)\). This is a bound on the *total device lift*, not a tolerance specified per cell. No numerical shape cutoff or tolerance constant is certified.

## Pressure exclusion with unrestricted core fields and flux

The intermediate-surface test also has an error budget that requires no winding measurement. Keep \(T_a,W\) exactly magnetic and the same annulus source-free, take \(D\) inside \(T_a\), and permit a leakage reading \(\eta=\|(cH+dG)\cdot n_b\|_\infty\) on the *original* \(T_b\), in field units of \(B_*\). The nonzero first-order Fourier test and uniform upper bound on the defining-function gradient give \(\|G\cdot n_b\|_\infty\ge k\epsilon\) for some fixed \(k>0\). Since \(H\) is tangent there, \(|d|\le\eta/(k\epsilon)\). The lever and trace estimates above give
\[
 \mu_0 |W_h|\le C B_*^2 N\bigl(|c|\eta+\eta^2/\epsilon^2\bigr).
\]
For bounded \(c\) and \(N\asymp\epsilon^{-2}\), normal leakage \(o(\epsilon^2)\) still gives vanishing traction mismatch. Thus supporting a fixed positive pressure excess in this class requires a normalized transverse field of at least \(c_1\epsilon^2\) somewhere on the intermediate mark for all sufficiently small shapes, with \(c_1>0\) depending on the pressure, geometry and field scale. This is a pointwise supremum requirement; the *net* normal flux through any closed mark vanishes by solenoidality.

The affine virial uses the Euclidean static stress \(T=p I+(|B|^2 I/2-B\otimes B)/\mu_0\). Assume its weak divergence vanishes inside \(D\) and that the boundary transmits the observed vacuum traction. Internal smooth currents, nonsymmetric fields, static pressure jumps with balanced traction and moving the internal interfaces between candidate geometries are allowed. Separate body forces, internal material supports, unaccounted electric stress, or anisotropic kinetic stress change the balance. Tangency at the external mark is required for the vacuum harmonic identification; interior surfaces and pressure leaves can be arbitrary.

Write \(\langle\cdot\rangle\) for the true volume average on \(D\), \(P=\langle p-p_e\rangle\), and \(H_c=B_*cH\). The horizontal test is
\[
 2\mu_0P+\langle B_Z^2\rangle=\langle (H_c)_Z^2\rangle+\mu_0W_h .
\]
Here \(Z\) is the **laboratory vertical**, transverse to the long toroidal guide; \(\|(H_c)_Z\|_\infty=O(B_*|c|\epsilon)\). Exact winding on one mark or retention of both geometric marks in the same vacuum gives \(W_h=0\); (1) handles one mark with rotation tolerance. Consequently fixed positive \(P\) is impossible for sufficiently weak shaping at bounded external field, even with completely free toroidal flux inside the mark. With two retained marks take \(D\) inside the inner one, or the entire outer marked solid with its included vacuum part. The core pressure contribution must then have the stated fraction of the chosen \(D\). A measured hot fraction, any independent source-free subannulus, or a prescribed N-275 volumetric temperature profile is not part of a generic C1 contract. [Original horizontal virial](shaped-wall-stress-obstruction.md) · [Earlier N-308 exclusion from a directly measured cold collar](shaped-wall-shielded-pulse-equilibrium.md)

For example, if \(p\ge480652.9902\) Pa on \(77\%\) of \(D\), \(p\ge0\) elsewhere, and \(0\le p_e\le0.0003204353268\) Pa, then \(P>370100\) Pa. The fraction \(0.77\) is also a conservative lower bound for the ratio of the inner to outer marked solids at weak shaping. With that geometry the heat belongs to the enclosed core, not to the current-free annulus. At matched traction the scaled reference needs over **0.961 T RMS vertical field**. If its vertical RMS is at most \(0.1\) T, the missing horizontal work exceeds **732,200 Pa** for \(\mu_0\ge1.25\,10^{-6}\) SI. A reference at a bounded nominal 5 T scale satisfies the vertical RMS bound at sufficiently small shaping. These figures change with the actual mean pressure or exterior scale; a fixed central field reading alone does not constrain an otherwise unbounded external drive. [N-299 pressures](shaped-wall-dilute-launch-pressure.md) · [N-253 marked volume estimate](shaped-wall-transverse-virial.md)

## How much cut flux would have to change if the vertical test passed?

With exactly matched traction, all Cartesian affine displacements \(X_i=x_j\) give
\[
 G_B=G_c-\delta I,\qquad
 G_B=\langle B\otimes B\rangle,\quad G_c=\langle H_c\otimes H_c\rangle,\quad
 \delta=2\mu_0P .
\]
Indeed the equality of stress averages first gives \(\operatorname{tr}(G_B-G_c)=-6\mu_0P\), then gives all diagonal and mixed entries. This identity and its least-eigenvalue consequence already appear in N-228. It immediately requires \(\lambda_{\min}(G_c)\ge\delta\). For an original \(N\)-fold symmetric mark the two horizontal eigenvalues coincide and the laboratory vertical direction gives the small eigenvalue at weak shaping. The trial core needs no such symmetry. [N-228 tensor and flux derivation](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-stress-virial.md)

Suppose this necessary positivity test passes. Since \(H_c\) is harmonic and tangent to \(D\), cutting the solid torus along one meridional disk and integrating its multivalued potential by parts gives \(\langle B\cdot H_c\rangle/\langle |H_c|^2\rangle=\Phi_B/\Phi_{H_c}\), for a nonzero reference and solenoidal tangent \(B\). Here \(\Phi\) is the signed magnetic cut flux, not a circulation or coil current. In an orthonormal eigenframe of \(G_c\), put \(\lambda_i=\langle (H_c)_i^2\rangle\); Cauchy–Schwarz for each component and then the finite sums gives
\[
 \left|\frac{\Phi_B}{\Phi_{H_c}}\right|
 \le\frac{\sum_i\sqrt{\lambda_i(\lambda_i-\delta)}}{\sum_i\lambda_i}
 \le\sqrt{1-\frac{3\delta}{\langle|H_c|^2\rangle}} .
\]
For \(\delta>0\) and unequal eigenvalues the second inequality is strict, by the equality condition in Cauchy–Schwarz. If the reference RMS strength is at most \(5.01\) T at the quoted \(77\%\) hot fraction, even the weaker bound requires \(|\Phi_B/\Phi_{H_c}|<0.944\), a deficit exceeding \(5.6\%\) in magnitude. On the sufficiently weak actual guide the vertical test rules the state out already. Flux is an independent diagnostic when a different reference passes the vertical test. [Harmonic orthogonality and energy](shaped-wall-pressure-energy-rigidity.md)

Currents or sheets in the annulus where the harmonic identification is invoked remain an open design choice outside these conclusions. So do alternative magnetic surfaces, an external stress not determined by this vacuum field, or a sufficiently large exterior scale. Within the stated volume, pressure, field and vacuum hypotheses the interior field has already been quantified over; changing its current profile alone cannot repair the failed virial.
