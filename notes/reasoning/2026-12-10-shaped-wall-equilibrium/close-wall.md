# All-period ideal interface stability on the prescribed close wall

**Conclusion.** Fix \(0<s\le1/4\), \(b=1\), and choose the unperturbed plasma radius \(a\) with \(1<b/a\le1+s/16\). In magnetic units choose the core axial field \(B_i=1\), exterior axial field \(B_e=\sqrt{1-3s/4}\), and exterior azimuthal field \(K/r\) with \(K/a=\sqrt{s}\). The core pressure is \(p=s/(8\mu_0)\), and the exterior is vacuum. Use the original N-220 outer wall with its repeated cells, a freely moving plasma interface and a passive perfectly conducting rigid exterior boundary. For each fixed \(s,a\), sufficiently small N-220 wall amplitude and bending give an exact stepped-pressure equilibrium with positive interface energy for **all** physical perturbation sectors, including those which break cell symmetry. The smallness threshold is independent of the number of cells. This is an informal linear ideal-MHD result. Interior fluid relabelling still produces zero energy at zero interface displacement.

The supplied straight-cylinder analysis proves a period-independent \(H^{1/2}\) gap. Its Lean module proves the arithmetic bounds conditional on the physical Fourier energy reduction and Bessel estimates. The argument below transfers this gap to the curved equilibrium using one-cell estimates that remain uniform as the Bloch wave number approaches zero. [Supplied cylinder study, lines 179–377 and 446–494](../../../sources/fusion_complex_geometry_reproducibility/continuation_stability.tex) · [CylinderInterfaceGap.lean](../../../PlasmaLean/Theory/Stability/CylinderInterfaceGap.lean)

## Existence and boundary conventions

Use the same one-cell radial graph map for the free interface as in the [fixed-wall implicit-function proof](ift-check.md), with the two declared longitudinal periods and the exterior meridional period \(2\pi K\) held fixed during the static solve. Set the pressure jump to its straight value. The pointwise final interface obeys continuity of total pressure, and the two harmonic fields are tangent to their own boundaries. The derivative of the static residual for a nonconstant Fourier mode is the sum of the positive inner and outer Neumann energies minus \(K^2/a^3\). The supplied uniform estimates give a positive elliptic first-order multiplier for every such one-cell mode. For the constant radial displacement the derivative at fixed periods and fixed pressure remains \(-K^2/a^3\ne0\). Thus the static one-cell inverse exists, including on constants. The elliptic implicit-function argument applies for this fixed \(s\) and fixed shell width. A periodic solution in the metric \(dx^2+dy^2+(1+\kappa x)^2 dz^2\) repeats on the actual embedded torus for \(\kappa=1/N\). The two fields, interface and derivatives on one reference cell approach the cylinder ones as wall deformation and \(\kappa\) tend to zero. The close-wall inequality can be imposed by moving the plasma interface outward while retaining the given physical outer wall.

Ideal stability uses the fluxes of the resulting equilibrium and permits reversible adiabatic fluid motions and a free normal interface displacement. The conducting wall stays fixed. Passive vacuum harmonic-flux terms have nonnegative perturbation energy. A feedback power supply imposing different time-dependent work or a resistive exterior requires its own energy equation. For nonzero \(K\) there is a physical sheet current at the pressure jump. The two bulk fields are curl-free. Their different longitudinal periods are supported by a poloidal sheet-current component. Choosing a sufficiently small fixed \(s\) changes both the pressure and the required shell width. The argument gives no threshold uniform as \(s\downarrow0\).

## Reduce every perturbation to boundary sources

Use a reference cell of length \(2\pi\) with axial variable \(z\), and write the physical normal interface displacement as \(\eta\). Decompose the \(N\)-cell fields under the cyclic cell rotation into characters \(e^{2\pi i q}\), where \(q\in N^{-1}\mathbb Z\) represented in \([-1/2,1/2]\). Represent the amplitudes by periodic functions after division by \(e^{iqz}\). Quadratic energies are orthogonal across characters and can be computed per cell. On the straight product the periodic gradient becomes \(d_q=(d_\perp,\partial_z+iq)\). Write \(d_{\Sigma,q}\) for its tangential pullback. Sobolev norms of periodic amplitudes, with frequency \(n\) or \(n+q\), are uniformly equivalent in this interval.

On either region \(U_\pm\), the normal magnetic perturbation specified by tangency on the moving interface is, up to the outward-normal sign,
\[
b\cdot n=\operatorname{div}_{\Sigma}(\eta B_\tau).
\]
On the fixed outer wall it is zero. This follows from the frozen-in curl in the plasma, or the linearized tangency condition in the vacuum. In physical covariables the energy of the corresponding harmonic gradient is the squared norm of the boundary functional
\[
\mathcal L(\eta,v)=-\int_{\Sigma}\eta B^\alpha_\tau\,
          \overline{(d_{\Sigma,q}v)_\alpha}\,dS
\]
in the dual of the scalar Dirichlet-energy space \(A(v,v)=\int_{U_\pm}|d_qv|_g^2\,dV_g\). The sign convention has no effect on the squared norm. At \(q=0\) use periodic functions modulo constants. Given any solenoidal field of the prescribed normal trace, its harmonic-gradient component realizes this minimum energy by orthogonality. Accordingly the actual plasma magnetic perturbation \(Q=\nabla\times(\xi\times B_-)\) and vacuum perturbation each supply at least their own squared dual norm. This reduction uses only the nonnegative bulk terms with \(j_-=0\) and \(\nabla p=0\). The ideal surface term is multiplication by \(\mu_0[\partial_n(p+|B|^2/(2\mu_0))]\) in the normalization \(2\mu_0\delta W\). Its cylinder value is \(-K^2/a^3\).

## Uniformity at \(q=0\) and exact restoration of the constant mode

Let \(A_0(v,v)=\|d_q v\|_2^2\) on each straight reference product cell. Decompose \(v=c+w\) with \(c\) its flat cell average. There is a constant depending only on the fixed disk or annulus and cell length such that
\[
\|w\|_{H^1}+|q||c|\ \le\ C\, A_0(v,v)^{1/2}.
\]
For the nonzero axial harmonics, \(|n+q|\ge |n|/2\). On the zero axial harmonic use the cross-section Poincaré inequality on its zero-mean part, and orthogonality of that part to the scalar constant. This proves the estimate including both end points of the Bloch interval. The trace theorem on the fixed cell gives
\[
\|d_{\Sigma,q}{\rm Tr}\,v\|_{H^{-1/2}(\Sigma)}
   \le C' A_0(v,v)^{1/2}.
\]
Indeed apply the trace theorem to \(w\) and note that the constant contributes only \(iqc\,dz\). A bound for the potential's full \(L^2\) norm would diverge for \(q\to0\). The magnetic estimate uses its derivatives.

Pull the perturbed regions back by the one-cell graph charts. Write \(\delta\) for the sum of their \(C^2\) deviations from the reference geometry and the \(C^1\) deviations of the pulled-back field coefficients and total-pressure normal derivative as needed; higher fixed smooth convergence is available from the static solve. Uniformly in \(q\), one has \((1-C\delta)A_0\le A\le(1+C\delta)A_0\). The change in surface vector density \(B^\alpha_\tau dS\) is \(O(\delta)\) in the Lipschitz multiplier norm on \(H^{1/2}\). Consequently
\[
|\mathcal L-\mathcal L_0|(\eta,v)\le C\delta\|\eta\|_{H^{1/2}}\sqrt{A_0(v,v)},
\qquad
|\mathcal L_0(\eta,v)|\le C\|\eta\|_{H^{1/2}}\sqrt{A_0(v,v)}.
\]
Taking suprema in the common energy space and using the equivalence of its two norms shows
\[
\left|\|\mathcal L(\eta,\cdot)\|_{A^*}^2-
       \|\mathcal L_0(\eta,\cdot)\|_{A_0^*}^2\right|
  \le C\delta\|\eta\|_{H^{1/2}}^2 .
\]
This holds independently for each magnetic region with constants uniform in \(N,q\). The surface term obeys the same estimate, directly by a uniform \(L^\infty\) bound and convergence of the surface measure.

The single sector \(q=0\) needs one additional projection. For periodic displacements on the actual cell, integration by parts gives the exact identity
\[
\int_{U_-} B_-\cdot Q\,dV
       =-\int_\Sigma\eta |B_-|^2\,dS .
\]
The end faces cancel, \(\nabla\times B_-=0\) inside the core, and \(B_-\cdot n=0\). The field \(B_-\) is orthogonal to every gradient of a periodic potential. Thus in addition to the inner dual Neumann energy one may retain
\[
R(\eta)=\frac{\left|\int_\Sigma\eta |B_-|^2dS\right|^2}
                   {\int_{U_-}|B_-|^2dV}.
\]
It is the squared magnitude of an independent component of the **same** \(Q\). At the baseline this term supplies \(2B_i^2/a\) per unit area times the squared constant Fourier amplitude. The baseline coefficient at \((m,k)=(0,0)\) is therefore at least \(2-s\) in units of \(B_i^2/a\), already sufficient for the stated gap after subtracting the curvature contribution. The omitted adiabatic and vacuum flux terms can only increase the energy. The one-cell denominator in \(R\) stays bounded away from zero for small perturbations. Elementary perturbation of this single functional gives \(|R-R_0|\le C\delta\|\eta\|_{L^2}^2\). At \(q\ne0\) the constant test on the periodic envelope has gradient \(iq\,dz\); its contribution to the dual energy remains finite as \(q\to0\). A separate rank-one term is unnecessary there.

## Summing all sectors

The straight lower form consisting of the two dual energies, the surface term and the \(q=0\) rank-one term has, in normalized units, Fourier coefficients bounded below by
\[
(s^2/80)(1+|m|+a|n+q|).
\]
The supplied bound applies to every real axial wave number. The modified straight lower form has exactly the supplied nonconstant magnetic minimum; the pressure penalty vanishes for its harmonic minimizer at \(k\ne0\), and a divergence-free transverse extension costs zero in the core at \(k=0,m\ne0\). Only the favorable constant-mode terms have been discarded, as checked above. The positive weighted Fourier norm is equivalent to the square of the one-cell \(H^{1/2}\) norm. Thus with \(c_s>0\) the straight coefficient in dimensional units, the perturbed physical energy satisfies for each character
\[
 2\mu_0\delta W_q\ \ge\ (c_s-C_s\delta)\|\eta_q\|_{H^{1/2}}^2 .
\]
Choose the cell geometry and its exact solution close enough that \(C_s\delta<c_s/2\). Summing the \(N\) characters proves the gap on the full bent torus. The constants are uniform in physical period at that fixed reference equilibrium. At zero interface displacement the original volume and vacuum energies are nonnegative. In particular a displacement with negative energy cannot be hidden in a bulk mode lacking interface trace.

This proves all-mode ideal linear energy stability in the stated rigid, perfectly conducting wall and plasma–vacuum model. It also identifies why the [equal-axial-field instability](stability-new-branch.md) is compatible with stability of this branch. Here the exterior axial field and the narrow wall gap are prescribed together with the pressure. The calculation gives no finite-resistivity wall stabilization time, nonlinear free-boundary stability, or thermal-power balance.

## Compatibility with the two winding surfaces

One can choose \(s>0\) small enough to preserve the N-220 prescribed rotations on two internal tori of this same stable equilibrium. Take \(a=b/(1+s/16)\), so the shell thickness \(t=b-a\) shrinks with \(s\). The finite set of **forced first-order wall harmonics** has \(n\ne0\) in each mode \(e^{i(m\theta+n z)}\). Let \(v,h\) be the interface and outer-wall radial displacement coefficients for one mode. Put \(F_i=nB_i,\ F_a=nB_e+mK/a^2,\ F_b=nB_e+mK/b^2\). If \(u_\pm\) are the first-order harmonic potentials, inner tangency and stress give
\[
 u_-'(a)=iF_i v,\quad u_-(a)=iF_i L_-(m,n)v,\quad
 u_+(a)=\frac{F_i}{F_a}u_-(a)+\frac{K^2 v}{iF_a a^3},\quad
 u_+'(a)=iF_a v .
\]
For each fixed forced mode, \(F_i,F_a,F_b\to nB_i\ne0\), and \(L_-(m,n)\) is bounded as \(a\to b\). The annular harmonic radial ODE has uniformly bounded coefficients across this shrinking shell, since it stays away from the axis. Its initial value and derivative are \(O(|v|)\), so integration to the outer wall gives \(i F_b h=u_+'(b)=(iF_a+O(t))v\). Consequently \(v\to h\) and the core first-order field converges in every fixed interior derivative norm to that of the original N-220 packet. This fixed-mode argument needs no uniform static inverse as \(s\to0\).

The linear equations preserve each forced helicity. At second order, products with zero longitudinal frequency pair the same first-order helicity, so their mean also has zero angular index. The second interface correction enters core tangency only through its axial derivative. Thus the longitudinal mean of the second-order harmonic core potential has no nonconstant transverse part, as in the [two-surface continuation calculation](ift-check.md). The averaged core rotation and its action derivative are continuous functions of the finitely many first-order packet coefficients. Choose \(s>0\) small enough to retain N-220's strict rotation and shear margins at both selected collars. Then keep this \(s\) and its positive shell width fixed while taking the N-220 amplitude sufficiently small for the interface gap and the two-frequency KAM proof. This order of choices gives the two target tori and the energy stability on one pressure-bearing state. A claim about the original particle wells on this new field still requires an independent check of its strength jets.
