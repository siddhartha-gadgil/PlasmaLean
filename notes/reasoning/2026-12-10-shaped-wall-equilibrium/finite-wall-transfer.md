# A resistive-wall growing mode on the bent Euclidean device

In the fixed-source model specified below, the close-wall D–T reference has a weak growing linear MHD mode with rate **greater than \(80\ {\rm s}^{-1}\)** on every sufficiently small-amplitude member. The pressure, reference radius, wall conductance and thickness are held fixed. The number of cells grows as in N-220. This result follows by a strict energy estimate at a prescribed rate on the actual torus; it does not transfer a computed cylinder eigenvalue. Both a thin-sheet law and magnetic diffusion in a conducting layer of finite thickness give the estimate.

## The passive electromagnetic model

Take \(a=1\ {\rm m}, B_i=5\ {\rm T}\), \(0.1288\le s\le0.1290\), \(b=a(1+s/16)\), and the unflowing constant-pressure core with density \(0<\rho\le4.3\,10^{-7}\ {\rm kg\,m^{-3}}\), bounded below by a positive constant. These intervals include the \(10\ {\rm keV}, n_e=10^{20}\ {\rm m^{-3}}\) equimolar reference. Take a rigid nonmagnetic conductor of uniform \(\sigma=5.0\,10^7\ {\rm S\,m^{-1}}\), \(d=0.50\ {\rm mm}\), \(\Sigma=\sigma d=25{,}000\ {\rm S}\), and vacuum outside it. Hold the impressed equilibrium current distribution fixed under perturbation. The original shaped fields can, for example, be supplied by a mechanically supported prescribed DC current sheet at \(b\) and zero static field beyond it. The passive conducting material is distinct from that prescribed current source. The material's two faces are electrically insulating in the finite-thickness model. The unperturbed material may occupy the radial interval from the shaped outer graph to its \(d\)-offset in the radial coordinate, or a smooth normal offset converging to the same round layer. [Close-wall equilibrium](close-wall.md) · [Fixed exterior realization and sign conventions](resistive-wall.md) · [SI reference](thermal-window.md)

Use nonrelativistic, magnetoquasistatic perturbations, ideal core flux freezing, adiabatic compressibility with positive bulk modulus \(\Gamma_1p\) (alternatively impose incompressibility), and finite perturbation magnetic energy at infinity. For a real rate \(\gamma>0\), let \(G=\operatorname{curl}(\xi\times B_-)\) in the core, \(b_v=\operatorname{curl}A\) everywhere outside it, and \(\eta=\xi\cdot n\) on the free interface \(S\). The weak growth-rate form is
\[
 {\cal Q}_\gamma =
 \int_{\rm core}\left(|G|^2/\mu_0+\Gamma_1p\,|\operatorname{div}\xi|^2+
            \gamma^2\rho|\xi|^2\right)dV
 +\int_S U|\eta|^2dS
 +\mu_0^{-1}\int_{\rm exterior}|b_v|^2dV+\gamma {\cal D}.
 \tag{1}
\]
Here \(U\) is the smooth bounded equilibrium total-pressure normal-derivative jump with the sign of the usual plasma–vacuum energy principle. Its circular value is \(-B_i^2s/(\mu_0a)\). The ideal interface condition is \(b_v\cdot n=\operatorname{div}_S(\eta B_+)\), or equivalently the tangential potential trace of \(\xi\times B_+\) up to an exact surface differential in the sector used below. The vacuum normal flux is continuous through the passive wall. For the sheet, \({\cal D}=\Sigma\int_{\rm wall}|P_S A_t|^2dS\), where \(P_S\) projects away tangential gradients. For the material layer \(W\), \({\cal D}=\sigma\int_W|P_W A|^2dV\), where \(P_W\) removes gradients in the three-dimensional conductor. Indeed \(j=\sigma(-\gamma A-\nabla\phi)=-\gamma\sigma P_W A\) by charge conservation, insulating faces and no imposed perturbation voltage. Weak Ampère's law gives the positive sign of \(\gamma{\cal D}\) in (1). The sheet equation follows by the surface version of the same calculation. The outer air contributes magnetic energy on its entire Euclidean extent. [Bernstein et al., energy principle](https://doi.org/10.1098/rspa.1958.0023) · [Haney and Freidberg, passive-wall variational method](https://hdl.handle.net/1721.1/95019) · [Fitzpatrick, finite-thickness wall and vector potential](https://doi.org/10.1063/5.0239148)

## An explicit compactly supported trial at \(\gamma=80\)

On the straight cylinder use the complex \(m=1\), counter-helical rigid transverse translation \(\xi=\eta_0(e_x+i e_y)e^{ikz}\), so the normal trace is \(\eta_0 e^{i(\theta+kz)}\). Its divergence is zero and its squared norm integrated over the core, divided by interface area and \(|\eta_0|^2\), equals \(a\). Set \(x=a|k|\), \(e=B_e/B_i=\sqrt{1-3s/4}\), and \(c=5a/4\). In \(a<r<c\) take the gradient of \(u(r)e^{i(\theta+kz)}\) with \(u'(a)=g=i(B_i/a)(\sqrt{s}-ex)\eta_0\) and \(u'(c)=0\). Beyond \(c\) set the perturbation to zero. The scalar compliance at \(a\) is at most \(Ca,\ C=41/9\), by monotonicity in \(k^2\) and the exact \(k=0\) annular solution. After division of (1) by \(B_i^2|\eta_0|^2/(\mu_0a)\) times interface area, the static trial costs at most
\[
 x^2+C(\sqrt{s}-ex)^2-s.
\]
Choose \(x=Ce\sqrt{s}/(1+Ce^2)\). Then \(\sqrt{s}-ex=\sqrt{s}/(1+Ce^2)\), and the static upper bound is \(-s(1-3Cs/4)/(1+Ce^2)<-0.0140\) throughout the stated \(s\)-interval. [Cylinder energy and finite-collar bound](resistive-wall.md)

To estimate the passive cost, divide \(u\) by its complex \(g\). The radial equation \((ru')'=(1/r+k^2r)u\) with the specified data gives \(u/g<0\) and \(0\le ru'(r)/g\le a\). For example start at \(c\) with \(u(c)/g<0\) and zero derivative, integrate backwards, and rescale to unit derivative at \(a\). Also \(|u(r)|\le|u(a)|\le Ca|g|\). The radial gauge \(A_r=0\) can be anchored at \(c\) by
\[
 rA_\theta(r)=-\int_r^c t(b_v)_z(t)\,dt,\qquad
 A_z(r)=\int_r^c(b_v)_\theta(t)\,dt .
\]
Solenoidality and \(u'(c)=0\) give the remaining radial component of its curl. Extending \(A\) by zero introduces no distributional surface magnetic field at \(c\). Add a surface scalar gauge near \(b\) to make \(A_t(b)\) coexact, keeping the scalar independent of \(r\) throughout the conductor and cutting it off before \(a,c\). With \(q_b^2=b^{-2}+k^2\),
\[
 |A_t(b)|=|u'(b)|/q_b\le a|g|/(bq_b)\le a|g|.
\]
Thus the normalized sheet term is at most \(\mu_0\Sigma\gamma\, b\,s/(1+Ce^2)^2<0.000157\,\gamma\), with \(\gamma\) in \({\rm s^{-1}}\).

For the material layer the radial gauge remains in force there. Since \(|(b_v)_t|\le Ca\sqrt{a^{-2}+k^2}|g|<4.8|g|\), the two radial potential equations give \(|A(r)|\le |A_t(b)|+4.8d|g|\) for \(b\le r\le b+d\). The volume projection can only reduce its \(L^2\) norm. The normalized cost is at most
\[
 \mu_0\Sigma\gamma (b+d)(1+4.8d/a)^2 \frac{s}{(1+Ce^2)^2}<0.000158\,\gamma .
\]
The core inertial cost is \(\gamma^2\mu_0\rho a^2/B_i^2<1.4\,10^{-10}\) at \(\gamma=80\ {\rm s^{-1}}\). Using \(\mu_0<1.257\,10^{-6}\ {\rm H/m}\) gives a strictly negative upper bound below \(-0.0013\) in either model. The trial at \(1\ {\rm s^{-1}}\) has a larger negative margin. The volume argument does not require a skin-depth approximation. The \(60\ {\rm s^{-1}}\) eigenvalue illustrated in the cylinder companion concerns a different axial wave number.

## Why the strict inequality holds on the actual Euclidean torus

Fix \(s,a,B_i,\sigma,d,\gamma\) as above. For each sufficiently large \(N\) choose an admissible \(k_N\) tending to the chosen dimensional \(k\). Its cell character is separated from the trivial character and from its complex conjugate; in N-220 cell units \(a|k|\simeq0.304\). Use a smooth one-cell diffeomorphism carrying the three interfaces \(a,b,b+d\) to their perturbed graphs, equal to the identity near \(c\), and the bent metric of the actual repeated cell. Their pullbacks converge to the flat coefficients at every fixed smooth norm needed here. The core trial can be carried by the volume Piola transform if incompressibility is imposed. Transport the exterior *one-form* \(A\) by pullback so its exterior derivative gives the transformed field. A scalar gauge supported near \(a\) makes its straight interface trace equal to that of the required ideal trace. This is possible because their surface curls agree and no closed nonexact one-form belongs to this nontrivial character. On the perturbed surface, extend the remaining \(o(1)\) smooth tangential trace discrepancy to a one-form in a fixed collar of the plasma interface and cut it off strictly before \(b\). Its curl costs \(o(1)\) per cell in the quadratic form.

All terms of (1) on this corrected trial now differ by \(o(1)\) per normalized cell from the estimates above, or obey the corresponding upper bounds for the projected wall norms since both projections are contractions. There is no new exterior integral beyond \(c\). The fixed \(b-a>0\) is essential for making the collar corrections uniform as \(\epsilon\to0\). The static DC sheet has zero perturbation current. The artificial surface \(c\) is only the support boundary of the trial. Repeating it in the selected character gives a genuine negative value of \({\cal Q}_{80}\) on each sufficiently small-amplitude physical member. The geometric smallness threshold is existential.

## Existence of a weak exponentially growing mode in this model

The sign of a rate-dependent form alone would not supply a growing solution. A compactness argument gives one for each fixed device just considered. Work in its nontrivial complex cyclic character. In the vacuum take \(b_v=\operatorname{curl}A\) as energy variable, completing smooth admissible finite-energy pairs in the graph norm controlling \(\xi,\operatorname{div}\xi,G,b_v,\eta\) in the spaces below. The solenoidal vacuum field has a common normal trace through the wall. For the thin sheet its projected potential is recovered from that normal trace by the coexact inverse of surface curl. On the material layer it is the unique potential with curl \(b_v|_W\), zero divergence, zero normal potential on the two faces and vanishing harmonic component. The handle periods create no ambiguity: rotation by one cell acts trivially on the cohomology of the graph torus, the layer and the device exterior, hence the selected nontrivial character has zero harmonic component. The surface Hodge estimate and the volume Maxwell estimate make these bounded linear wall reconstruction maps on admissible \(b_v\). In particular the quadratic dissipation is weakly lower semicontinuous. The exterior can be unbounded because only weak \(L^2\) compactness of its magnetic fields will be used. [Maxwell trace spaces and surface Hodge decomposition](https://costabel.perso.math.cnrs.fr/publis/BuCo_Trace_JMAA.pdf) · [Div–curl reconstruction on smooth or Lipschitz domains](https://doi.org/10.1002/mma.7414)

On the compact plasma interface the vectors \(B_-,B_+\) span its tangent plane. Their straight determinant has magnitude \(B_i^2\sqrt s>0\), so the property persists on the chosen small perturbation. The two identities
\[
 n\cdot G=\operatorname{div}_S(\eta B_-),\qquad
 n\cdot b_v=\operatorname{div}_S(\eta B_+)
\]
hold distributionally by closure from the smooth trial class. A divergence-free \(L^2\) field has normal trace in \(H^{-1/2}\), bounded using an \(H^1\) extension of each test trace into the region or a fixed collar. Inverting the two smooth tangent directions in local coordinates controls \(d\eta\) in \(H^{-1/2}\) up to a zeroth-order term. Thus
\[
 \|\eta\|_{H^{1/2}}\le C_N\big(\|G\|_{L^2}+\|b_v\|_{L^2}+\|\eta\|_{L^2(S)}\big).
 \tag{2}
\]
This uses the elementary local Fourier characterization of \(H^{1/2}\) by a function and its derivatives in \(H^{-1/2}\). Constants here need only be finite on each particular device. [Noncollinearity and ellipticity in plasma–vacuum interfaces](https://doi.org/10.1088/0951-7715/27/1/105)

Let \(\lambda(\gamma)\) be the infimum of (1) subject to \(\|\eta\|_{L^2(S)}=1\) in this graph completion. For \(\gamma\ge1\) a bounded minimizing sequence has bounded mass, bulk magnetic and compression terms, exterior magnetic norm and wall cost, since its entire possibly negative surface term is bounded in magnitude by \(\|U\|_\infty\). By (2) its traces are precompact in \(L^2(S)\). A weakly convergent subsequence in the graph space therefore preserves the normalization, and the surface term converges. Weak lower semicontinuity of the positive terms gives a minimizer. These bounds are uniform on compact \(\gamma\)-intervals by comparison to a fixed trial. Evaluating neighboring forms on their minimizers proves that \(\lambda\) is continuous there. It is nondecreasing.

In fact \(\lambda(\gamma)\to+\infty\). Otherwise there would be normalized minimizers for \(\gamma_j\to\infty\) of bounded energy. They would have \(\xi_j\to0\) in \(L^2\), \(\operatorname{div}\xi_j\rightharpoonup0\) in \(L^2\) by distributional convergence (or zero exactly in the incompressible class), and consequently \(\xi_j\cdot n\rightharpoonup0\) by Green's identity. The compactness from (2) contradicts the unit \(L^2\) surface normalization. Thus the strict negative value at 80 yields a finite \(\gamma_*>80\) with \(\lambda(\gamma_*)=0\). The Euler–Lagrange multiplier for unit trace norm is the attained form value, by homogeneity. The minimizing pair therefore satisfies the polarized form of (1) equal to zero against every admissible test pair in the sector, and against other characters by orthogonality. Multiplication by \(e^{\gamma_*t}\) gives a nonzero weak growing mode of the stated linear passive model. Taking a nonzero real component gives physical real-valued data. This is an informal mathematical proof of a weak mode, without a nonlinear contact or disruption theorem.

For a predeclared initial growing eigenmode with RMS normal displacement \(1\,\mu{\rm m}\), consistent velocity and wall current, an RMS ceiling of \(0.10\ {\rm mm}\) is crossed by \(\log(100)/\gamma_*<0.05757\ {\rm s}\). Such a disturbance class and ceiling are incompatible with the charged-startup \(Q_{\rm abs}=10\) duration floor \(>5.94\ {\rm s}\) at the reference pressure. An initial state exactly at equilibrium has zero displacement, and this argument gives no lower projection of ambient noise onto this mode. Active circuits, rotation, a different operating field or wall, or a requirement posed on a different class of perturbations require a new comparison. [Gain theorem and assumptions](operating-gain.md)
