# Hidden angular transport on a curved torus and the shaped-wall test

| Field | Value |
| --- | --- |
| ID | N-439 |
| Kind | Exact curved kinetic–Maxwell example, angular reflection obstruction, and a material heat bound |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-256 for reaction acceptance, N-275 for the kinetic model, N-339 for the rigidity of the original wall and its magnetic marks, N-436 for the hot triton packet and straight-guide comparison, N-437 for the hot electron power |
| Requires | An axisymmetric Euclidean vessel and toroidal harmonic field for the positive example. The reflection test uses the original shaped material normal. The heat test uses the actual signed dipole and normal quadrupole of the energy-speed weighted electron trace. |
| Produces | A curved reacting solution whose full stress and Maxwell fields stay nominal while its gross tritium incidence changes on the entire real specular wall for the full 1.5 s. An affine momentum invariant cannot generate the same solution in the original shaped guide. An angular repair retaining the stated hot shell moments fails the operating heat cap by over 5 TW/m². |
| Status | The kinetic, geometric and harmonic reductions are manuscript proofs. Lean checks axial torque and reflection, the fourth angular moment and detector kernel bounds, the reflection projection and the heat inequality on the actual angular measure, including a finite-pulse contract exclusion. |
| Last updated | 11 December 2026 |

A curved harmonic field can carry a nonuniform, fully self-consistent angular perturbation throughout the pulse. On a solid torus of revolution the example below changes the **one-way tritium flux at every material point by more than \(5\times10^{14}\) m⁻²s⁻¹** while preserving every component of the pressure tensor and all fusion and Maxwell sources. Its orbit invariant fails on the original shaped guide and its reflection fails on an open patch of the shaped wall. Moreover, maintaining the original hot energy-shell electron moments while changing only higher angular harmonics leaves **more than \(5.33\times10^{12}\) W/m²** incident on the material, irrespective of its shape. [Lean results](../../PlasmaLean/Design/CurvedAngularTransport.lean)

## A curved, specular kinetic–Maxwell solution

Take any smooth bounded solid torus of revolution disjoint from the symmetry axis. In cylindrical coordinates let \(R_{\min}\le R\le R_{\max}\) and set \(B=C e_\phi/R\), \(E=0\). This Euclidean field is divergence free, curl free, and tangent to the actual material. Between material hits the relativistic Lorentz motion preserves \(r=|\boldsymbol p|\) and the **mechanical** axial angular momentum \(L_z=xp_y-yp_x=Rp_\phi\). Indeed the velocity is proportional to momentum, and the magnetic force has zero axial torque. At a stationary specular reflection \(\Delta L_z=-2(\boldsymbol p\cdot n)(x n_y-y n_x)=0\), because the material normal has zero azimuthal component. This is an exact Lorentz invariant for charged particles of either sign and any rigidity. [Canonical particle angular momentum in axisymmetric magnetic fields](https://arxiv.org/abs/2302.01166)

Let \(u=L_z/(R_{\min}r)\) and \(\lambda=R_{\min}/R\). On each momentum sphere write \(\mu=\boldsymbol p\cdot e_\phi/r=\lambda u\). Take a smooth even \(F\) compactly supported in \((-1,1)\) with \(\|F\|_\infty\le1\) and \(\int u^jF(u)\,du=0\) for \(j=0,1,2,3\). At every point and every nonzero momentum radius,
\[
 \int_{-1}^1\mu^jF(\mu/\lambda)\,d\mu=\lambda^{j+1}\int u^jF(u)\,du=0,\qquad 0\le j\le3 .
\]
The full solid-angle integrals against any velocity monomial of total degree at most three vanish. To see this, average first around \(e_\phi\). The surviving factors are linear combinations of \(\mu^j(1-\mu^2)^k\) with \(j+2k\le3\). This is a pitch distribution with spherical degrees beginning at four. Its axis follows a curved field; its gyrophase order about that axis is zero. The straight N-436 construction used different azimuthal harmonics. [Straight-guide comparison](shaped-wall-prepared-hot-pulse.md)

Use the original, homogeneous, radial 15 keV nominal reacting burn with unit common BGK rate. Add to its tritons
\[
 \delta f_T(t,x,\boldsymbol p)
   =\tfrac12 e^{-t} n_0M_{T,15}(r)\,\psi(r) F(u),
\]
where \(0\le\psi\le1\) is smooth and supported in \(210<K_T<250\) keV, equal to one for \(225\le K_T\le240\) keV. This entire support is above the true individual \(p^2/(2m_T)=200\) keV incident cutoff. The exact specular free flow preserves the two arguments. The count, energy, momentum, current, scalar pressure and every tensor component determining the quadratic mechanical stress remain exactly nominal at each \(x,t\). The actual target and gain are unchanged, and the BGK loss is \(-\delta f_T\). Neither accepted parent gain/loss nor any daughter source is affected. The nominal triton law on this unreactive support retains at least \(e^{-t}n_0M_{T,15}\), so the perturbed distribution stays positive. The other species and electron occupation remain nominal. Thus \(E=0,\ B=C e_\phi/R\) and the perturbed particles solve the Maxwell, kinetic and specular equations throughout the gate. The absorbed-wall and performance constraints are additional measurements. [Conservative dynamics and reaction law](shaped-wall-causal-burn.md) · [Hot reference and tail estimate](shaped-wall-prepared-hot-pulse.md)

## The signal reaches the whole material for the entire gate

Choose \(d=1/3\) and a smooth even bump \(0\le b\le1\) supported in \([-1/12,1/12]\), with \(\int b\ge1/12\). Use
\[
 F(u)=-\tfrac16[b(u+2d)-4b(u+d)+6b(u)-4b(u-d)+b(u-2d)] .
\]
The five supports are disjoint and lie in \([-3/4,3/4]\). Pairing with a polynomial gives its translated fourth finite difference, so the first four moments vanish and \(\int u^4F=-4d^4\int b\).

At any poloidal material normal, the normalized azimuthal average of \((\omega\cdot n)_+\) around \(e_\phi\) equals \(\sqrt{1-\mu^2}/\pi\); the remaining pitch probability is \(d\mu/2\). Let \(k_\lambda(u)=\sqrt{1-\lambda^2u^2}\). Its fourth derivative on the needed interval is
\[
 k_\lambda^{(4)}(u)=-3\lambda^4
 \frac{1+4\lambda^2u^2}{(1-\lambda^2u^2)^{7/2}}\le-3\lambda^4 .
\]
Each fourth difference of \(k_\lambda\) centered on the support of \(b\) integrates this derivative over four successive intervals of length \(d\), by applying the fundamental theorem of calculus four times. It only evaluates \(k_\lambda\) inside \([-3/4,3/4]\). Moving the translations from \(b\) to \(k_\lambda\) therefore gives
\[
 \int F k_\lambda \ge \lambda^4d^4\int b/2\ge \lambda^4/1944 .
\]
The one-way incidence change is positive at every longitude, position along the material meridian, and time. For \(R_{\min}/R_{\max}\ge0.99\) it obeys
\[
 \delta I_+(t,x)\ge \frac{e^{-t}n_0}{2}\,
       \mathbb E_{T,15}[\psi |v_T|]\,\frac{\lambda^5}{2\pi\,1944}
       >5\times10^{14}\ {\rm m^{-2}s^{-1}}\qquad (0\le t\le1.5).
\]
Here the probability of \(225\le K_T\le240\) keV exceeds \(3.8\times10^{-7}\), the speed there exceeds \(3.2\times10^6\) m/s, \(n_0=5\times10^{19}\) m⁻³, and \(e^{-1.5}>0.22\). The gate integral at each material point therefore exceeds \(7.5\times10^{14}\) tritons/m². In energy units the contribution of just that subinterval of the packet exceeds 18 W/m²; the other radial subintervals give nonnegative increments by the same angular inequality. Reversing the sign of the perturbation reverses all these differences. Specularity leaves the signed net flux zero. [Thermal tail and units](shaped-wall-prepared-hot-pulse.md)

## What fails on the original shaped wall and in its interior

Put the same canonical angular law on the original toroidal wall using its central axis and \(R_{\min}\). At a patch write \(e=e_\phi\), \(\alpha=e\cdot n\), \(e'=e-2\alpha n\), \(t=e\cdot e'=1-2\alpha^2\). A bounce compares \(F_e(\omega)=F(e\cdot\omega/\lambda)\) with \(F_{e'}\). The fourth Legendre component already detects the discrepancy. With normalized spherical measure and \(P_4(x)=(35x^4-30x^2+3)/8\),
\[
 a_4=\int F_e(\omega)P_4(e\cdot\omega)d\omega
       =-\tfrac{35}{4}\lambda^5 d^4\int b .
\]
It obeys \(|a_4|>0.0085\) for \(\lambda\ge0.99\). Azimuthal averaging at pitch \(\eta\) about \(e\) sends \(P_4(e'\cdot\omega)\) to \(P_4(t)P_4(\eta)\). Direct expansion uses the circular cosine moments \(1/2,3/8\). Also \(\int P_4^2=1/9\). Test \(F_e-F_{e'}\) with \(P_4(e\cdot\omega)-P_4(e'\cdot\omega)\) and use Cauchy–Schwarz to obtain
\[
 \|F_e-F_{e'}\|_{L^2(S^2)}\ge3|a_4|\sqrt{2[1-P_4(t)]}
 \ \ge 0.05|\alpha|\sqrt{1-\alpha^2}.
\]
The last bound uses \(1-P_4(t)=5(1-t^2)(1+7t^2)/8\). The physical triton density mismatch scales by the same nonzero radial factor as \(\delta f_T\). Even the distance to the closest specular angular trace is at least half the displayed value, since reflection acts isometrically. There is a corresponding mismatch in the true crossing measure: if the displayed norm is at least \(m>0\), remove \(|\omega\cdot n|<m^2/8\). This removes at most \(m^2/2\) from the squared norm since \(|F_e-F_{e'}|\le2\). Reflection exchanges the two hemispheres, so \(\int_{\omega\cdot n>0}|\omega\cdot n|\,|F_e-F_{e'}|^2\,d\omega\ge m^4/32\). [Spherical harmonic addition theorem](https://dlmf.nist.gov/14.30#E9)

The actual weak shaped wall has \(R_{\min}/R_{\max}>0.99\). Nonaxisymmetry gives a patch with \(e_\phi\cdot n\ne0\), and its radial-graph description supplies a nonzero poloidal component of \(n\). Thus exact specularity fails on an open patch for this preparation, without waiting for the later orbit to deviate. The lower bound is in terms of the measured local slope and tends to zero as shaping vanishes. Other incident spectra can use different reflected extensions. [Actual wall symmetry](shaped-wall-conformal-current.md)

There is also an interior obstruction for this class of invariant constructions. At a fixed nonzero momentum radius consider a putative static argument \(U(x)\cdot\omega+b(x,r)\) inside a smooth nonconstant profile, where the profile has nonzero derivative on an accessible open set of directions at each spatial point. Remove any common temporal survival factor. If the resulting profile is transported unchanged on an open region by the actual time-independent field with \(E=0\), division by the nonzero particle speed gives
\[
 \omega^T\nabla U\,\omega+
 \big[\nabla_x b+(q/r)B\times U\big]\cdot\omega=0 .
\]
A polynomial restricted to the sphere that vanishes on a nonempty open set vanishes everywhere. Its even and odd parts give \(\mathrm{sym}\nabla U=0\) and \(r\nabla_x b=-qB\times U\), respectively. Thus \(U\) is an ambient Euclidean Killing field \(a+c\times x\). Taking curl and using \(\mathrm{div}B=\mathrm{div}U=0\) yields \([U,B]=0\). The initial guide is real analytic on the connected gas, so the affine extension of \(U\) commutes with it throughout the interior. Its short-time Euclidean motion maps an original compact irrational marked torus to nearby invariant graphs with the same winding. N-339's local twist uniqueness forces tangency to that mark. In the sufficiently weak original family, its ambient tangent conformal algebra vanishes, hence \(U=0\). This excludes even **local** nonconstant affine-in-momentum invariant labels of the stated type on that guide. It uses the exact marked-torus shear and four-plane test for the original guide. Arbitrary nonlinear invariants or time-dependent transport of changing angular shapes would require different evidence. [Marked-surface rigidity and twist uniqueness](shaped-wall-conformal-current.md) · [Additional angular rigidity](shaped-wall-odd-angular-rigidity.md)

## Heat budget for any material trace preserving the hot angular moments

There is a shape-independent test for the proposed use of order-four angular freedom at the wall. At each electron momentum radius let \(u=\omega\cdot n\) and take the actual nonnegative angular measure of mass \(M\). If it preserves the radial hot inventory at that radius, zero dipole, and the isotropic normal second moment, then \(\int u=0,\ \int u^2=M/3\). Pointwise \(u^2+u\le2(u)_+\), hence \(\int (u)_+\ge M/6\). The isotropic value is \(M/4\). The factor **\(2/3\)** is sharp with just the stated angular moments, even when the full tensor is fixed: put equal probability at the six signed coordinate axes in an orthonormal frame containing \(n\). Smooth angular approximations converge to that value with exact second-tensor symmetry. Multiplying by \(K|v|\) and integrating over physical momentum radius, material area and time proves the same power comparison. The argument also works directly with the total \(K|v|\)-weighted moments, so shellwise matching is sufficient.

For the nominal or N-437 hot reference the electron isotropic power exceeds \(8.00\times10^{12}\) W/m² at every readout. Therefore even a spatially varying angular trace preserving those moments gives **more than \(5.33\times10^{12}\) W/m²** on the qualifying part of the shaped material. If it covers the whole wall for the full 1.5 s the cumulative heat exceeds \(7.99\times10^{12}\) J/m², against the \(900\) J/m² budget. With nonnegative remaining incidence its allowable fraction of total wall area times gate duration is less than \(1.13\times10^{-10}\). For an imperfect trace, add half the positive deficit of its integrated \(K|v|(u^2+u)\) moment relative to the reference to the actual gross heat. Their sum still exceeds the same lower bound. A small geometrically induced admixture of low angular moments must close that quantified deficit to change the verdict. A change preserving only the unweighted integrated pressure tensor can alter the energy-resolved moments and needs its own test. [Hot electron power](shaped-wall-hot-core-thermometry.md) · [Earlier material normal-stress budget](shaped-wall-angular-budget.md) · [Native operating exclusion](../../PlasmaLean/Design/CurvedAngularTransport.lean)

A pure fourth *gyrophase* modulation of the N-436 form gives an even tighter estimate when the local field is tangent to the material. At fixed radius and pitch its normalized cosine amplitude is at most one by positivity. Integrating the one-way normal speed over gyrophase gives a relative change in magnitude of at most \(1/15\), by \(\int_{-\pi/2}^{\pi/2}\cos\phi\cos4\phi=-2/15\) and \(\int_{-\pi/2}^{\pi/2}\cos\phi=2\). Rotating the phase only multiplies the change by a cosine. Thus at least \(14/15\) of the radial baseline power still arrives for a pure fourth modulation at the trace. This and the \(2/3\) result apply without assuming axial angular-momentum inheritance from an interior. A shield that genuinely changes the plasma reaching the material or its energy-resolved second angular moments is a different candidate. [Exact fourth-mode integral](../../PlasmaLean/Design/PreparedHotPulse.lean)
