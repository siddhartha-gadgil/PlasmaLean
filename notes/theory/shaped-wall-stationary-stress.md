# A stationary anisotropic stress on the original shaped wall

| Field | Value |
|---|---|
| ID | N-349 |
| Kind | Exact stationary momentum-tensor construction on the original vessel and a limit on virial exclusions |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 physical wall and fixed harmonic guide, N-231 exact dihedral symmetries, N-339 conformal fields, N-345 vertical kinetic impulse obstruction |
| Dependency requirement | Sufficiently weak positive shaping in the original N-220 family. Choose the target positive wall stresses, their tolerances and the radial profile before shrinking the shaping amplitude. |
| Produces | A smooth positive tensor of constant trace and zero divergence, with purely normal material traction, arbitrarily close to a prescribed positive biaxial wall tensor on the entire shaped vessel |
| Status | Complete mathematical proof using the conformal Korn inequality and standard elliptic boundary estimates. Lean checks the reference profiles, core and wall bounds, elliptic symbol, kernel reductions, coercivity perturbation and central-circle virial. |
| Lean evidence | In `PlasmaLean.Design.ShapedWallStationaryStress`, `radial_stress_balance`, `wall_parameters` and `positive_stress` verify the limiting tensor. `conformal_symbol`, `axial_periodicity` and `perturbation_coercivity` check the local symbol and algebraic steps in continuation. `circle_lever` integrates the stated central-circle chain rule. |
| Last updated | 11 December 2026 |

The stationary momentum equation on the **actual original shaped vessel** allows the normal wall stress to be arbitrarily small compared with its scalar third trace. The missing stress can point along the long direction in the core and in both tangent directions near the material. The tensor constructed below is smooth, positive definite and divergence-free; the wall exerts a purely normal force. Its vertical core pressure can be far below the directional floor that gives the N-345 obstruction. This establishes the limit of an exclusion based on those momentum equations and traction alone. A kinetic solution also has to realize the tensor with species distributions solving their transport equations. [Vertical momentum obstruction](shaped-wall-kinetic-wall-impulse.md)

### Prescribed stresses in a straight periodic cell

Fix a constant scalar pressure \(p>0\) and wall stresses \(0<n<t\), \(3p-n-t>0\), in pascals. Here \(n\) is normal, \(t\) is tangent along the meridian and the remaining eigenvalue is tangent along the periodic axial direction. In the limiting cylinder \(D^2\times(\mathbb R/2\pi\mathbb Z)\), write \(r\in[0,1]\) for dimensionless radius. Take an integer \(k\ge1\) with \(2k>(t-n)/n\), and set
\[
 d=\frac{t-n}{2k},\quad c=n-d>0,\qquad
 P_r=c+d r^{2k},\quad P_\theta=c+(2k+1)d r^{2k},\quad P_s=3p-P_r-P_\theta.
\]
The diagonal tensor \(\Pi_0\) in the orthonormal cylindrical basis has these three eigenvalues. Its axial value is smallest at the wall and its transverse values are smallest at the axis, so it is strictly positive everywhere. Its trace is exactly \(3p\). Radial equilibrium is the identity \((rP_r)'=P_\theta\). The axial and angular divergence components vanish. At \(r=1\) the tensor has exactly the stated three stresses. If \(t=n\), the constant transversely isotropic tensor gives the corresponding case.

Axis regularity follows in Cartesian coordinates \(x=(x_1,x_2)\). The transverse block is \(P_r I_2+2kd\,|x|^{2k-2}(Jx)\otimes(Jx)\), \(Jx=(-x_2,x_1)\). All components are polynomials. On \(r\le0.60\) the meridional stress is at most \(c+(2k+1)d(0.60)^{2k}\), which approaches \(n\) as \(k\) increases. Thus prescribing a large meridional stress at the wall imposes little transverse stress in the hot core if the transition can be thin.

For example, take \(p=480652.9902\) Pa, \(n=0.01\) Pa, \(t=240000\) Pa and \(2k=48000000\). Then \(c>0.005\) Pa and throughout \(r\le0.60\) both transverse stresses are below \(0.011\) Pa. Indeed \(P_\theta<0.01+240000(0.60)^{40}<0.011\) Pa, since \((2k+1)d=t-c<t\). This is an exact smooth example; its boundary layer and subsequent small-shaping threshold can be extreme.

### Uniform correction on the curved and shaped vessel

Work on one full-period cell of the original device in co-rotating coordinates, with \(\ell\) as length unit. Its physical Euclidean metric before flattening is
\[
  dr^2+r^2d\theta^2+(1+r\cos\theta/N)^2ds^2,\qquad s\bmod 2\pi .
\]
The physical cell identification is an isometry, so an invariant tensor on this quotient lifts to all \(N\) cells. Flatten the wall \(r=w_\epsilon(\theta,s)\) by a smooth radial cutoff equal to one near the wall and zero on a neighborhood of the axis and \(r\le0.60\). For example, send \(r\) to \(r+\chi(r)(w_\epsilon-1)\). This is a diffeomorphism for weak shaping. On the resulting fixed compact cell the pulled-back metric \(g_\epsilon\) tends to the flat product metric \(g_0\) in every fixed derivative norm by the finite wall packet and \(N\to\infty\). The half-turn \(\mathscr R:(x_1,x_2,s)\mapsto(x_1,-x_2,-s)\) is an exact isometry throughout this family. The orientation of the harmonic field changes under this half-turn, which has no effect on the equilibrium momentum equations with zero particle force. [Original metric and cell construction](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Wall half-turn in physical coordinates](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md)

Regard \(\Pi_0\) as a fixed covariant tensor on the reference cell and first make its trace exact under \(g=g_\epsilon\):
\[
 T=\Pi_0+\tfrac13(3p-{\rm tr}_g\Pi_0)g .
\]
It is smooth and half-turn invariant. Its divergence and the tangential part of \(T(\nu,\cdot)\) on the wall tend to zero smoothly for fixed \(k\), where \(\nu\) is the \(g\)-unit outward normal. Seek \(\Pi=T+K_g u\), with
\[
 K_g u=\tfrac12\mathcal L_u g-\tfrac13({\rm div}_g u)g .
\]
This correction preserves the trace exactly. Solve
\[
 {\rm div}_g K_g u=-{\rm div}_g T,\qquad
 u\in T\partial\Omega,\qquad (K_g u)(\nu,\cdot)_{\rm tan}=-T(\nu,\cdot)_{\rm tan}.
\]
The normal component of the displacement is prescribed. The normal traction is free and will be close to the chosen \(n\). Prescribing it exactly in addition would be a different boundary problem.

For the variational problem take \(H^1\) vector fields tangent to the boundary and invariant under \(\mathscr R\). Tangency is intrinsic to the fixed boundary, so this is the same closed space for every pulled-back metric. The symmetric form is \(\int\langle K_g u,K_g v\rangle_g\,dV_g\). Its right side is \(-\int\langle T,K_g v\rangle_g\,dV_g\). Since \({\rm tr}_g T=3p\) is constant and \(v\) is tangent, the subtracted divergence term integrates to zero. Integration by parts bounds the right side by a constant times \(\|v\|_{H^1}\) times the sum of the \(L^2\) norm of \({\rm div}_gT\) and the boundary \(L^2\) norm of its tangential traction. Both latter norms tend to zero.

The kernel in this space at the round limit is zero. On lifting to \(D^2\times\mathbb R\), a flat conformal Killing field has the Euclidean polynomial form \(A+\Omega x+\lambda x+2(C\cdot x)x-|x|^2 C\), with \(\Omega\) skew. Each component is periodic in the third coordinate, hence independent of it. The quadratic coefficient in that coordinate is \(2(C\cdot e_s)e_s-C\), forcing \(C=0\). The linear coefficient then gives \(\Omega e_s=0,\lambda=0\). Tangency to the circular boundary eliminates the two transverse translations. The surviving axial translation and axial rotation both change sign under \(\mathscr R\), which eliminates both. [Conformal Killing polynomial and uniqueness](shaped-wall-conformal-current.md)

The conformal Korn inequality bounds \(\|v\|_{H^1}\) by \(C(\|K_{g_0}v\|_{L^2}+\|v\|_{L^2})\). It applies on the bounded Lipschitz cylinder cut open at a period; the periodic test fields are a subspace. Compactness of \(H^1\hookrightarrow L^2\) and the zero-kernel calculation remove the \(L^2\) term on the invariant tangent space. Indeed a sequence of unit \(H^1\) norm with strain tending to zero has a strongly convergent \(L^2\) subsequence, and the Korn inequality applied to differences gives strong \(H^1\) convergence to a forbidden kernel vector. Metric convergence gives \(K_g-K_{g_0}\to0\) as an operator \(H^1\to L^2\), with uniformly equivalent norms. Consequently the same coercivity estimate holds uniformly for all sufficiently weak shapes. Lax–Milgram supplies \(u\) with \(\|u\|_{H^1}\to0\). The weak equation also holds for every tangent test field without the symmetry restriction: averaging a test over the half-turn preserves both sides when evaluated on the invariant data and solution. This establishes the full momentum equation and tangential boundary condition. [Dain's trace-free Korn inequality](https://arxiv.org/abs/gr-qc/0505022)

To control the stress at the wall one needs more than this energy estimate. The frozen principal symbol of \(-{\rm div}\,K\) has quadratic form \(|\xi|^2|v|^2/2+(\xi\cdot v)^2/6\). In orthonormal boundary coordinates the homogeneous principal boundary conditions are \(u_\nu=0,\ \partial_\nu u_{\rm tan}=0\); the tangential derivative of the zero normal trace vanishes. They complement the interior symbol: for a nonzero tangential Fourier frequency, integrate the half-space equation for a decaying solution against its conjugate. The boundary term is zero and \(\int |K u|^2=0\) over one tangential period and the normal half-line (per unit length in the other tangent direction). A field with \(Ku=0\) is a conformal polynomial and cannot be such a decaying nonzero-frequency mode. Standard elliptic boundary estimates then bound, for example,
\[
 \|u\|_{H^3}\le C\big(
 \|{\rm div}_g T\|_{H^1}
 +\|T(\nu,\cdot)_{\rm tan}\|_{H^{3/2}(\partial\Omega)}
 +\|u\|_{L^2}\big).
\]
Here the normal boundary datum is identically zero. The estimates are uniform in the fixed charts under smooth coefficient convergence and uniform ellipticity and complementing condition. The right side tends to zero. The three-dimensional Sobolev embedding now gives \(\|K_g u\|_{C^0}\to0\), up to the physical wall. Higher regularity follows likewise for smooth data. [Agmon, Douglis and Nirenberg, boundary estimates for elliptic systems](https://doi.org/10.1002/cpa.3160170104)

### Which constraints the tensor meets

For any fixed tolerance, take positive shaping sufficiently weak after the cylindrical data have been fixed. The lifted tensor on the actual vessel has exactly constant third trace \(p\), exactly zero divergence and exactly zero tangential traction on the specular wall. Positivity is uniform by the strictly positive eigenvalue minimum of the chosen cylindrical profile and uniform convergence. In any physical boundary frame tending to the cylindrical outward normal, meridian and axis under pullback, its wall matrix is uniformly within the tolerance of \({\rm diag}(n,t,3p-n-t)\). Its normal stress stays strictly positive and near \(n\). With the numerical example and sufficiently weak shaping, the vertical stress on \(r\le0.60\ell\) stays below \(0.02\) Pa. Its angular average is therefore orders of magnitude below the vertical fraction required by N-345. The permitted shaping threshold depends on the data and tolerance. It supplies no explicit upper bound on the device length.

There is a geometric reason that testing the force law in additional directions cannot replace that missing stress. Along the physical central circle of radius \(R=N\ell\), any single-valued test field \(X\) satisfies
\[
 \frac d{d\phi}(X\cdot e_\phi)
    =R\,e_\phi\cdot({\rm sym}\nabla X)e_\phi-X\cdot e_R .
\]
Periodicity gives \(\langle e_\phi\cdot({\rm sym}\nabla X)e_\phi\rangle=\langle X\cdot e_R\rangle/R\). A test bounded by a fixed multiple of the minor scale can therefore have only \(O(1/N)\) mean positive toroidal drive on this circle if its toroidal quadratic form is nonnegative. With the actual constructed tensor, every smooth test obeys the exact integrated momentum identity regardless of its size. The frozen harmonic field and constant scalar pressure are simultaneously compatible with scalar C4. Choosing zero particle momentum density and zero charge current at the moment-equation level also gives zero electromagnetic body force and equal endpoint momentum moments for any duration.

The wall tensor condition is necessary for a specular distribution. It does not fix wall density, electron occupation, temperature, or one-way particle power. If independently attainable specular traces with these additional readouts cover a relatively open neighborhood of the target stress matrices at fixed trace in the normal-eigenvector class, the uniform boundary approximation places this tensor in that neighborhood. For a variable admissible neighborhood along the wall, a common positive tolerance is required. Strict inequalities on a single trace alone do not prove openness of its stress image. A global realization still requires compatible positive species distributions, local neutrality, the actual kinetic transport or collision laws, and the reacting pulse history. [Measured trace and momentum assumptions](shaped-wall-kinetic-wall-impulse.md) · [Lean statements and hypotheses](../../PlasmaLean/Design/ShapedWallStationaryStress.lean)
