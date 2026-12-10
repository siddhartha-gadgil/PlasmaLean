# A tilted pressure sheet at a fixed 5 T guide and 480.65 kPa

| Field | Value |
| --- | --- |
| ID | N-318 |
| Kind | Construction of a nonaxisymmetric free-boundary ideal equilibrium at prescribed guide and pressure |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220, N-236, N-238, N-285, N-308, N-314 |
| Dependency requirement | An N-220 member with sufficiently weak nonzero shaping, an adjustable vacuum-side current, supported internal windings, and a rigid perfectly conducting liner at a selectable positive standoff |
| Produces | Exact plasma/vacuum pressure balance, preserved inner markings, and nonnegative ideal perturbation energy at a prescribed 5 T normalization and 480652.9902 Pa core pressure |
| Status | Manuscript invariant-circle, analytic continuation and thin-liner proof. Lean checks the two distinct twists, exact cylinder prescription, open compression margin and numerical bounds. |
| Last updated | 11 December 2026 |

A **fixed 5 T reference guide and 480652.9902 Pa core pressure** are compatible with both original transform targets and nonnegative ideal perturbation energy in the supported close-liner model. The interface can be exactly the original outer marked torus, whose transform is then evaluated on the plasma side. Alternatively, a third magnetic surface just outside the original pair carries the pressure sheet. The magnetic field then agrees with the guide on an open neighborhood of both original tori, so the two-surface C1 predicate holds literally for the piecewise physical field. The pressure is fixed *before* making the vessel weakly nonaxisymmetric. No amplification of the guide or continuation in pressure is needed.

The limit outer trace has magnitude 5.11938 T. Each sufficiently weak member can be chosen with plasma and adjacent vacuum fields below 5.12 T up to and including the close liner. This ceiling concerns that cavity. Supported winding currents and their fields require an independent external budget. The inner guide is fixed by its original longitudinal period. The statement applies to every sufficiently weak member of the N-220 family, with no numerical admissible shaping threshold or predetermined clearance. [Original packet and two markings](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Earlier small-pressure result](shaped-wall-tilted-sheet.md) · [Free guide-strength comparison](shaped-wall-marked-pressure-scaling.md)

## Solve the surface equation at the actual pressure

Express length in units of \(\ell\) and field in tesla. One repetition of the vessel has axial coordinate \(s\) of period \(2\pi\), while the full torus contains \(N\) repeats. On the chosen original torus use the physical polar angle \(\theta\) and \(s\), both modulo \(2\pi\) on the quotient. The full-return KAM circle tends in any preselected finite derivative norm to its circular limit. One cell preserves that circle as a set, and the suspended surface is a periodic polar graph. Thus its Euclidean induced metric \(g_\epsilon\) tends on this fixed quotient to \(A^2d\theta^2+ds^2\), where \(33/64<A<17/32\). The filled harmonic guide tends there to \(B_0e_s\), \(B_0=5\). Each individual marked torus is analytic by invariant-circle regularity for the analytic full return. Only real finite-order convergence is needed uniformly as \(\epsilon\) varies. [N-220 full-return and cell estimates](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Marked-graph regularity and roof](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

The exterior field covector \(\beta\) on the interface must be closed and solve

\[
 |\beta|_{g_\epsilon^{-1}}^2=|H_\epsilon|^2+2\mu_0P .
\]

Use canonical momenta \(I,J\) conjugate to \(\theta,s\), respectively. At the **prescribed** energy solve this equation by the positive quadratic root \(J=U_\epsilon(\theta,s,I)\), selecting the branch on which the characteristic has increasing \(s\). The derivative of the energy with respect to \(J\) at the round model is the strictly positive axial component. The implicit root is analytic for each geometry and converges on a fixed real action interval in every required finite norm to \(\sqrt{S^2-I^2/A^2}\), \(S^2=B_0^2+2\mu_0P\). With \(s\) as time, the reduced Hamiltonian is \(-U_\epsilon\). Its period map is exact symplectic in \(dI\wedge d\theta\). The limiting angular velocity and its action derivative are

\[
 \frac{I}{A^2\sqrt{S^2-I^2/A^2}},\qquad
 \frac{S^2}{A^2(S^2-I^2/A^2)^{3/2}}>0 .
\]

Choose the **one-cell** exterior frequency \(\rho=\sqrt2/8\) in turns per cell. On the round cylinder the axial and meridional field components \(z,v\) satisfy

\[
 z=\frac{S}{\sqrt{1+A^2\rho^2}},\qquad v=A\rho z,\qquad I_*=A v .
\]

The circle \(I=I_*\) has a fixed nonzero torsion and a fixed Diophantine rotation independent of the number of repetitions. Choose a small real action interval about \(I_*\) with positive longitudinal velocity. The finite-smooth a posteriori invariant-circle theorem yields an invariant curve of exactly the chosen rotation, with its conjugating embedding as close to the constant-action embedding in any required finite derivative norm as desired. The local map need only be defined on a neighborhood of the chosen circle, or can be extended across a narrower action interval using its local exact generating function. Start with enough real derivatives that the conjugacy is smoother than the analytic-bootstrap threshold \(4\sigma+3\) for a fixed admissible Diophantine exponent, for example \(\sigma=2\). The nonzero averaged twist persists. The analytic regularity theorem for an individual analytic exact symplectic map now gives an **analytic** conjugacy for that same curve. This application needs no common analytic strip or uniform complex estimate over the family. [González-Enríquez and de la Llave, differentiable KAM and analytic bootstrap](https://doi.org/10.1016/j.jde.2008.05.009) · [Authors' analytic bootstrap theorem](https://www.maia.ub.es/dsg/2007/0704gonzalez.pdf#page=29)

Suspend the analytic curve in the exact energy shell and lift \(J\) by \(U_\epsilon\). Its projection to \((\theta,s)\) is a diffeomorphism because, on one fixed cell, it tends in \(C^1\) to the straight helical graph parametrization. The two-dimensional suspension is Lagrangian. One of its tangent directions is the Hamiltonian vector field, whose symplectic pairing with every tangent vanishes by constancy of the Hamiltonian. Thus \(\beta=I\,d\theta+J\,ds\) is closed and solves the pointwise pressure equation exactly. The one-cell solution repeats to the whole device. The physical full-turn exterior rotation is \(N\rho\). The inner marked rotations remain \(\sqrt2/8,\sqrt2/2\) per full device. The exterior rotation serves a different contract. Its lifted flow is still irrational for every finite integer \(N\). [Pressure-jump Hamiltonian of McGann, Hudson, Dewar and von Nessi](https://arxiv.org/abs/1002.3499)

## The vacuum gap and the free-boundary ideal energy

Continue \(\beta\) to a harmonic vacuum in an open collar using analytic local scalar primitives as Dirichlet data and zero normal derivative. The scalar Laplace Cauchy problem is noncharacteristic. On overlaps the analytic potentials differ by constants, so the fields glue, preserve cell symmetry and give a positive collar at each fixed device. The flow on the interface has the chosen analytic section conjugacy. The physical return time, if needed for uniform-time angles, is a positive analytic function of the initial angle. Its zero-mean part is a rotation coboundary, with the analytic solution on a narrower strip obtained by Fourier division by \(e^{2\pi i k\rho}-1\).

The outer boundary of the vacuum gap must be magnetic. There is an **independent normal twist** for the harmonic continuation. In the round limit the Cauchy solution is

\[
 V_0=z e_s+(Av/r)e_\theta,\qquad
 \frac{d\theta}{ds}=\frac{Av}{z r^2},\qquad
 \left.\partial_r(2\pi\,d\theta/ds)\right|_{r=A}
    =-\frac{4\pi v}{A^2z}\ne0.
\]

Only the first transverse jet at the interface enters the linearized return map. For a tangent curl-free, divergence-free field, in an orthonormal normal frame one has \(\langle\nabla_nV,e_i\rangle=\langle\nabla_{e_i}V,n\rangle\) and \(\langle\nabla_nV,n\rangle=-\operatorname{div}_\Sigma V\). Thus the first physical derivatives there converge from the surface trace and embedding alone. The one-cell variational ODE, the invariant-curve conjugacy and the section flux density all converge in the finite norms needed for its averaged torsion. In the round flux action \(z(r^2-A^2)/2\) the displayed limiting shear is divided by \(zA>0\). The physical shear stays nonzero. Flux preservation gives an area-preserving return map in an individual collar. It is exact in an annular chart because the primitive difference is closed and its period vanishes on the invariant central circle. The local twist theorem gives arbitrarily close enclosing invariant curves on the exterior side. Equivalently one can use the divergence-free accumulation theorem with zero flux through parallel tori. Suspending one gives a rigid magnetic liner at positive standoff in the actual device. No convergence of the harmonic Cauchy extensions on a collar of uniform width is required. [Enciso, Luque and Peralta-Salas, local twist and accumulation](https://arxiv.org/pdf/2104.08149#page=25)

Let \(S_\epsilon,U_\epsilon^{\rm vol}\) denote full surface area and core volume in physical units, and let \(m_\epsilon\) denote the exterior flow's positive invariant density relative to physical area, normalized to mean one. It exists and tends uniformly to one on the physical cell. Indeed the conjugated section angle carries invariant Lebesgue measure, and its suspension uses the true flow time \(ds/V^s\). In those parameters the measure and physical area converge to constant multiples of \(du\,ds\). Normalizing removes their ratio. The repeated cell density lifts to the \(N\)-fold cover and is its unique normalized invariant density by irrationality of \(N\rho\). This avoids any uniform Diophantine estimate in \(N\).

With outward normal and \({\rm II}_n(X,Y)=\langle\nabla_XY,n\rangle\), the signed stress derivative is \(\mu_0 Q={\rm II}_n(V,V)-{\rm II}_n(H,H)\). Its round limit is \(-v^2/(A\ell)\); the axial core field has zero normal curvature. The compression, surface, and possible frozen-cut terms are those of N-238. In particular its sufficient strict condition follows from

\[
 \gamma P\,\frac{S_\epsilon}{U_\epsilon^{\rm vol}}
  >\|Q_-\|_\infty\ \frac{1}{S_\epsilon}\int_\Sigma m_\epsilon^2\,dA .
\]

The left and right sides tend to \(2\gamma P/(A\ell)\) and \(v^2/(\mu_0A\ell)\), respectively. At \(\gamma=5/3,\ P=480652.9902\) Pa and \(1.256\times10^{-6}\le\mu_0\le1.257\times10^{-6}\) SI, the exact formulas give

| Cylinder limit | Outward bounds |
| --- | --- |
| Exterior trace strength \(S\) | 5.119 to 5.120 T |
| Meridional component \(v\) | 0.46 to 0.48 T |
| Compression margin \(2\mu_0\gamma P-v^2\) | Greater than \(1.77\,{\rm T}^2\) |
| Net toroidal sheet current divided by \(\ell\), \(2\pi A v/\mu_0\) | 1.18 to 1.29 MA/m |

The strictly positive margin persists for every sufficiently weakly shaped member. The core and vacuum directions are uniformly nonparallel because they approach \(5e_s\) and \(ze_s+ve_\theta\) with \(v>0\). N-238's thin-liner compactness argument therefore controls *all* full-device variations, including those breaking cell symmetry. This yields nonnegative ideal energy with a strict interface displacement gap for each fixed equilibrium and sufficiently close liner. The inner core has no bulk Ampère current. At \(\ell=4\) m, the vacuum-side loop measures about 4.8–5.1 MA, with strong cancellation by separate supported currents if the outer drive is restored. Neutral relabelings in the ideal bulk remain admissible. [N-238 full-device energy proof](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-stability.md) · [Bernstein et al., ideal MHD energy principle](https://www.hao.ucar.edu/people/phil-judge/Book/preparations/bernstein58.pdf)

The current and compression inequalities are strict, so small finite-geometry errors preserve the rounded ranges. At any prescribed finite \(P>0\), one can instead choose a smaller fixed positive quadratic-irrational cell rotation giving \(v^2<2\gamma\mu_0P\), followed by sufficiently weak shaping and a state-dependent close liner. This generalization requires enough allowed exterior field to reach \(\sqrt{B_0^2+2\mu_0P}\). It permits an adjustable nonzero circulating current. A 5.05 T common trace cap fails at nominal pressure and near-5 T inner field. [Sharp trace lower bound](shaped-wall-marked-pressure-scaling.md)

## Which magnetic marks and operating conditions are simultaneous?

* **Free sheet exactly on the original outer mark.** Both interior field lines and original rotations survive, with the outer rotation interpreted by the smooth plasma-side continuation. The piecewise magnetic field jumps on that outer torus. The inner mark is an embedded zero-current torus of the physical field with its full ambient continuity.
* **Literal C1 on both original tori.** The certified outer endpoint has \(L\Omega(17/32)>128689114725/2^{37}>\sqrt3/2>\sqrt2/2\). Strict monotonicity gives a distinct higher-radius limiting circle at the quadratic-irrational frequency \(\sqrt3/2\) within the same outer bracket. Use the original full-return theorem at three disjoint sufficiently small radial neighborhoods with all three frequencies fixed. Simultaneous suspension, radial ordering and common one-cell periodicity follow as in N-220. Perform the present construction on this third enclosing torus. The full field is now identically \(H\) in neighborhoods of both original marks, and both poloidal loops bound disks in a current-free core. The virial and thin-liner results are unchanged.
* **A wider hot core.** If a core extending through radius \(0.65\ell\) is required, the third limiting circle can instead be selected in any fixed annulus strictly outside that radius and below the wall, for example \(0.68<r<0.70\). The positive Bessel series imply \(d\Omega/dI>0\) there; the image contains a quadratic irrational. The N-220 argument and the fixed-pressure proof apply on that compact annulus. For \(A<0.70\), the same exterior frequency has \(v^2<26.21(0.70)^2/32<0.402\,{\rm T}^2\), leaving a strict nominal compression margin. The narrow-bracket current interval in the table is for the preceding two placements only.
* **Outer vessel.** A supported winding outside the liner matches the inner vacuum to the original vessel with its period unchanged. An additional separating winding can restore the full original field on an open wall collar. On a generic winding inside the analytic collar solve an annular harmonic Neumann problem with normal datum \((V-H)\cdot n\) at the winding and zero normal response at the original wall. Compatibility follows from zero flux through the winding. The tangential jump is a divergence-free surface current; the support carries its mechanical load. The free plasma interface itself requires no supported traction. The construction uses material inside the original vessel, an unquantified positive liner clearance and a perfectly conducting response. [Supported closure on the original wall](../reasoning/2026-12-10-shaped-wall-equilibrium/original-wall-winding.md)

The ideal core retains the original finite-measure guiding-centre well and the N-238 prescribed-field thermal retention estimate if its stated launch, scale and guide-error conditions are chosen. Neither estimate gives a kinetic carrier for the ideal delta-function sheet. N-314's buffered reacting construction can now start from this fixed-guide template; it yields the two exact marks and a finite production gate on a different, smooth history, whose pressure growth violates the static virial. In the literal N-285 history, C4 fails at every instant by N-308's internal traction test. Shortening its gate, replacing gross incidence by net deposition or discarding the wall trace does not remove the internal contradiction. A modified preloaded field altering the collar traction, a different pressure history or additional supported forces changes that test and the operating witness. The fixed-field ideal construction proves C1/C3/C4 attainability with the declared support and sharp sheet. It leaves a smooth kinetic common witness for C1–C5 open. [N-285 actual 1.5 s operating state](shaped-wall-protected-pulse-performance.md) · [N-308 all-slice exclusion](shaped-wall-shielded-pulse-equilibrium.md) · [N-314 buffered reacting history](shaped-wall-marked-pressure-scaling.md) · [Lean results](../../PlasmaLean/Design/FixedGuideTiltedSheet.lean)
