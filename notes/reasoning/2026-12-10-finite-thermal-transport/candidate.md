# What the finite-time criterion says about the prescribed-wall construction

N-220 constructs a filled, static Euclidean vacuum field with two invariant magnetic tori and collisionless guiding-centre wells between them. The number of repeated cells and the device size vary with the perturbation. Its thermal population bound uses a specified Maxwellian. The construction supplies neither a finite-pressure equilibrium nor a collisional transport solution. Two independent tests become available when the objective is a finite pulse. [N-220 construction and hypotheses](../2026-12-09-shaped-wall/README.md)

## Local phase-space weight near a failed action test

Fix **one** smooth field and a nondegenerate interior minimum \(p\) of \(S=|\mathbf B|\), with \(S_0=S(p)>0\). On any regular invariant surface through this point, two nearby lines have regular wells on the same continued branch at the same mirror height \(S_0+\Delta\). The reduced-action ratio tends to \(1/2\) as \(\Delta\downarrow0\). Their absolute difference is \(O(\Delta)\). There is continuous action variation before either well changes class, so the mechanism of a piecewise-omnigenous merger cannot restore local action invariance there. Two enclosing invariant tori supply no guarantee of a regular invariant surface through \(p\). [Same-branch proof](../2026-12-09-shaped-wall/morse-action-obstruction.md) · [Piecewise omnigeneity](https://doi.org/10.1103/PhysRevLett.133.185101)

**Claim.** Give births a spatial density continuous and strictly positive at \(p\) and a locally isotropic Maxwellian with positive, continuous temperature. Restrict moments to \(0<\mu_1\le\mu\le\mu_2<\infty\), with \(\mu_2>\mu_1\). Use the pocket near \(p\) of the birth set

\[
S(X)-S_0+\frac{m v_\parallel^2}{2\mu}\le\Delta .
\]

For this fixed field, its probability among whole-device births is \(\Theta(\Delta^2)\). Weighting births by kinetic energy gives the same exponent. If births are instead prescribed with a smooth positive surface density on a regular two-dimensional surface through \(p\), the corresponding probability scales as \(\Theta(\Delta^{3/2})\).

**Proof.** Use physical Cartesian coordinates \(x\) centred at \(p\) and write \(A=D^2 S(p)>0\). At fixed \(\mu\), the quadratic model is \(x^\top A x+(m/\mu)v_\parallel^2\le2\Delta\). Its four-dimensional volume is

\[
2\pi^2\Delta^2\frac{\sqrt{\mu/m}}{\sqrt{\det A}} .
\]

Taylor expansion and rescaling \((x,v_\parallel)\) by \(\sqrt{\Delta}\) give this leading volume up to relative \(o(1)\), uniformly on the compact moment interval for the chosen field. A sufficiently small ball isolates this component since \(S>S_0\) on its boundary. Gyrophase integration gives \(d^3v=(2\pi S/m)\,d\mu\,dv_\parallel\). The Jacobian and the birth density have finite positive upper and lower bounds on this set. The kinetic energy \(H=\mu S+mv_\parallel^2/2\) is bounded between \(\mu_1 S_0\) and \(\mu_2(S_0+\Delta)\). Multiplying by \(H\) and normalizing by the finite positive total thermal birth energy preserves the exponent. For the surface birth law the restricted Hessian is positive definite on the tangent plane at \(p\). Rescaling two spatial coordinates and one parallel velocity gives \(\Delta^{3/2}\).

This estimates a narrow, low-*parallel*-energy pocket. Its constituents may have thermal total energies. In the exact static collisionless model, conservation of \(H/\mu\) even prevents these births from leaving the isolated sublevel component. Constants can depend on the wall amplitude, curvature of the well and background profiles. No estimate for the rest of the particle population follows from this cap. In a collisional device transitions and repeated visits to the cap or to other orbit classes require kinetic weights. The scaling alone places no bound on heat flow.

## A quantitative finite-time rejection test

Use the independent escape result from N-220 for a static, nonvanishing vacuum field in a bounded region \(D\), zero electric field and first-order collisionless Littlejohn dynamics. Write \(b=\mathbf B/S\), let \(Q=|q|>0\) and \(m>0\), and suppose a bounded differentiable height \(W\) satisfies throughout \(D\)

\[
|b\cdot\nabla W|\le e,\qquad
\frac{(b\times\nabla S)\cdot\nabla W}{S^2}\ge g>0.
\]

The residence estimate gives \((gH-Q^2 e^2/(2mg))\,t\le Q\,\operatorname{osc}_D W\) for an orbit remaining in \(D\). Consequently, to remain through a requested \(\tau>0\) a birth must have

\[
H\le H_\tau=\frac{Q^2e^2}{2m g^2}+\frac{Q\,\operatorname{osc}_D W}{g\tau}.
\]

This rearrangement also follows if the coefficient of \(t\) is nonpositive. For constant-temperature isotropic Maxwellian births, \(H/\mathcal T\) has gamma distribution of shape \(3/2\) and unit scale. Set \(x=H_\tau/\mathcal T\) and denote its normalized lower gamma function by \(P(a,x)\). The **number fraction** that can remain is at most \(P(3/2,x)\). The **fraction of initial thermal birth energy** that can remain is at most \(P(5/2,x)\), since weighting by \(H\) increases the gamma shape by one. These are upper bounds. If the inequalities hold throughout the device and exit means contact with its absorbing wall, they can disqualify a requested finite collisionless retention fraction for that species. Applied on a core subregion they concern first exit from that subregion. For varying temperatures, average the spatially conditional bounds with the appropriate number or energy weights. [Original inequalities, hypotheses and Lean reference](../2026-12-09-shaped-wall/omnigenous-wall.md)

The finite-horizon term proportional to \(1/\tau\) remains at fixed \(\tau\) even as the parallel-height defect \(e\) tends to zero. Thus the all-time obstruction established for a near-round, fixed-size family cannot simply be copied as an equally strong finite-pulse bound. Conversely a chosen pulse may already be long enough to force prompt losses for nearly the entire birth energy of that family. Evaluating the gamma bound would decide this once field, size, temperature and duration are specified. A global \(g>0\) is impossible on a domain containing the prescribed Morse minimum, where \(\nabla S=0\). The two tests have different domains. Neither test by itself gives a thermal particle or power flux in a fueled, collisional plasma.
