# Repeated guiding-centre mirror reversals in the bent vacuum field

Every birth in the open set below stays strictly inside one magnetic well for all time. Almost every such birth reverses its actual parallel velocity transversely infinitely often in both time directions. The birth set is chosen in straight-cell coordinates before bending. Its measure per cell has a positive lower bound as the bend radius increases. The model is the static, collisionless Littlejohn guiding centre with zero electric field, particle mass \(m>0\), charge \(q\ne0\), and constant magnetic moment \(\mu>0\). [Littlejohn's variational equations](https://doi.org/10.1017/S002237780000060X)

## Fixing the birth set

Use the two-harmonic straight seed \(B_0\) from the [helical mirror calculation](helical-review.md). Its strength \(S_0=|B_0|\) has a positive nondegenerate minimum \(S_*\) at \(p=(0,0,\pi)\). Its smooth bent Euclidean vacuum fields \(B_N\) have strengths \(S_N>0\) near this point. In the common cell chart their fields and strengths converge locally in \(C^2\), and the pulled-back Euclidean metric converges smoothly to the flat metric. Only these local facts and the vacuum equations enter the argument.

Write \(b=B/S\) and \(G=b\cdot\nabla S\), using the physical metric for each field. At a critical point of \(S\), \(b\cdot\nabla G=\nabla^2 S(b,b)\). Choose a closed coordinate ball \(U\) centered at \(p\) in the straight cell interior, small enough that the coordinate Hessian of \(S_0\) is positive definite, \(S_0>0\), and \(b_0\cdot\nabla G_0>0\) throughout \(U\). These strict bounds persist for the bent fields throughout \(U\) for sufficiently large \(N\).

Define \(\delta=(\min_{\partial U}S_0-S_*)/8>0\). Fix a smaller open concentric ball \(W\) with \(\overline W\subset\operatorname{int}U\) and \(\max_{\overline W}S_0<S_*+\delta\). Fix \(0<\mu_0<\mu_1\), let \(v_*=\sqrt{\mu_0\delta/(2m)}\), and use the same launch set in each cell,

\[
 \mathcal A=W\times\{v_*<|v|<2v_*\}\times(\mu_0,\mu_1).
\]

These choices are independent of \(N\), of flight time, and of the eventual trajectories. Increase \(N\) until \(\sup_U|S_N-S_0|<\delta\) and \(S_N\) has a uniform positive lower bound. The conserved normalized energy \(h=S_N+mv^2/(2\mu)\) then satisfies \(h<S_*+3\delta\) on \(\mathcal A\), while \(S_N\ge S_*+7\delta\) on \(\partial U\). Use the larger invariant cap

\[
 K_N=\{(X,v,\mu):X\in U,\quad \mu_0\le\mu\le\mu_1,\quad
 h\le S_*+4\delta\}.
\]

The cap is compact, stays strictly in the interior of \(U\), and has bounded velocities. Energy and moment conservation make the smooth flow on it complete in both time directions. Each copy of \(\mathcal A\) lies in the corresponding cap.

## Vacuum equations and the invariant volume

All curls, volumes and scalar products in this section are physical Euclidean ones. Suppress \(N\) and use the convention \(B^*=B+(m/q)v\,\nabla\times b\). Vacuum gives

\[
 \nabla\times b=\nabla(1/S)\times B=(b\times\nabla S)/S,
 \qquad B_\parallel^*=b\cdot B^*=S>0.
\]

The drift equations, including the charge sign, reduce to

\[
 S\dot X=v B^*+(\mu/q)b\times\nabla S,\qquad
 \dot v=-(\mu/m)(B^*\cdot\nabla S)/S=-(\mu/m)G .
\]

In particular \(\dot S=vG\), which checks conservation of \(H=mv^2/2+\mu S\) directly. Since \(U\) is a ball, \(B=\nabla\Phi\) there for a single-valued bounded potential. Cross-field drift drops out of its derivative exactly,

\[
 \dot\Phi=B\cdot\dot X=S v .
\]

This identity uses a local primitive throughout the complete orbit. The longitudinal circulation around the entire device can be nonzero.

At fixed \(v,\mu\), the spatial divergence of \(S\dot X\) vanishes. The first two terms are multiples of \(\nabla\cdot B\) and \(\nabla\cdot(\nabla\times b)\). The third is proportional to \(\nabla\cdot(b\times\nabla S)=\nabla S\cdot(\nabla\times b)=0\). Also \(\partial_v(S\dot v)=0\) and \(\dot\mu=0\). The flow thus preserves the positive measure

\[
 d\nu_N=S_N\,d^3X\,dv\,d\mu .
\]

The same computation on each fixed \(\mu\) gives \(S_N\,d^3X\,dv\). This directly establishes the Liouville property on which recurrence depends.

## Infinitely many reversals

Apply Poincaré recurrence to the time-one map on the finite invariant measure space \(K_N\). For almost every birth in \(\mathcal A\), there are arbitrarily large positive integer times at which the state converges along a subsequence to the initial state. One way to see the pointwise form is to apply recurrence on the members of a countable basis and discard the union of their exceptional null sets.

Suppose the initial parallel velocity is positive. Along a subsequence of those returns \(v>v_*/2\). Acceleration is bounded on \(K_N\), so each selected return begins an interval of a fixed positive duration on which \(v>v_*/4\). Pass to separated returns so these intervals are disjoint. If \(v\) were eventually nonnegative, the integral of \(\dot\Phi=S_Nv\) over these intervals, together with its nonnegativity elsewhere on the tail, would force \(\Phi\) to grow without bound. This contradicts compact confinement in \(U\). The same trajectory therefore has arbitrarily late negative velocities as well as positive ones. For a negative launch apply the argument to \(-\Phi\) and \(-v\). The inverse time-one map gives both signs arbitrarily far in the past as well.

To check transverse crossings, consider \(D=\{v=0,\ G_N(X)=0\}\) inside the coordinate neighborhood. The bound \(b_N\cdot\nabla G_N>0\) ensures that \(dG_N\ne0\) on \(U\). The two defining differentials are independent, so \(D\) is of codimension two there. For each integer \(j>0\), the image of \(D\) under flow times in \([-j,j]\) has zero phase volume. Indeed the smooth evaluation map has source dimension at most four in five-dimensional phase space. One may restrict to the open domain of definition in a neighborhood of \(U\) and cover it by countably many coordinate charts. The same argument at fixed magnetic moment uses dimensions three and four. Discarding the countable union of these images removes every orbit that ever meets \(v=0\) with \(\dot v=0\). For the remaining recurrent births the alternating signs force infinitely many distinct simple crossings. At a positive-to-negative crossing \(G_N>0\), and at a negative-to-positive crossing \(G_N<0\), by the signed acceleration formula.

## Births at prescribed energy

There is also a statement on each regular energy shell. For fixed \(\mu\), take \(\min_U S_N<e<S_*+4\delta\) and let \(L_e=\{h=e,\ X\in U\}\). The coordinate strict convexity and boundary gap give a unique interior critical point of \(S_N\), its minimum. Thus \(dh\ne0\) on \(L_e\), since a critical point of \(h\) would require \(v=0\) and \(dS_N=0\). This compact three-dimensional shell carries a finite invariant measure with density \(S_N\,d\Sigma/|\nabla_{X,v}h|\) in the physical product metric. To verify invariance at *each* such \(e\), locally write the invariant four-volume as \(dh\wedge\sigma\). The flow preserves \(dh\) and the four-volume, so it preserves the restriction of \(\sigma\) to \(h=e\). That restriction has the displayed positive density.

At \(v=0,G_N=0,h=e\), \(dS_N\ne0\) and \(dS_N(b_N)=0\) while \(dG_N(b_N)>0\). Therefore \(dS_N,dG_N\) are independent. Together with \(dv\) they show that the degenerate contacts have codimension two in \(L_e\). Their time saturation has zero shell measure. Applying the same recurrence argument on \(L_e\) proves the transverse-bounce statement for almost every birth under this shell measure whenever the prescribed shell meets \(\mathcal A\) at the chosen moment. A nonempty such intersection is relatively open and has positive shell measure. For an explicit energy fixed before bending, take \(\mu_c=(\mu_0+\mu_1)/2\) and \(e_c=S_*+m(3v_*/2)^2/(2\mu_c)\). As \(N\) increases, the velocity on this shell at \(p\) converges to \(3v_*/2\) on the positive branch. Thus the same prescribed \((e_c,\mu_c)\) intersects the open birth box for all sufficiently large \(N\).

## Size and scope

The physical spatial Jacobian in the bending chart is \(1+x/N\), bounded above and below uniformly on \(U\). Thus \(\mathcal A\) and its full-measure subset with infinitely many simple reversals have a positive lower bound in ordinary \(d^3X\,dv\,d\mu\) per cell, uniform over sufficiently large \(N\) at fixed seed. There are \(N\) disjoint copies. For any \(T>0\) the union of time slices of this transported population over \(0\le t\le T\) has \(dt\,d\nu_N\) measure exactly \(T\nu_N(\mathcal A)\) per cell. Bounded \(S_N\) makes its ordinary spacetime phase volume positive as well. Its projection into configuration spacetime has positive measure since velocity and moment range over a bounded set. Individual bounce events themselves lie on \(v=0\).

The almost-everywhere conclusion applies to each specified moment, to each regular energy shell above that intersects the open launch set, and to distributions with densities relative to the corresponding volume. A birth law must assign this population positive mass for the conclusion to give a positive probability for that law. A law concentrated on an individual orbit needs its own argument. The mass, charge and straight seed are fixed. The proof supplies no numerical volume fraction for a supplied reactor birth distribution, upper bound on the time to the \(k\)th reversal, uniformity as the seed amplitude tends to zero, or lift to full Lorentz dynamics. All-time spatial confinement holds for every birth in the box. The transverse infinite-bounce assertion is almost everywhere and concerns the parallel velocity of the actual guiding centre.

A [return-time estimate](bounce-count.md) bounds the fraction completing a prescribed number of reversals by a common horizon. The [thermal scaling theorem](thermal-scaling.md) evaluates its order for the two-mode family.
