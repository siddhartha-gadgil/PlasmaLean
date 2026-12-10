# How a retained magnetic rotation determines the vacuum exterior

| Field | Value |
|---|---|
| ID | N-313 |
| Kind | Harmonic exterior construction and free-interface obstruction |
| Addresses | G-1, G-2, G-4, G-8, Q-20, Q-30 |
| Depends on | N-220 marked tori and full-turn conjugacy, the Euclidean closed-surface strength virial used in N-236 |
| Dependency requirement | The actual shaped magnetic wall, an original marked torus retained as a set, and a connected current-free annulus between them |
| Produces | Exact winding selection by a meridional period, a tolerance bound with the full repeat factor, and exclusion of a single mobile pressure sheet inside the retained mark when its core is current-free |
| Status | The physical geometry, Hodge reduction and circle dynamics are proved below. Lean checks the finite-clock and limiting inequalities, intermediate-value selection and pressure jump. |
| Last updated | 11 December 2026 |

Fix either original N-220 marked torus \(T\), with target \(\iota_0\) in the untwisted circular framing, on a sufficiently weak member of the actual bent family. Let \(W\) be its original wall. Every smooth vacuum field tangent to \(T,W\), crossing toroidal sections and having the same **signed lifted rotation on \(T\)**, is a constant multiple of the filled guide \(H\) in the intervening annulus. Its enclosed toroidal current is exactly zero even if the allowed current is positive. Conversely, on this very annulus and this same marked set, a continuously adjustable harmonic circulation realizes **every sufficiently nearby rotation number**. Thus an exterior winding measurement can determine, or deliberately change, a physical magnetic period. [N-220, §§2–3](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Lean proofs](../../PlasmaLean/Design/HelicalPressureMatching.lean)

## Two harmonic fields on the actual annulus

Use unit minor length, the original field normalization, radians for both angles, \(s=N\phi\) on the cover and \(2\pi\) as the cell length. The full longitudinal circulation of \(H^\flat\) is \(2\pi N\); its meridional period vanishes. On the annulus define the harmonic Neumann field \(G\) by the periods of \(d\theta\), namely \(2\pi\) on the positive meridian and zero on the circular longitude. An arbitrary vacuum field tangent to both boundaries has the unique form
\[
                         B=cH+dG .
\]
Indeed, subtract the linear combination matching its two periods. The remaining closed form is exact, and the Neumann energy identity makes its potential constant. The field \(G\) itself is obtained by the scalar Neumann correction to \(d\theta\). Its full-device periods and uniqueness allow it to be computed on the one-cell quotient. This argument also proves that every such \(B\) inherits the cell symmetry; that symmetry was never imposed on the new field. In physical units with minor scale \(\ell\) and field scale \(B_*\), the positive-meridian circulation is \(2\pi B_*\ell d=\mu_0 I_{\rm enc}\). [Roussel, period-normalized harmonic fields and domain dependence](https://arxiv.org/abs/2406.08178)

Write \(a>0\) for the fixed limiting radius of the chosen mark, strictly below the wall radius 1. The one-cell boundaries converge in \(C^{2,\alpha}\) to round cylinders. For the inner one this follows from high finite-norm convergence of the full-return invariant circle, invariance under the cell map, and smooth suspension through one cell. Flatten the two radial graphs by linear interpolation across the annulus of fixed positive width. The pulled-back metric converges to \(dr^2+r^2d\theta^2+ds^2\). For \(\gamma=d\theta\), the mean-zero correction solves \(\operatorname{div}_g(\gamma+d\psi)^\sharp=0\) with zero normal component. The divergence and conormal data of \(\gamma\) tend to zero because \(d\theta\) solves the limiting problem. Neumann Schauder estimates on the fixed cell give \(d\psi\to0\) uniformly up to both boundaries. Hence \(G\to r^{-2}\partial_\theta\) and \(H\to\partial_s\). In particular the two fields are independent at **every** point of \(T\), with uniform orientation. The required smallness of shaping concerns one fixed marked annulus. It does not constrain the location, differentiability in the amplitude, or clearance of any subsequent pressure interface within \(T\). [One-cell geometry and regularity of the marks](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

## Measuring circulation with the physical lift

Let \(u_0\) be the smooth rotation coordinate on the meridional section of \(T\). The cell return there acts by \(2\pi\iota_0/N\). To see the precise lift, its \(N\)th iterate is the full return with the prescribed real rotation. Transport \(u_0\) along \(H\) to cell-clock \(s\) and add \(\iota_0s/N\). This gives a periodic angle \(u\) of meridional degree one homotopic to \(\theta\), with
\[
       \lambda=du-(\iota_0/N)ds,\qquad \lambda(H)=0 .
\]
It has no zero and \(\lambda(G)>0\), fixing the stated meridional orientation. In the one-cell coordinates \(du\to d\theta\) by convergence of the section conjugacy in \(C^1\) and of the finite-cell \(H\)-flow. Thus \(\lambda(G)\to a^{-2}\) uniformly. This construction uses the toroidal section clock. It requires no approximation of the physical travel time along a field line. [N-220 suspension and actual integer lift](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

Orient \(B\) so \(ds(B)>0\) on \(T\). Lift one of its lines with \(s=N\phi\) and set \(F(\phi)=u(\phi)-\iota_0\phi\). The exact identity is
\[
     F'(\phi)=N d\,\frac{\lambda(G)}{ds(B)}.
\]
Put \(k=N\min_T\lambda(G)/\max_T ds(B)>0\). The mean value theorem on any positive interval starting at zero gives \(d^2 k\le d [F(\phi)-F(0)]/\phi\). The circle return of \(B\) has a rotation number in the physical lift, independent of starting phase. Bounded travel within a turn and bounded \(u-\theta\) give
\[
       d^2 k\ \le\ d(\iota_B-\iota_0),\qquad
       |d|\,k\ \le\ |\iota_B-\iota_0|.
\]
Matching the signed lifted winding gives \(d=0\) without specifying the longitudinal period or vector trace. Comparing modulo an integer, taking just the absolute rotation, or specifying a lower threshold would change this inference.

There is also a bound with the unknown field speed eliminated. Let \(g_0=\min_T\lambda(G)>0\), \(h=\|ds(H)\|_\infty\), \(g=\|ds(G)\|_\infty\) and suppose the tolerated rotation error is \(\Delta\). The maximum speed of \(cH+dG\) is at most \(|c|h+|d|g\). Whenever \(Ng_0>\Delta g\) this gives
\[
             |d|\le \frac{\Delta |c| h}{Ng_0-\Delta g}.
\]
Multiplication by \(\|G\|_{C^j}\) bounds the exterior field error in the same fixed annulus in any available norm. This relative estimate needs no independent upper bound on the longitudinal period.

**Prescribing a nearby exterior rotation.** Set \(c=1\). Take \(D>0\) so \(ds(H+dG)>0\) on \(T\) for \(|d|\le D\), and replace the denominator in \(k\) by its maximum over this interval as well as the torus. The rotation number is continuous in \(d\), since the one-turn circle maps and their physical lifts depend continuously on the field. The signed bounds at \(-D,D\) and the intermediate value theorem realize each target in \([\iota_0-kD,\iota_0+kD]\). For a smooth mark and a Diophantine target the smooth circle conjugacy theorem and its suspension give an actual field torus with that rotation. For rational targets the interval argument certifies the rotation number. At fixed \(D\), sufficiently weak devices have \(k/N\to a^{-2}\) since \(ds(G)\to0\). In particular a change in target of fixed size near \(\iota_0\) can be obtained with \(d=O(1/N)\). The exterior problem consequently has a useful adjustable parameter, and using it changes the original signed winding. This construction imposes neither the second original mark nor pressure traction on any new inner boundary. [Yoccoz, smooth conjugacy at Diophantine rotation](https://numdam.org/articles/10.24033/asens.1475/)

For **every irrational target** in this interval the period choice is unique at \(c=1\). Indeed, the derivative of the meridional pitch \((H^\theta+dG^\theta)/(H^s+dG^s)\) in \(d\) is \((G^\theta H^s-H^\theta G^s)/(H^s+dG^s)^2>0\). The components are those on the actual radial graph in coordinates \((\theta,s)\). Strict scalar ODE comparison makes the full-return lift for \(d_2>d_1\) strictly greater pointwise than the one for \(d_1\). If the latter has irrational rotation, Denjoy's theorem gives a degree-one increasing conjugacy to its rigid rotation, since the return map is \(C^2\). In that coordinate the greater lift exceeds the translation by a positive uniform gap by compactness. The gap accumulates on each iterate, giving a strictly greater rotation number. Rational plateaus are compatible with this argument.

## A pressure sheet can move throughout the interior of the measured mark

Let \(S\) be any smooth free magnetic interface inside \(T\), bounding a solid torus with connected exterior extending to \(W\). Assume the two bulk fields are vacuum, the two material pressures are constant, there is no independently supported surface traction, and \(T\) is a magnetic surface of the exterior field with its original signed winding. For example \(S\) may separate the two original marks, or may lie inside both. No guide tangency, helical symmetry, first shape derivative, or uniform distance of \(S\) from \(T\) is assumed.

1. On the open annulus from \(T\) to \(W\) the exterior field is \(cH\) with \(c\ne0\). Its Cartesian components are harmonic throughout the connected vacuum exterior. Interior unique continuation propagates this equality up to \(S\).
2. Exterior tangency forces \(H\) tangent on \(S\). On the solid torus inside \(S\), the nonzero restriction of \(H\) is a harmonic Neumann field. That space is one-dimensional, so the interior field is \(bH\), including the possibility \(b=0\).
3. Put \(m=\min_S|H|^2\) and \(M=\max_S|H|^2\). There is a strict gap \(m<M\). In fact, writing \(V>0\) for the enclosed volume and \(P=\int_S[(x-o)\cdot n]_+\,dA\), the Euclidean vacuum virial and subharmonic maximum principle give \(2VM\le(M-m)P\). The nonzero filled guide implies \(M>0\). This uses the actual bounded, bent domain. The straight periodic cylinder admits a constant axial guide. [Closed-surface strength proof](../reasoning/2026-12-09-shaped-wall/wall-strength.md) · [Formal virial bound](../../PlasmaLean/Theory/Equilibrium/ClosedSurfaceStrength.lean)
4. The free-sheet condition is \((c^2-b^2)|H|^2=2\mu_0(p_{\rm in}-p_{\rm out})\). Evaluation at the two extrema gives \(c^2=b^2\) and \(p_{\rm in}=p_{\rm out}\). A sign-reversal current sheet can remain. No finite positive pressure step is possible.

The same exterior determination applies to an arbitrary distribution of currents lying strictly inside the retained mark, provided its whole outer annulus is source-free. It forces zero **net** enclosed toroidal current and leaves open an interior equilibrium carrying compensating currents and pressure gradients. With two sheets between the original marks, the inner harmonic solid core is anchored by the inner original mark and the outer gap by the outer one. Both mobile sheets are consequently guide surfaces. The middle annulus can carry a nonzero meridional period even while the exterior period is zero. If that middle period also vanishes, its field is again proportional to \(H\) and both pressure jumps vanish. For nonzero middle period the three-mode test of N-248 applies under its additional hypotheses on the perturbative surfaces. [Finite-stack rank theorem and its quantifiers](shaped-wall-marked-shell-rigidity.md)

The C1 contract permits new marked sets and only bounds the transform from below. A pressure interface outside both chosen marks can also interrupt the required vacuum annulus. The current comparison alone gives no control of a harmonic continuation error at an arbitrarily located inner sheet when the measured rotation has nonzero tolerance. The N-224 two-sheet equilibrium, N-226 moving winding surfaces, supported-layer models and equilibria with bulk currents exploit freedoms absent from the single-sheet obstruction. Existence results of Bruno–Laurence and Enciso–Luque–Peralta-Salas allow free magnetic geometry or other regional fields, and do not supply a vacuum annulus retaining this original rotation in a prescribed pressure-matching problem. [C1 contract](../formalization/00-model-contracts.md) · [Two-sheet continuation on the wall](current-neutral-shaped-wall.md) · [Bruno and Laurence](https://authors.library.caltech.edu/records/hv51p-nyg34) · [Enciso, Luque and Peralta-Salas](https://arxiv.org/abs/2104.08149)
