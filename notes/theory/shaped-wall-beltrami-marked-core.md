# A constant force-free current crosses the original inner magnetic surface

| Field | Value |
|---|---|
| ID | N-317 |
| Kind | Constructive magnetic equilibrium and obstruction to retaining the two original marks |
| Addresses | G-1, G-2, G-4, G-8, Q-20, Q-30 |
| Depends on | N-220 harmonic packet, separated marked tori and cell symmetry |
| Dependency requirement | The fixed degree-five wall, the two original magnetic surfaces in the untwisted circular frame, a smooth solid core with one spatially constant Beltrami parameter, nonzero flux |
| Produces | A uniquely solvable constant-pressure core, a lower bound on displacement of the inner mark, and a whole-vessel ideal equilibrium with both target rotations on movable surfaces |
| Status | The Hodge estimates, domain variation and mode reduction are manuscript proofs. Lean checks the curl-gap absorption, mixed finite differences, radial-moment algebra, marked-band constants and nonzero normal sample. |
| Last updated | 11 December 2026 |

Normalize minor length and guide strength to one. Write \(a,b\) for the limiting radii of the original outer and inner N-220 marks, respectively. On the solid torus inside the **actual outer mark** there is a unique flux-normalized constant-Beltrami field tangent to that mark, for sufficiently small parameter. Set \(p=p_{\rm hot}\) at any fixed value. This gives exact static scalar-pressure balance in the entire core. On the weak shaped branch **every sufficiently small nonzero parameter makes the field cross the actual inner mark**. More precisely, there are \(\epsilon_0,\lambda_0>0\) such that for every \(0<\epsilon<\epsilon_0\) and \(0<|\lambda|<\lambda_0\) the sine coefficient of its unnormalized inner normal trace has magnitude at least \(\epsilon|\lambda|/100\), for flux equal to the filled guide's core flux. Both constants are existential. The estimate has a joint parameter range and requires no symmetry assumption on a competing field. Solving up to the original vessel wall instead yields two nearby magnetic surfaces with both original rotation values and a nonnegative rigid-wall ideal Hessian. [Original device and marked tori](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Lean reductions](../../PlasmaLean/Design/BeltramiMarkedCore.lean)

**Orientation.** The physical embedding sends \((x,y,s)\) to \(((N+x)\cos(s/N),(N+x)\sin(s/N),y)\), with determinant \(-(1+\kappa x)\). Throughout the Fourier calculation \(\lambda\) is the dimensionless curl parameter for chart orientation \(dx\wedge dy\wedge ds>0\). Thus \(\lambda=-\ell\lambda_{\rm phys}\) for \(\operatorname{curl}_{\rm phys}B=\lambda_{\rm phys}B\) at minor scale \(\ell\). Field and flux are oriented so the normalized original guide points in \(+s\). The chart-signed normal coefficient below reverses sign when divided by \(\epsilon\ell\lambda_{\rm phys}\); its magnitude and the physical force balance are independent of this convention.

## Existence and uniqueness on the whole solid torus

Use one cell of the outer marked solid torus first. Use the chart-oriented magnetic flux two-form, contracting the field with the positive chart volume, and pull it back to the fixed round reference cylinder \(D_a\times(\mathbb R/2\pi\mathbb Z)\). Its flat vector representative \(u\) is the positive-density Piola pullback of \(B\). In Cartesian cross-section coordinates, let \(g\) be the pulled-back Euclidean metric and \(M=g/\sqrt{\det g}\). The Beltrami equations become
\[
       \operatorname{div}_0u=0,\qquad u\cdot n=0,\qquad
       \operatorname{curl}_0(Mu)=\lambda u .
\]
The axial cut flux is an integral of the pulled-back two-form. For a smooth solenoidal input \(F\), the flat div-curl inverse \(K F\) is the solenoidal tangent potential with \(\operatorname{curl}_0 K F=F\) and zero cut flux. A potential exists because the second de Rham cohomology of the solid torus vanishes. A scalar Neumann correction sets divergence and boundary normal to zero, then a constant axial field fixes the flux. Uniqueness follows from the one-dimensional space of tangent harmonic fields. Standard elliptic div-curl estimates give \(K:C^{j-1,\alpha}\to C^{j,\alpha}\) on the fixed smooth cell, with \(j\ge2\). Equivalently one can use high finite Sobolev orders. The cited construction gives the corresponding zero-harmonic-projection inverse. On this round cylinder that projection is exactly the constant fixed by the cut flux. [Enciso and Peralta-Salas, §6.1, Proposition 6.1 and Corollary 6.3](https://arxiv.org/abs/1210.6271)

Prescribe cut flux \(\pi a^2\), so its flat harmonic representative is \(e_s\). Solve
\[
       u=e_s+K\{\lambda u+\operatorname{curl}_0[(I-M)u]\}.
\]
Both sources are divergence-free. The operator after \(e_s\) has norm at most \(C(|\lambda|+\|M-I\|_{C^{j,\alpha}})\), giving a convergent Neumann series. The solution depends smoothly on the metric and analytically on \(\lambda\) near the reference. At \(\lambda=0\) it is the original harmonic guide multiplied by the flux normalization. Restoring the guide's actual cut flux multiplies all fields and normal samples by a positive factor tending to one.

**The uniqueness radius can be independent of the repeat count.** Repeat the straightening over the entire flat reference \(D_a\times(\mathbb R/2\pi N\mathbb Z)\). The metric is close in \(W^{1,\infty}\) uniformly in \(N\). For the difference of two solutions of the same flux, the flat tangent field \(v\) is solenoidal and has zero axial mean on every disk by flux conservation. Slice Poincaré bounds \(\|v_s\|_2\) by cross-sectional derivatives. On each disk the analogous estimate for \(v_\perp\) follows by compactness: a sequence with unit norm and vanishing gradient would converge in \(H^1\) to a constant transverse vector tangent on the entire circle, necessarily zero. The disk shape is fixed, hence both constants survive integration in \(s\). The flat integration-by-parts identity
\[
    \|\operatorname{curl} v\|_2^2+\|\operatorname{div} v\|_2^2
     =\|\nabla v\|_2^2+\int_{\partial} {\rm II}(v,v)\,dA
\]
has nonnegative boundary curvature in the outward-convex convention on the circular tube, with zero axial curvature. The periodic ends contribute no boundary term. Thus \(\|v\|_{H^1}\le C_a\|\operatorname{curl}_0v\|_2\) independently of \(N\). The pulled-back equation gives the reverse bound with factor \(|\lambda|+C\|M-I\|_{W^{1,\infty}}\). Absorb it to obtain \(v=0\). The one-cell solution therefore supplies the unique solution on the full device, including among fields allowed to break the repeat symmetry. A zero-flux solution in this same parameter range vanishes identically.

## Tracking the actual marked surfaces

In the moving circular frame let the two true radial graphs be \(R_i(\theta,s)\), with \(i=a,b\), and let \(\bar R_i(\theta)\) be their cell-clock averages. In every predetermined finite norm used below the graphs tend to the constants \(i\). This follows by fixing the regularity in the full-return invariant-circle theorem and the one-cell suspension. The filled guide is \(H=e_s+\epsilon\nabla f+O(\epsilon^2)\) in the one-cell coordinates, and the bend \(\kappa=1/N=O(\epsilon^2)\). Invariance gives exactly
\[
       \partial_sR_i=(H^r-H^\theta\partial_\theta R_i)/H^s .
\]
Consequently \(\partial_sR_i/\epsilon\to f_r(i,\theta,s)\). On zero-clock-mean functions the periodic primitive in \(s\) is bounded in any required fixed norm. With \(q=\partial_s^{-1} f\), one obtains
\[
               (R_i-\bar R_i)/\epsilon\longrightarrow q_r(i,\theta,s).
\]
All modes of the first packet \(f\) have nonzero clock frequency. The angular shapes \(\bar R_i-i=o(1)\) can be much larger than \(\epsilon\). The argument never divides those shapes by \(\epsilon\). [Section conjugacy, one-cell invariance and regularity budget](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

For a field evaluated at \(r=R_b\), use the unnormalized normal quantity
\[
             {\cal N}(B)=B^r-R_{b,\theta}B^\theta-R_{b,s}B^s .
\]
It vanishes exactly at tangency. Let \(A(\lambda,X)\) be its real \(\sin(\theta-s)\) coefficient, the integral against that sine divided by \(2\pi^2\), where \(X=(R_a,R_b,\kappa)\). Choose a single smooth radial change of coordinates taking \(r=a,b\) to these graphs, using disjoint radial cutoffs and the identity near the axis. The underlying bent metric in Cartesian disk coordinates is \(dx^2+dy^2+(1+\kappa x)^2ds^2\), up to the choice of horizontal sign. Its pullback, the Neumann series above and evaluation on the now fixed inner surface give a continuous mixed derivative \(D_X\partial_\lambda A\) in a neighborhood of \(X_0=(a,b,0)\). For example use graph inputs \(C^{j+2,\alpha}\), cell fields in \(C^{j,\alpha}\) and evaluate a scalar Fourier integral. This proof of smooth parameter dependence uses a fixed-cell operator with a strict contraction margin.

Take \(X=X_\epsilon\) to be the two physical marks and \(Y_\epsilon=(\bar R_a,\bar R_b,0)\). The exact identities are \(A(0,X_\epsilon)=0\) by guide tangency, and \(A(\lambda,Y_\epsilon)=0\) for every small \(\lambda\) by axial translation invariance and uniqueness on the straight extruded domain. Their rectangular difference divided by \(\epsilon\lambda\) is
\[
 \int_0^1\!\int_0^1
 D_X\partial_\lambda A(t\lambda,Y_\epsilon+z(X_\epsilon-Y_\epsilon))
        [(X_\epsilon-Y_\epsilon)/\epsilon]\,dt\,dz .
\]
As \((\epsilon,\lambda)\to(0,0)\) with both nonzero, this tends to the mixed derivative at \((0,X_0)\) in the shape direction \((q_r(a),q_r(b),0)\). This proves the joint remainder directly, without differentiating any KAM choice or assuming that a fixed-amplitude Taylor remainder in \(\lambda\) is uniform.

## One Fourier mode of the mixed derivative

Write \(V=\partial_\lambda B|_0\). In the round cylinder \(V_0=(r/2)e_\theta\), with physical unit vector \(e_\theta\), so \(V_0^\theta=1/2\) in angular coordinates and \(V_0^s=0\). Its curl is \(e_s\). Under the oscillatory shape variation above, the Eulerian first variation of the vacuum guide is \(\nabla f\) in the selected mode: its Neumann datum is \(\partial_s q_r(a)=f_r(a)\) and regularity at the axis fixes the radial solution. Thus the corresponding variation \(V_1\) satisfies \(\operatorname{curl}V_1=\nabla f\), \(\operatorname{div}V_1=0\). Differentiating tangency at the outer mark gives
\[
                  V_1^r(a)=\tfrac12\partial_\theta q_r(a).
\]
The radial component of the background field is identically zero, so no evaluation-displacement term is missing.

For \(f=C U(r)\sin(j\theta-ns)\), \(q=C U(r)\cos(j\theta-ns)/n\); \(U=2^jj!I_j(nr)/n^j\). A particular field is \(\operatorname{curl}(q e_s)\): taking its curl gives \(\nabla(q_s)=\nabla f\) since \(q\) is harmonic. Its radial component is \(\partial_\theta q/r\). The remaining harmonic potential of this mode is regular and proportional to \(U(r)\). On removing the common sine factor \(-jC/n\), its scalar coefficient is \(1/2-U(a)/(aU'(a))\) by the outer Neumann condition. Subtracting the inner graph velocity \(\partial_\theta q_r(b)/2\) in the normal trace leaves the signed coefficient
\[
  -\frac{j C}{n}J,\qquad
  J=U'(b)\!\left(\frac{U(b)}{bU'(b)}-\frac{U(a)}{aU'(a)}\right)
   =\frac{aU'(a)U(b)-bU'(b)U(a)}{abU'(a)} .
\]
Modes of different helicity are orthogonal in this limiting round calculation. Every retained mode with \(j,n>0\) has \(J>0\). Indeed, \(U(r)=r^j\sum_{k\ge0}c_k r^{2k}\) with all \(c_k>0\) and \(c_0=1\); antisymmetrizing the absolutely converging product series gives the numerator as
\[
  (ab)^j\sum_{k>l}2(k-l)c_k c_l
       (a^{2k}b^{2l}-a^{2l}b^{2k}).
\]
It is positive term by term. This is also the monotonicity of \(rU'/U\), whose logarithmic radial derivative is the variance of the degrees in the normalized positive power series. [Modified Bessel power series, DLMF 10.25.2](https://dlmf.nist.gov/10.25#E2)

For \(j=n=1\), \(c_1=1/8\). The \(k=1,l=0\) term gives \(J\ge(a^2-b^2)/(4U'(a))\). Here \(b\le31/64\) and \(33/64\le a\le17/32\), so \(a^2-b^2\ge1/32\). With \(x=a^2/4\le1/8\), the series gives \(U'(a)\le\sum_{k\ge0}(2k+1)x^k=(1+x)/(1-x)^2\le72/49<3/2\). Hence \(J\ge1/192\). The actual physical sine coefficient is \(C\in 2^{-48}[-671743109237013,-671743109237012]\). In particular \(-C>19/8\), and the joint limit of \(A/(\epsilon\lambda)\) is larger than \(1/81\). It exceeds \(1/100\) on a joint punctured neighborhood. This is an explicit clearance for one measured Fourier coefficient, with existential neighborhood sizes. [Packet and marked-collar certificate](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Reproduce the coefficient with the checker’s coefficients option](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py)

Any invariant radial graph \(\widetilde R\) in a fixed small annular neighborhood of \(b\) must move by at least \(\epsilon|\lambda|/400\) in the maximum of the radial height and its two first angular derivatives. Indeed, on that annulus \(B\to e_s\) in \(C^1\), and \(\|\nabla_{\theta,s}R_b\|_\infty\to0\). Subtract the two normal evaluations using the slope of \(R_b\) for the coefficient-difference terms and the field evaluated at \(\widetilde R\) for the slope-difference terms. The mean value theorem in \(r\) gives \(\|{\cal N}_{R_b}(B)-{\cal N}_{\widetilde R}(B)\|_\infty\le2\|R_b-\widetilde R\|_{C^1,\max}\) for small parameters. The normalized sine functional has norm at most 2, and the second normal evaluation vanishes. A change of slope may supply this separation without a comparable change in maximum radial height.

## Current, rotation, and the pressure plateau

Ampère's law at the outer magnetic mark gives \(\mu_0 I_{\rm enc}=\lambda_{\rm phys}\Phi_{\rm phys}\) exactly, with the loop oriented by physical Stokes relative to the positive toroidal cut flux. Thus a zero-current requirement alone would set \(\lambda=0\) at nonzero flux. A positive allowed cap permits a punctured range of small \(\lambda\), and the inner normal response excludes the original inner surface throughout that range near zero even when its winding is free. A surface current or exterior support at the outer mark leaves this interior tangency calculation intact. The exactly solved interior can carry a constant hot pressure, but matching its outer traction to a cold exterior is a further problem.

The engineering C1 criterion allows replacement magnetic tori. On a fixed weak device, an interior twisted Diophantine torus can move under small volume-preserving perturbations when the hypotheses of the invariant-circle theorem hold. The nonzero sample tests the **original set**. It gives no exclusion of moved tori, spatially varying parallel-current laws, interior current sheets, or an all-criteria device assembled with those freedoms. The winding sensitivity of a vacuum annulus has a different source and applies on the outside of a retained mark. [Vacuum-period comparison](shaped-wall-helical-pressure-matching.md) · [C1 contract](../formalization/00-model-contracts.md)

## An exact current-carrying equilibrium up to the original material wall

For the constructive variant use the **entire prescribed vessel** as the solid torus of the div-curl solve above. Both original marks are now strictly interior. At every fixed sufficiently weak N-220 device, take \(\lambda\) sufficiently small after fixing \(\epsilon\). The normalized solution tends to \(H\) in arbitrarily high predetermined finite norms. Positive toroidal speed makes its full-turn section map well defined on the disk. It preserves its smooth positive sectional flux form by solenoidality. Straighten this form on each marked annulus using the radial integral of its density. The return is exact symplectic there: a primitive exists on the full disk, and the difference of its pullback and itself has zero periods on that disk. The full-turn maps converge in the required norms at this fixed \(N\). The two original Diophantine circles have nonzero averaged torsion on the respective N-220 twist bands. The fixed-frequency a posteriori invariant-circle theorem therefore supplies two disjoint nearby circles with **both original full-turn rotation values exactly**. Their suspensions are embedded; their two cut fluxes remain finite and close to the original ones. Ampère's formula puts both enclosed currents under any strictly positive prescribed cap by further decreasing \(|\lambda|\). These assertions concern moved sets on the very same wall, and use no uniform-in-\(\epsilon\) KAM threshold for \(\lambda\). [Twist, exactness and invariant-circle theorem in N-220 §3](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

**Both surfaces must move.** In the mixed calculation use \(a=1\) for the wall and let \(b\) be either original limiting marked radius. The prescribed wall graph has first variation \(q_r(1)\) exactly. Since \(b\le17/32\) and \(U'(1)\le(1+1/4)/(1-1/4)^2=20/9\), the positive-pair estimate gives \(J\ge 6615/81920\). With the same packet coefficient the signed limit exceeds \(0.19\) at *both* original surfaces. After shrinking the joint parameter neighborhood, each original mark has normal sine coefficient of magnitude at least \(0.18\epsilon|\lambda|\). Each replacement radial graph in its fixed small collar therefore has \(C^1\) distance at least \(0.045\epsilon|\lambda|\) from its respective original graph, by the preceding graph-to-trace estimate.

The scalar equilibrium on this whole device has \(p=p_{\rm hot}>0\) and volume current \(\lambda_{\rm phys}B/\mu_0\). The rigid perfectly conducting wall carries the boundary traction. For a tangent ideal displacement \(\xi\), put \(A=\xi\times B\) and \(Q=\operatorname{curl}A\) in physical right-handed coordinates. The tangential part of \(A\) is zero on the wall. Thus \(Q\) is tangent and its signed flux through a meridional cut is zero by Stokes. Take \(V\) solenoidal, tangent, with zero flux and \(\operatorname{curl}V=Q\). The full-device estimate above applied to the inhomogeneous pullback gives \(\|V\|_2\le C\ell\|Q\|_2\), with \(C\) bounded along the weak dimensionless family. To see this, place the pulled-back source on the right of the same flat curl estimate and absorb the metric error. Integrating \((A-V)\cdot\operatorname{curl}A\) by parts gives zero since \(\operatorname{curl}(A-V)=0\) and \(A\) is normal on the wall. Therefore
\[
  \left|\int A\cdot Q\right|=\left|\int V\cdot Q\right|\le C\ell\|Q\|_2^2,\qquad
  2\mu_0\,\delta W\ \ge\
  (1-C\ell|\lambda_{\rm phys}|)\|Q\|_2^2
     +\mu_0\gamma p_{\rm hot}\|\operatorname{div}\xi\|_2^2 .
\]
This is the static adiabatic ideal-MHD energy principle with uniform pressure, no flow, a positive mass density, and a fixed perfectly conducting boundary. It gives a nonnegative Hessian and controls the magnetic and compression strains; displacements with both strains zero may remain neutral. The result concerns this rigid-wall ideal model. It supplies neither resistive-wall nor kinetic stability. [Bernstein, Frieman, Kruskal and Kulsrud, ideal MHD energy principle](https://doi.org/10.1098/rspa.1958.0023)

The harmonic state in N-279 already gave C1, frozen fixed-wall C3 and the static C4 equilibrium with barriers. Here the same conclusions hold for genuinely current-carrying interior fields on the exact vessel, at any uniform hot pressure, with matched rotation values on the two nearby sets. The N-220 strict local minima of magnetic strength and their compact guiding-centre pockets also persist at fixed \(\epsilon\) by \(C^2\) closeness and the positive energy relief on each pocket boundary. Choose an interior energy interval and a regular nonzero guiding-centre symplectic factor with margin before the perturbation. Conservation of energy and magnetic moment then retains an open set of static collisionless births. This does not establish global omnigeneity, a collisional thermal transport rate or a pulse-wide C2/C5 history.

There is a definite material-edge limitation. On the N-285 hot operating point, if this uniform pressure extends as the gas-side scalar and normal stress to the material, the neutrality and phase-packing assumptions of N-292 force over \(100\) MW/m² of gross one-way power where the operating allowance is \(600\) W/m². N-292 used harmonicity to infer constant pressure; here constant pressure is part of the exact force-free solution, so its kinetic wall estimate applies directly. Reflection can reduce deposited heat while leaving gross incidence. The field construction supplies no heat, fuel or net-electricity history. A cold low-pressure edge or a separate vacuum gap would require another equilibrium and boundary match. [Harmonic control, N-279](shaped-wall-isobaric-causal-burn.md) · [Protected operating point, N-285](shaped-wall-protected-pulse-performance.md) · [Wall assumptions and kinetic lower bound, N-292](shaped-wall-harmonic-pulse-wall-exclusion.md)
