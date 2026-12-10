# Why the two planar momentum populations cannot stay in their prescribed form on the curved torus

| Field | Value |
| --- | --- |
| ID | N-335 |
| Kind | Collisionless kinetic obstruction for a curved diffuse pressure layer |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-231 full-orbit affine momenta, N-323 Jüttner cutoff tails, N-330 analytic curved interface, N-332 two-population kinetic pedestal |
| Dependency requirement | Full momentum support, two distinct fixed positive temperatures, separated affine momentum coordinates and an ordinary relativistic Lorentz force on an open collar |
| Produces | Separation of the two hot populations from their sum, necessary spatial and temporal symmetry equations, and a pointwise lower bound on the strain of any two orthonormal tangent directions |
| Status | Manuscript Vlasov and surface arguments. Lean proves the algebraic separation on massive momentum lines, the curvature identity and the numerical strain obstruction. |
| Last updated | 11 December 2026 |

The smooth planar equilibrium of N-332 cannot be transported unchanged around the third magnetic torus. **Even allowing the two populations to compensate each other, allowing arbitrary smooth shifts and weights, and evolving their tangent directions and electromagnetic fields in time, the prescribed distribution fails the collisionless Vlasov equation.** This occurs at each point of the weakly shaped wide interface: at least one physical momentum direction has a nonzero streaming residual. The obstruction also applies to any strictly positive homothetic dilation of that interface. It identifies a change required in the angular dependence of the hot distribution. It gives no lower bound on integrated heat loss or on the time before any operating limit is reached. [Two-momentum pedestal](shaped-wall-reflected-thermal-pedestal.md) · [Geometry of the curved interface](shaped-wall-uniform-tilted-collar.md)

## Separating two contributions in the actual Vlasov equation

Consider one massive charged species of charge \(q\ne0\). Set \(K(p)=\sqrt{m^2c^4+c^2|p|^2}-mc^2\), \(D=(K+mc^2)/c^2\), and \(v=p/D\). Let \(M_h,M_c\) be constant multiples of \(e^{-K/\Theta_h},e^{-K/\Theta_c}\) with \(0<\Theta_c<\Theta_h\). In a space-time neighborhood consider
\[
 f=M_h(p)\,[A_1(x,t)G_1(I_1)+A_2(x,t)G_2(I_2)]+A_c(x,t)M_c(p),
 \qquad I_i=a_i(x,t)+p\cdot X_i(x,t)/q .
\]
The smooth amplitudes are positive, and the two \(X_i\) are linearly independent. Use one-dimensional cutoff functions strictly monotone with one limiting value zero, the other one. Require faster-than-polynomial decay of the derivative and of the error from the limiting values at each end. N-332 has \(G_1=g_s,\ G_2=1-g_s\), with fixed species-dependent \(g_s\); its two weights are proportional to \(1,\kappa(x)\). These functions meet the hypotheses. Indeed \(g_s\) is obtained by convolving a compact-transition smooth step with independent projections of the other species' momenta. Each projected probability density has an exponentially bounded tail, by integrating \(e^{-\alpha|p|}\) over the projection plane and reducing \(\alpha>0\) slightly. Convolution preserves a smaller positive exponential rate. Convolving \(g'\) with a strictly positive density makes \(g_s'\) strictly signed everywhere because \(g'\) has that weak sign and has that strict sign on an interval. The proof also permits nonlinear reparametrizations of a single \(I_i\) when the composed cutoff retains these properties. [Full thermal spectrum and cutoff definition](shaped-wall-juttner-pedestal.md) · [One-dimensional Vlasov–Maxwell equilibria](https://arxiv.org/abs/1709.02659)

Use \(L=\partial_t+v\cdot\nabla_x+q(E+v\times B)\cdot\nabla_p\). For a hot term its streaming residual, multiplied by \(D/M_h\), is
\[
 R_i=A_iG_i'(I_i)\,[P_i(p)+D\,L_i(p)]
       +G_i(I_i)[p\cdot H_i+D\,\partial_t A_i],
\]
where
\[
\begin{split}
 P_i(p)&=q^{-1}\langle(\nabla X_i)p,p\rangle+
        p\cdot\nabla a_i+X_i\cdot(p\times B),\\
 L_i(p)&=\partial_t a_i+X_i\cdot E+q^{-1}p\cdot\partial_t X_i,\\
 H_i&=\nabla A_i-(q/\Theta_h)A_iE .
\end{split}
\]
The cold residual uses \(H_c=\nabla A_c-(q/\Theta_c)A_cE\), and is \((M_c/M_h)[p\cdot H_c+D\,\partial_t A_c]\). Suppose the **sum** vanishes for every \(p\) at the space-time point. Smoothness allows the same test when equality is initially given almost everywhere in momentum.

Fix one coordinate \(I_1\), at the value of any chosen test momentum. Pass through that momentum on an affine line where \(I_1\) stays constant and \(I_2\) tends to its empty tail. Independence of \(X_1,X_2\) supplies the required direction. On the line, \(R_2\) and the cold residual decay faster than every inverse power of its parameter. The latter uses \(\Theta_c<\Theta_h\). Orthogonally recenter the line and rescale. Then \(D\) is a constant multiple of \(\sqrt{k+s^2}\) with \(k>0\), and the first residual on the whole line is \(P(s)+\ell(s)\sqrt{k+s^2}\), where \(P\) has degree at most two and \(\ell\) degree at most one. Multiply by \(P-\ell\sqrt{k+s^2}\). The resulting polynomial tends to zero along the selected ray, so it is identically zero. The polynomial \(k+s^2\) has simple nonreal roots, hence cannot be a rational square (root multiplicities of a square are even, including for a ratio of polynomials). Consequently both \(P\) and \(\ell\) vanish identically. This argument is valid for either sign of the line by choosing its orientation. It proves \(R_1=0\) at the chosen momentum, with its polynomial and energy-multiple coefficients individually zero. Exchanging 1 and 2 gives the same for \(R_2\). [Lean polynomial and mass-shell argument](../../PlasmaLean/Design/KineticMomentumSymmetry.lean)

In each separated coefficient take a line through an arbitrary \(p\), now sending that population's *own* cutoff to its saturated end. The derivative term decays, and replacing \(G_i\) by 1 changes each coefficient by a rapidly decaying term. Thus the polynomial \(p\cdot H_i\) on this line tends to zero and vanishes identically, and the constant \(\partial_t A_i\) is zero. All test momenta being allowed, \(H_i=0\). Strictly signed \(G_i'\) now gives \(P_i=L_i=0\) for every \(p\). The remaining cold equation implies \(H_c=0,\ \partial_t A_c=0\) by taking \(p=0\) and then arbitrary \(p\). In particular the N-332 constant positive cold population forces \(E=0\). A spatially varying cold Boltzmann factor instead requires \(\nabla A_c=qA_cE/\Theta_c\).

## What the recovered directions must satisfy

The quadratic, linear and temporal parts of these two identities give, for each \(i\),
\[
 {\rm sym}\nabla X_i=0,\qquad
 \nabla a_i=-B\times X_i,\qquad
 \partial_t X_i=0,\qquad
 \partial_t a_i=-X_i\cdot E .
\]
These are the Euclidean Killing equation and the magnetic and electric compatibility conditions for a charged affine momentum. The derivation recovered them from the actual total distribution in an ordinary current-carrying region using arbitrary local \(E,B\). It does not need a vacuum magnetic well, a separate conservation hypothesis for either \(I_i\), or a stationary electromagnetic field. N-231 instead tested an individual full-particle first integral on the vacuum field. Higher-order momenta can obey different Killing-tensor equations. [N-231 full-particle obstruction](shaped-wall-orbit-momentum.md) · [Van Holten, covariant Hamiltonian dynamics](https://arxiv.org/abs/hep-th/0612216)

For additional geometric scope, a spatial Killing field on a connected Euclidean open set is \(X(x)=b+Wx\) for one constant skew matrix \(W\). This follows by differentiating the Killing equation and cycling the three second-derivative indices, which forces every second derivative to vanish. If \(|X|=1\) throughout the region, evaluating \(|X|^2\) on a line through a point gives quadratic coefficient \(|Wv|^2=0\) for every direction \(v\). Thus a unit Killing field is a translation. Two independent translations tangent to a surface over a patch force its normal to be constant there.

Even allowing nonunit directions has a global obstruction when both are tangent on an open patch of the same connected, closed, embedded *analytic torus*. Extend the two affine Killing fields to all of Euclidean space. Analytic continuation of their normal components on the torus makes both tangent on its whole surface. Their complete rigid motions preserve the bounded complementary region and fix its volume centroid. Both fields therefore rotate about that centroid. Two independent values on the patch require two nonparallel rotation axes. Their Lie bracket provides the third independent axis, so the connected rotation group preserving the surface contains \(SO(3)\). The sphere through a point away from the centroid is then a two-dimensional orbit, open as well as closed in the connected surface. It would be a sphere. The N-330 torus is analytic and compact and has positive genus. The same argument explains the utility of nonunit angular momenta on a straight periodic cylinder, whose Euclidean cover also admits translation along its axis. The conclusion on a compact torus applies to these two tangent generators; it imposes no such restriction on an unrelated first integral depending nonlinearly on all momentum components. [Original vessel symmetries](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md)

## A local numerical obstruction at the actual pressure surface

Take the third N-330 surface before dilation. Its principal curvature of larger absolute magnitude exceeds \(0.35\ {\rm m}^{-1}\) at every point for sufficiently weak shaping, by uniform \(C^2\) convergence to a cylinder of radius \(a\in(2.72,2.80)\) m. At dilation \(\lambda>0\) the corresponding bound is \(0.35/\lambda\). Let smooth orthonormal fields \(X_1,X_2\) span its tangent plane along the patch, and be orthonormal throughout their collar extension. Write the unit principal direction as \(h=c_1X_1+c_2X_2\), choose its unit normal \(n\), and set \(S_i={\rm sym}\nabla X_i\). The signed curvature in this direction satisfies
\[
          {\rm II}_n(h,h)=2\sum_{i=1}^2 c_i\, n\cdot S_i h .
\]
Indeed \(\sum_i c_i n\cdot\partial_h X_i={\rm II}_n(h,h)\), while the other half of the symmetric derivatives contributes \(\sum_{ij}c_ic_j X_j\cdot\partial_n X_i=0\). The normal derivative of an orthonormal frame has skew tangential coefficients regardless of its chosen extension. Cauchy–Schwarz now gives **\(\max_i |n\cdot S_i h|>0.12/\lambda\ {\rm m}^{-1}\)**. At this point the two recovered Killing equations cannot both hold even instantaneously. Corrections to the offsets and ordinary electric or magnetic forces enter lower momentum orders and cannot remove the contradiction, even when the frame and amplitudes are assigned time derivatives.

This measures a coefficient in the kinetic equation. Its conversion to a finite-time error in distributions, temperatures, gross power or reaction yield requires estimates for the occupied momenta. In particular a true kinetic evolution may depart smoothly from this functional form immediately while retaining small transport during the pulse. Angular dependence involving both tangent momenta at once, kinetic source terms, and actual nonequilibrium propagation each change the cancellation equation tested here. [Lean curvature bound](../../PlasmaLean/Design/KineticMomentumSymmetry.lean)
