# Grazing launch jets and spherical meridian holonomy

| Field | Value |
|---|---|
| ID | N-375 |
| Kind | Finite-pulse kinetic obstruction for a class of initial preparations |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 and N-265 analytic geometry and weak-shaping estimates, N-355 transverse strength variation, N-366 short magnetic returns, N-369 repaired angular populations, N-373 second boundary compatibility |
| Requires | A smooth one-sided specular kinetic history through grazing for a positive time, a static analytic tangent guide trace, zero electric field and no kinetic source in the exterior gas collar, and a separated launch angular profile on an open momentum band for one charged species |
| Produces | At constant grazing value every positive-order launch pitch derivative vanishes under the stated analytic sampling hypotheses. Every fixed nonconstant normal-dependent analytic angular law fails on all sufficiently weak original members. This includes positive mixtures of arbitrarily many repaired lobes. |
| Status | Manuscript geometric and kinetic proof, with compiled Lean checks of the jet transport algebra, positive-arc propagation, analytic sampling, meridian reflection, shape-limit implication and lobe moment. The weak-shaping threshold is unevaluated. |
| Last updated | 11 December 2026 |

A class of wall preparations with low measured incidence cannot serve as the initial state of even a short smooth collisionless pulse. The preparation may have a positive population in every direction and the later state may develop arbitrary angular complexity. For a fixed analytic law depending on position through the material normal, the original sufficiently weakly shaped torus permits only an isotropic angular law at launch. One populated momentum band of one charged species suffices to test a proposed preparation; the theorem imposes no assertion on unrelated shells or on a fully unrestricted kinetic plasma. [Original operating family](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Earlier two-lobe launch obstruction](shaped-wall-resonant-grazing-launch.md)

## The launch data and the quantifiers

Let \(n\) be the material outward normal, \(v\) a unit tangent, \(u\) the signed normal pitch and \(\omega=\sqrt{1-u^2}v+un\). For a species of fixed nonzero charge \(q\) suppose that over an open interval of momentum magnitudes \(P>0\) its actual material law at time zero is
\[
 f(0,x,P,\omega)=C(P)+A(P)H(x,v,u),\qquad A(P)>0 .
\]
The additive radial term is spatially homogeneous. Each shell has its own speed \(V(P)>0\) and magnetic coefficient \(g=q/P\). Because \(P\) is conserved in the electric-field-free problem, one can subtract \(C(P)\) and divide by \(A(P)\) shell by shell. These operations impose no relation on velocities at different momenta or on future values of the angular law. Specularity makes the launch even in \(u\). For the smooth-jet statements set \(H_m(x,v)=\partial_u^m H(x,v,0)/m!\).

There are two results.

* **Constant grazing value.** Fix one analytic member of the original family with the geometric tests below. If \(H_0\) is constant on its unit tangent bundle and the coefficients \(H_m\) being tested are real analytic there, all those successive positive-order coefficients vanish. They may depend on the full wall position. If the launch law is also analytic in pitch on the connected signed-pitch interval including zero, it is constant on the full direction sphere at each sampled momentum. Finite-degree angular laws satisfy this pitch hypothesis. The same proof through a specified order needs only the corresponding finite smoothness and analyticity of the launch coefficients through that order.
* **A fixed law of the normal.** Fix a template \(H(x,v,u)=\mathcal H(n(x),v,u)\) on the unit sphere frame bundle, independent of the shaping parameter. Assume its two leading launch jets are real analytic in the frame variables. If \(\mathcal H_0\) is nonconstant, there is an \(\epsilon_*(\mathcal H)>0\) such that no member with \(0<\epsilon<\epsilon_*(\mathcal H)\) admits this smooth launch. If \(\mathcal H_0\) is constant, the preceding result applies on each member meeting the geometric tests. In particular, with all the stated analyticity, any fixed nonisotropic template fails for sufficiently weak shaping.

The pulse duration may be arbitrarily small and positive. The argument uses specularity and kinetic transport at neighboring times, including one-sided derivatives at launch. A prescribed instantaneous distribution can still obey all the algebraic wall readouts. The shape threshold in the second statement can depend on the template; angular laws adjusted separately on each member require their own estimates. The proofs below keep the physical dilation and the nonzero field normalization fixed in taking the shape limit.

## A regular resonance in every momentum band

Use the notation on the unit tangent bundle \(UW\)
\[
 Jv=n\times v,\quad X=\text{horizontal derivative along }v,\quad
 Y=\text{horizontal derivative along }Jv,\quad Z=\partial_{\arg v},\quad
 k=\mathrm{II}(v,v),\quad b=B\cdot Jv,\quad a=k+gb .
\]
Here \(B\) is the static material guide. Define \(F=bXk-kXb\). At an exact resonance \(g=-k/b\) with \(b\ne0\), \(Xa=F/b\) with the derivative taken at **fixed** \(g\).

On the actual torus \(F\) is a nonzero analytic function. To see this take \(v=\widehat b=B/|B|\). Then \(b=0\) and \(Xb=\langle\nabla_{\widehat b}B,J\widehat b\rangle=\partial_{J\widehat b}|B|\), since the wall trace is a surface gradient. This transverse derivative is nonzero on an open part of the N-355 potential-circle patch. The scalar \(k(x,\widehat b)\) is analytic and nonzero somewhere because the embedded wall has a strictly elliptic point. Its nonzero set is dense, so the two factors give a witness for \(F\ne0\). [Variation of strength at fixed surface potential](shaped-wall-paired-grazing.md) · [Curvature of the physical wall](shaped-wall-convex-angular-pressure.md)

For every open physical band of \(g\), the set \(U=\{b\ne0:-k/b\text{ belongs to the band}\}\) is nonempty and open. Indeed there is negative curvature in the guide direction at some wall point and positive curvature in a transverse direction there. At \(\pm\widehat b\), \(a<0\) for every \(g\). Select the sign of the positive-curvature direction to make \(gb\ge0\). A root between them cannot have \(b=0\). Alternatively, Gauss–Bonnet and the strictly elliptic patch give an open hyperbolic patch. Choose a point there with \(k(x,\widehat b)\ne0\) by analyticity. The signs of the positive and negative principal directions can be chosen separately to keep the corresponding signs of \(a\). Neither \(\pm\widehat b\) can then be a root. The nonzero set of \(F\) meets \(U\) in a nonempty open set. At each of these phase points the selected momentum is physically occupied, \(a=0\) and \(Xa\ne0\). In particular \(a\) takes positive values arbitrarily close on the same shell. This argument makes no assertion that every point is resonant on a single shell. [Momentum-band elimination on the actual wall](shaped-wall-resonant-grazing-launch.md)

## What a short reflection does to the tangential azimuth

Fix one shell. Parameterize trajectories by physical arclength \(s\), with \(dx/ds=\omega\), \(d\omega/ds=g\omega\times B\) and \(dt/ds=1/V(P)\). At \(a>0\), launch into the gas with \(\omega=\sqrt{1-u^2}v-un\) and \(u>0\). The next return has length \(\Delta=2u/a+O(u^2)\) and normal pitch
\[
 u'=u+\frac{2Xa}{3a^2}u^2+O(u^3).
\]
For an azimuth-dependent trace one also needs the outgoing unit tangent \(v'\). The Lorentz direction increment to first order is \(\Delta gb\,n\), since \(B\) and \(v\) are tangent at launch. Removing the outgoing normal component and accounting for the incoming one gives, in ambient coordinates,
\[
 v'-v=(\Delta gb-2u)n+O(u^2)=-\Delta k\,n+O(u^2).
\]
The change of the endpoint normal contributes only \(O(u^2)\) when multiplied by its pitch; both unit tangential normalizations equal \(1+O(u^2)\). The displayed normal derivative is exactly the ambient derivative of a parallel unit tangent along the wall geodesic. Thus on \(UW\), \((x',v')\) advances by \(\Delta X+O(u^2)\) in any local chart. Its physical time advances by \(\Delta/V(P)\). These are local expansions on the open set \(a>0\), so this proof never assumes a Taylor remainder uniform down to \(a=0\). [Short-return length and pitch proof](shaped-wall-glancing-pitch-rigidity.md)

At an interior time, write \(h_m(t,x,v;P)\) for the normalized trace coefficient. If the grazing value is constant at launch, it stays constant on that shell by \((V(P)^{-1}\partial_t+X)h_0=0\) and completeness of the compact wall geodesic flow. Subtract that constant. Suppose the lower positive-order coefficients already vanish on the positive-acceleration spacetime set of this shell. Compare the values at the two ends of the regular flight. The leading \(u^m\) terms cancel. At order \(u^{m+1}\) the change of \(h_m\) is \(\Delta D h_m\) with \(D=V(P)^{-1}\partial_t+X\). The change in \((u'/u)^m\) contributes \(2m(Xa)u/(3a^2)\). The next Taylor coefficient, if retained, has the same value on both sides to this order; specular odd coefficients vanish in signed pitch. The resulting identity is
\[
                     3a D h_m+m(Xa)h_m=0\qquad(a>0).                 \tag{1}
\]
Only ordinary gas-side positive-acceleration flights enter the comparison. Extending (1) by smoothness to the launch endpoint uses one-sided time derivatives; the trace itself need not keep its launch analytical form. The unrestricted tangential azimuth is included in \(X\).

## Determining and propagating the jets

Assume all lower jets vanish on \(a>0\) throughout the history, for every occupation-band shell. Approach each regular resonance above from \(a>0\) on its own shell and use (1) at launch. The smooth derivatives ensure that \(aD h_m\) tends to zero while \(Xa\ne0\). Hence its launch value is zero. Because the normalized launch coefficient is the same \(H_m(x,v)\) throughout the radial interval, these separate observations show \(H_m=0\) on an open subset of \(UW\). Real analytic continuation on the connected wall unit tangent bundle gives \(H_m=0\) everywhere at launch. One may use the connected analytic covering in wall angles and tangent azimuth used for N-373. Future coefficients and derivatives in time enter no analytic continuation.

To close the induction, propagate this initial zero **separately on each shell**. Along the spacetime geodesic \((t_0+s/V(P),\exp(sX)(x_0,v_0))\), (1) implies
\[
                    \frac{d}{ds}\,[h_m^3\,a^m]=0\qquad(a>0).
\]
For a point with \(a>0\), follow that characteristic backwards through the connected positive portion terminating there. Its earlier endpoint is either the launch time or a zero of \(a\). At launch the jet is zero. At a zero of \(a\) the product tends to zero by boundedness of the smooth jet and \(m>0\). Therefore the jet is zero throughout that positive portion. This establishes the induction hypothesis for the next order. Points of negative acceleration require no reflected-flight extension. With a smooth classical history this proves flatness to every order. Analyticity at zero and on the connected interval \(-1<u<1\) gives the claimed full-shell isotropy; continuity supplies the two signed normal endpoints. Smooth nonanalytic functions can be flat at \(u=0\). [Analytic pitch identity](../../PlasmaLean/Design/GlancingPitchRigidity.lean) · [Weighted characteristic and sampling checks](../../PlasmaLean/Design/GrazingLaunchHolonomy.lean)

## The round-cylinder limit tests the grazing value

For a general grazing value use N-373 before (1). Multiplying its second compatibility at \(a=0\) by \(b\), eliminating \(g\), and analytically continuing the **launch** data gives on the entire actual \(UW\)
\[
 2F H_2+bkXH_0+(bZk-kZb)YH_0-(bYk-kYb)ZH_0=0.                    \tag{2}
\]
This distinction matters for the limit. An exact cylinder can have no open set of regular physical resonances at a particular momentum. Equation (2) has already been established on each physical, nonzero-shaping torus, before passing to any limit.

Fix a macroscopic toroidal longitude \(\phi\). In the rotating Euclidean frame the weakly shaped local wall converges to a round cylinder of radius \(\ell\), with constant axial guide \(B=B_0 e_\phi\), \(B_0>0\). Write \(\tau=n\times e_\phi\), \(v=c e_\phi+s\tau\), \(Jv=c\tau-s e_\phi\), \(c^2+s^2=1\). Here \(s\) denotes the meridional direction component. One has \(k=s^2/\ell,\ b=-B_0s,\ Zk=2sc/\ell,\ Zb=-B_0c\). All intrinsic horizontal derivatives of \(k\) and \(b\) vanish in this cylinder frame. Dividing the surviving terms in (2) by \(b\ne0\) gives
\[
       \frac{s^2}{\ell} X\mathcal H_0+\frac{sc}{\ell}Y\mathcal H_0
       =\frac{s}{\ell}\nabla^{\rm hor}_{\tau}\mathcal H_0=0 .
\]
The division is used only for \(s\ne0\), and continuity yields the horizontal identity for every direction. The original graph and guide converge with the finite spatial derivatives used in (2), uniformly over fast phase. This follows from the fixed finite wall expansion and the one-cell elliptic estimates in construction coordinates; recentering at any chosen \(\phi\) is a Euclidean rigid motion. The macro-frame rotation per unit axial length is \(O(1/N)\). Hence (2) converges pointwise at each chosen \((\phi,\theta,c,s)\) for a fixed \(\mathcal H\). This is convergence of actual wall residuals, independent of any common bound on derivatives of candidate kinetic histories. [Wall expansion and uniform one-cell estimates](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Material frame and curvature](shaped-wall-gyrotropic-wall-compatibility.md)

Around the limiting cylinder, \(n\) traces the great meridian at longitude \(\phi\) on the sphere of normals. The direction \(e_\phi\) is constant and \(d\tau/d\theta=-n\). Thus \((c e_\phi+s\tau)\) is parallel transported on that sphere when \(c,s\) stay fixed. Constancy along \(\nabla_\tau^{\rm hor}\) amounts to invariance under parallel transport along every such meridian. In fixed laboratory angle coordinates on the horizontal tangent planes at the two poles, north-to-south parallel transport sends \(\alpha\) to \(2\phi+\pi-\alpha\): the horizontal meridian vector reverses and \(e_\phi\) stays fixed. If \(N,S\) denote the pole values of the template, \(N(\alpha)=S(2\phi+\pi-\alpha)\) for all \(\phi,\alpha\). Varying \(\phi\) at fixed \(\alpha\) makes both functions the same constant. Every unit tangent frame elsewhere is parallel transported from a pole along its meridian. Therefore \(\mathcal H_0\) is constant on the whole sphere frame bundle.

If \(\mathcal H_0\) is nonconstant, the contrapositive supplies at least one cylinder frame with \(s\ne0\) and a nonzero limiting residual. At that frame continuity gives a genuine positive weak-shaping neighborhood in which the actual residual is nonzero. This excludes the given template there. Rotations of one fixed smooth template by arbitrary laboratory rotations also admit a common neighborhood: a sequence violating uniformity has a convergent subsequence of rotations, the rotated jets converge in the needed finite norms, and the limiting rotated template remains nonconstant. A quantitative threshold has not been computed. The constant-grazing result needs no comparison with a limiting cylinder once the actual member passes the resonance and transversality tests.

## Positive lobe mixtures at launch

Take any fixed analytic angular template formed by nonnegative weighted tangent-axis lobes, with finite sums or an angular measure whose integral gives the stated analytic template. The weights may vary with \(n\). For an active tangent unit axis \(a\), the repaired lobe of order \(L\ge1\) is
\[
 B_L(y)=y^{2L}[1+A(1-y^2)],\qquad A=L(2L+3),\qquad y=\omega\cdot a .
\]
The contribution to the second pitch coefficient is \(-y B_L'(y)/2\) at \(y=v\cdot a\). Averaging \(v\) uniformly in tangent azimuth makes \(y\) a cosine, whatever the axis. Set \(M_L=\binom{2L}{L}4^{-L}>0\). As \((2L+2)M_{L+1}=(2L+1)M_L\), the average is
\[
 -L(1+A)M_L+(L+1)A M_{L+1}
       =\tfrac12 L(2L+1)M_L>0 .
\]
Consequently a nonempty positive mixture, with positive total weight at any normal, cannot have \(H_2\) identically zero. Different positive orders may be mixed if differentiation and averaging under the weight measure are justified. With nonconstant grazing value the cylinder test applies; with constant grazing value the actual member's second-jet test already gives the contradiction. Pure original lobes \(y^{2L}\) likewise have mean second coefficient \(-LM_L<0\). An additive spatially homogeneous isotropic background contributes zero to \(H_2\). For a finite prescribed collection of distinct angular profiles on several bands, take the minimum of their finitely many sufficient shape thresholds. Applying a single uniform threshold to an unbounded collection of independently changing profiles would need further estimates. The result includes a uniform continuum of tangent axes and exact finite angular quadratures even when their grazing value is a strictly positive constant. Opposite-sign contributions from different lobe shapes can cancel at order two; the higher-jet result then still tests a fixed full pitch-analytic template. [Original and repaired distributions](shaped-wall-rotation-orbits.md)

The theorem rules out these smooth launches as candidates for an entire operating gate. It does not settle unrestricted moment-dependent loadings, nonanalytic angular profiles flat at grazing, collision operators in the exterior layer, or weaker solution concepts with singular glancing traces.

## Verification

The Lean module checks the differentiated return comparison, analytic sampling on a connected cover, integer-weight conservation and the mean-value theorem on a positive arc, induction across shell families, meridian reduction, the pole-angle identity, the weak-neighborhood implication, and the sine-moment recurrence for the repaired lobe and positive integration over arbitrary lobe measures. The module builds without warnings. All 18 theorems passed the axiom audit using only standard Lean/Mathlib axioms. The curved flight, limiting geometry, and the identification of the sampled open set are the manuscript arguments given above and in N-373. [Lean module](../../PlasmaLean/Design/GrazingLaunchHolonomy.lean)
