# A self-consistent magnetic collar and its scalar-pressure obstruction

| Field | Value |
| --- | --- |
| ID | N-360 |
| Kind | Local nonlinear stationary Vlasov–Maxwell construction and scalar force test |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220 analytic material torus and guide, N-285 operating readouts, N-350 cold spectra, N-357 transverse wall trace and measured current derivative |
| Requires | A fixed analytic wall and nonvanishing analytic tangential magnetic trace with compatible normal curl, compact transverse momentum supports, specular reflection and collisionless transport for the construction |
| Produces | An exact, smooth stationary D/T/e Vlasov–Maxwell solution on a finite gas-side collar of the actual wall, with the N-357 material measurements. Positive curvature excludes scalar C4 for this solution and for the stated wider class of distributions. |
| Status | Nonlinear existence, global collar gluing, and the pressure identity are manuscript arguments. Lean checks the stream graph test, continuity and Ampère constraint propagation, curvature signs, and the quantitative force bound. |
| Last updated | 11 December 2026 |

The N-357 cold wall population admits its **own stationary magnetic field** in a gas-side collar of the actual N-220 torus. The field equals the original harmonic guide at the material. It changes in the normal direction as required by the current, while the charge density vanishes identically. All three material temperatures stay below \(0.1\) keV, gross incident charged power stays below \(600\ {\rm W/m^2}\), and the measured scalar pressure is \(480652.9902\) Pa. The construction satisfies the full stationary Vlasov and Maxwell equations throughout the collar.

This nonlinear repair **fails scalar force balance**. At a convex patch of the curved material the current vanishes, while the outward derivative of the measured scalar pressure is strictly negative. On a sufficiently weakly shaped original member its magnitude times the physical minor length exceeds \(432587\) Pa. The tensor momentum law still holds. The obstruction is precisely the extra identification of scalar trace pressure with the pressure in C4. [Cold wall data and prescribed-field current test](shaped-wall-transverse-wall-population.md) · [Original material and Neumann field](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## Continue the momentum graphs and the magnetic field together

Write \(W\) for the actual material, \(s\) for signed outward normal distance and \(y=(y^1,y^2)\) for local material coordinates. The gas lies at \(s<0\). The wall of N-220 is a finite analytic packet. Locally its harmonic guide is the gradient of a harmonic potential with homogeneous Neumann data. Analytic elliptic boundary regularity on an analytic boundary gives analytic wall values, independently of the potential's global periods. In particular the frame \(n,b=H/|H|,\tau=b\times n\) on the fixed compact wall is analytic. [Morrey on analytic elliptic boundary regularity](https://www.jstor.org/stable/2372831)

Use the full-number smooth density \(F(\lambda)\) from N-357, with \(\lambda=(u,w,z)\) the kinetic momentum in the material frame \((n,\tau,b)\). Its support is compact, avoids \(u=0\) by a positive margin, and is invariant under normal reflection and total reversal. Write \(d\nu=F(\lambda)d^3\lambda\). The construction below treats \(\nu\) as a fixed positive measure; it requires no analytic continuation of the compactly supported density.

For every label solve for a momentum \(U(x,\lambda)\) and a spatial density factor \(a(x,\lambda)\):
\[
    (U\cdot\nabla)U=e\,U\times B,\qquad
    \operatorname{div}(aU)=0,\qquad
    U|_W=u n+w\tau+z b,\quad a|_W=1 .                         \tag{1}
\]
Use number \(a\,d\nu/2\) at momentum \(U\) for each of D and T, and \(a\,d\nu\) at momentum \(-U\) for electrons. For \(D_i(U)=\sqrt{m_i^2+|U|^2/c^2}\), their common charge density is zero and their total current is
\[
 j=e\int a\,U\,\left(\frac{1}{2D_D(U)}+
              \frac{1}{2D_T(U)}+\frac{1}{D_e(U)}\right)d\nu .
 \tag{2}
\]
The sign in the last term includes both the electron charge and its reversed momentum. Equation (1) conserves \(|U|^2\) along each stream, so all three reciprocal masses are constant along it. Thus \(\operatorname{div}j=0\). Static Gauss and Faraday hold with \(E=0\).

Set \(\beta=B^\flat,\ \mathcal J=\iota_j{\rm vol}\) with the Euclidean orientation. In signed-distance coordinates the metric is \(ds^2+g_{ij}(s,y)dy^i dy^j\), and \(J=\sqrt{\det(g_{ij})}\). Evolve the two tangential Ampère equations and the magnetic divergence equation in \(s\):
\[
 \partial_s\beta_i=\partial_i\beta_s+\mu_0\mathcal J_{si},\qquad
 \partial_s(JB^s)=-\partial_i(JB^i),\qquad B|_W=H|_W .        \tag{3}
\]
Equations (1) are also explicitly solved for normal derivatives. In Cartesian vector components,
\(\partial_s U=[eU\times B-U^i\partial_iU]/U^s\), where \(U^s=U\cdot n\). In the continuity equation first write
\(\partial_s(JaU^s)+\partial_i(JaU^i)=0\); substitute this already known \(\partial_s U\) and the normal-coordinate metric derivatives before solving for \(\partial_s a\). There are only first tangential derivatives, depending linearly on the derivatives of the unknowns. All coefficients are analytic near the initial data since \(U^s=u\) is bounded away from zero. The opposite sign of \(u\) on one part of the support changes the time orientation of those rays and causes no singularity in the Cauchy system.

## Why this nonlinear system has a solution on a collar of positive width

Enclose the momentum support in the interiors of two disjoint compact rectangular boxes in \(u>0\) and \(u<0\), still a positive distance from grazing. Fix a sufficiently small bounded complex neighborhood of the two boxes. Take the graph unknowns in the Banach algebra of bounded holomorphic functions on that neighborhood with the supremum norm. Adjoin the three field components as ordinary finite-dimensional unknowns. Evaluation on real labels and integration against \(\nu\) are bounded maps. Division by \(U^s\) and the positive branches defining \(D_i^{-1}\) are analytic maps in an open ball about the initial profiles: the underlying real compact sets avoid zero, and one first shrinks the complex neighborhoods uniformly. Equation (2) is consequently an analytic map on this Banach space. Local analytic material coordinates and normal distance give analytic coefficients in (1)–(3).

The resulting Cauchy system is quasilinear of first order with a noncharacteristic analytic initial surface. One can invoke the abstract Cauchy–Kowalevski theorem on the scale of bounded holomorphic functions of \(y\): the restriction from tangential radius \(r\) to \(r'<r\) costs at most \(C/(r-r')\) per first derivative. Every difference of the quasilinear right-hand sides has at most one such loss, including the terms where a change of coefficient multiplies a derivative of an unknown. The label neighborhood stays fixed throughout. [Nishida's abstract Cauchy theorem](https://doi.org/10.4310/jdg/1214434231)

There is also a direct majorant argument. Subtract the analytic initial graph, so the unknown \(V\) has zero initial data and \(\partial_sV=C_0(s,y,V)+\sum_i C_i(s,y,V)\partial_i V\). The Taylor coefficients of all three analytic maps, with continuous multilinear operator norms for coefficients of powers of \(V\), have geometric bounds on smaller polydiscs. The positive coefficients of \(M/(1-(s+y^1+y^2+v)/R)\) dominate those bounds after increasing \(M\) and decreasing \(R>0\). Use the scalar majorant equation with this expression multiplied by \(1+\partial_1v+\partial_2v\) and initial \(v=0\). Its convergent scalar Cauchy–Kowalevski solution has nonnegative Taylor coefficients by recursion in the power of \(s\). The same recursion bounds the Banach norm of every coefficient of \(V\) by the corresponding scalar coefficient. This proves convergence and uniqueness of the analytic solution. It explains why smooth momentum cutoffs do not create a hidden analytic-data assumption: only their integrals enter an analytic right-hand side.

Reality follows by conjugation and uniqueness. On overlapping material charts the geometric system and the physical initial label frame agree, so uniqueness identifies the solutions on smaller overlapping collars. Compactness gives one strictly positive common thickness for this fixed vessel. No lower bound useful for reactor engineering follows from this analytic argument; the finite supports and transverse aperture may be extreme.

The remaining normal Ampère equation is a constraint. The \(s12\) component of \(d\mathcal J=0\) gives \(\partial_s\mathcal J_{12}=\partial_1\mathcal J_{s2}-\partial_2\mathcal J_{s1}\). Therefore
\[
  \partial_s(\partial_1\beta_2-\partial_2\beta_1-\mu_0\mathcal J_{12})=0 .
\]
At the wall the curl of the original guide is zero and the prescribed momentum law is even, so the constraint vanishes initially. It stays zero. All components of Ampère and magnetic divergence now hold with the same particle source (2).

## Reconstruct ordinary, smooth Vlasov distributions

For a smaller uniform collar, \(\lambda\mapsto U(x,\lambda)\) is \(C^1\)-close to the orthogonal label frame at the projected wall point. This follows from uniform holomorphic convergence on slightly smaller label neighborhoods and Cauchy's derivative estimate. On each convex box this closeness gives an injective map with invertible derivative, by integrating its derivative along the segment between any two labels. The images of the two boxes stay separated. Pushing \(a\,d\nu\) forward by this map gives a smooth density \(aF/|\det\partial_\lambda U|\) in physical momentum, extended by zero outside the images. The smooth compact support has a buffer to the box boundaries, so this last extension has all derivatives. The density \(a\) is positive by continuity from \(a=1\).

The phase-space transport property follows directly from (1). For a test \(\phi(x,p)\), its streaming derivative on a graph is \(U\cdot\nabla_x[\phi(x,U(x,\lambda))]\) by the chain rule and the equation for \(U\). Integration against \(a\,dx\,d\nu\) gives zero on compactly supported interior tests by \(\operatorname{div}(aU)=0\). This proves the stationary Vlasov equation first in weak form and therefore pointwise for the reconstructed smooth density. Multiplication by the reciprocal relativistic mass gives the physical velocity equation since this factor is a first integral. Momentum and charge reversal gives the electron equation.

Indeed \(a=|\det\partial_\lambda U|\) on these graphs. Differentiate the first equation of (1) in each label. Along a stream, the label derivative matrix is multiplied on the left by the skew magnetic rotation minus \(\nabla_xU\); the logarithmic derivative of its determinant is \(-\operatorname{div}U\). This is also the logarithmic derivative of \(a\), and both equal one at the wall before taking logarithms. Every occupied stream reaches the wall locally by uniform transversality. Hence the material occupation values propagate exactly and obey the N-357 Pauli ceiling. The wall distributions retain the same specularity, pressure and incidence for every finite time. The solution solves kinetic tensor momentum balance, and its self-field has the strictly positive second normal jet measured in N-357. The field and the populations are defined on the gas side of an open collar. Interior marked surfaces, fusion power and an extrapolation of that jet to a specified physical thickness are outside this local construction.

## Scalar pressure on a curved specular material

There is a separate local identity applicable to **any** smooth stationary Vlasov solution with \(E=0\) at a material point, the following trace conditions, and compact momentum support or sufficient moment and derivative decay. Let the actual species traces \(F_s\) be specular along a wall patch, vanish at all grazing momenta there, and be even under full momentum reversal at the tested point. Let \(K=D_Wn\) be the outward shape operator and \(\chi_s(p)=p\cdot v_s(p)/3\). For \(p_T=p-(p\cdot n)n,\ u=p\cdot n\) and \(p_{\rm sc}=\sum_s\int\chi_s F_s\,dp\), the one-sided derivative from the gas satisfies
\[
 \boxed{\displaystyle
   \partial_n p_{\rm sc}
   =-(\operatorname{tr}K)p_{\rm sc}
      -\sum_s\int\chi_sF_s\,\frac{p_T\cdot Kp_T}{u^2}\,dp .}       \tag{4}
\]

To derive (4), choose principal tangent vectors \(t_1,t_2\) at the point and extend them to a local orthonormal tangent frame with zero intrinsic connection there. Write \(w_i=p\cdot t_i\) and \(k_i\) for its two principal curvatures. At fixed *Cartesian* \(p\), varying position in direction \(t_i\) differentiates the wall law at fixed frame coordinates and also rotates its momentum arguments by \(k_i(w_i\partial_u-u\partial_{w_i})\). This is the Euclidean pair \(D_{t_i}n=k_i t_i,\ D_{t_i}t_i=-k_i n\) at the point. In the kinetic equation the tangential derivative is multiplied by \(-\chi_s w_i/u\) when solving for \(\chi_s\partial_n f_s\). The intrinsic derivative is even in \(u\) by specularity; its integral vanishes on the symmetric domains \(|u|>\epsilon\). The magnetic contribution also integrates to zero: the generator \((p\times B)\cdot\nabla_p\) preserves full reversal parity and \(\chi_s/u\) is odd. This requires parity of the trace only at the tested point. The radial weight \(\chi_s\) commutes with every rotation.

The remaining integral is minus the rotation of each momentum plane paired with \(w_i/u\). The rotation differentiates that ratio to \(-1-w_i^2/u^2\). This gives (4) by integration by parts, with the sign corresponding to positive outward curvature on a sphere. For a smooth specular trace vanishing on the grazing plane, \(\chi_sF_s=u^2h_s\) with smooth \(h_s\); the apparent poles have regular polynomial forms under integration, as proved in N-357. The derivation allows arbitrary tangential variation of the wall spectra and does not require a momentum gap or wall gyrotropy. [Grazing-regular integration by parts](shaped-wall-transverse-wall-population.md)

For general nonzero grazing values the exact necessary condition has a subtraction. Put \(G_s=\chi_sF_s\). The contribution in square brackets associated with the \(i\)-th curvature in \(-\partial_n p_{\rm sc}\) is
\[
 k_i\sum_s\int\left[G_s(u,w_1,w_2)
   +w_i^2\frac{G_s(u,w_1,w_2)-G_s(0,w_1,w_2)}{u^2}\right]dp .       \tag{5}
\]
Indeed, on each transverse plane the unsubtracted integrand is \(w_i^2\partial_u G_s/u-w_i\partial_{w_i}G_s\). Normal specularity makes the difference in (5) \(O(u^2)\) at grazing and compact support makes its \(u^{-2}\) tail integrable. Thus a nongyrotropic trace occupying the grazing plane can test its own curvature-weighted cancellation explicitly. An isotropic trace, for instance, gives zero for each rotation before integration by parts.

## Consequence on the actual wall and at finite times

A compact smooth bounded core has an open patch with both outward principal curvatures positive: maximize distance to an interior point and compare second derivatives with the enclosing sphere. On the N-220 wall in units of the minor length \(\ell\), the surface and its first two derivatives converge locally uniformly in the repeated coordinates to the unit circular cylinder. Its strongly curved principal direction therefore has \(k_1>0.9/\ell\) on sufficiently weak members. On the strictly elliptic patch \(k_2>0\) as well. Equations (1)–(3) give \(j=0\) at the material, while (4) gives
\[
            -\ell\,\partial_n p_{\rm sc}
            \ >\ 0.9p_{\rm sc}\ >\ 432587\ {\rm Pa}
\]
for the N-357 loading. The scalar magnetic force \(j\times B\) vanishes there. By continuity its discrepancy with \(\nabla p_{\rm sc}\) extends into the actual gas. Thus the exact nonlinear collar fails C4 on an open region. More generally a stationary full-reversal-even specular population with positive scalar pressure and zero grazing trace cannot meet scalar force balance at such a convex point, regardless of the magnitude of the smooth magnetic self-field. These statements leave room for an angular distribution with nonzero grazing values or asymmetric tangential flows, subject to its own kinetic and moment constraints. [Supporting-ball curvature argument](shaped-wall-kinetic-surface-stress.md)

Identity (4) is instantaneously valid for a smooth time-dependent solution when its material traces are specular on a time interval, fully reversal-even at the tested wall point and time, with the stated grazing zero, no normal electric force, and a reflection-even local source at the wall. On \(|u|>\epsilon\), the time derivative and each such source have zero scalar integral after division by \(u\); a tangential electric derivative is even in \(u\) and cancels likewise. Smoothness controls the actual \(\partial_n f_s\) when the cutoff is removed. This moment statement does not freeze the displacement current. To infer failure of a C4 law using \((\nabla\times B)\times B/\mu_0\) on a transient readout one must additionally identify its normal component there, for example through vanishing displacement current and the even material trace. The stationary collar satisfies this last hypothesis exactly. [Lean conservation, constraint propagation and curvature bounds](../../PlasmaLean/Design/AmpereCollarContinuation.lean)
