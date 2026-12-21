# The two-band cold layer fails third reflection on a closed torus

| Field | Value |
| --- | --- |
| ID | N-451 |
| Kind | Third time derivative at the material, geometric obstruction and a partial repair |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 shaped guide, N-443 curvature identity, N-447 smooth two-band preparation, N-448 inertia cap |
| Requires | The final smooth N-447 initial layer with its given gas-side derivatives, constant initial common conservative BGK rate, no nuclear or radiative source in the layer, harmonic tangent launch field and zero electric field. Classical mixed derivatives and dominated moment differentiation through the indicated orders. |
| Produces | No third-order specular continuation with scalar C4 for this preparation on any smooth embedded torus. A quantitative condition on a replacement third normal derivative of stress. |
| Status | Lean checks the angular integration, anisotropy sign, parallel-surface algebra, integrated test and two-band moment inversion. Kinetic identification, surface calculus and topology are manuscript arguments. |
| Last updated | 21 December 2026 |

The final two-band preparation passes the first two time derivatives of reflection and scalar magnetic force balance. **It fails the third derivative of reflection on every closed toroidal wall** if the second force-balance derivative is retained. The failure holds even on an arbitrarily short classical pulse starting at ignition. Curvature enters through a surface equation, so increasing the machine size cannot make the equality exact at finite scale. [Initial layer](shaped-wall-grazing-notch.md) · [Lean reductions](../../PlasmaLean/Design/ThirdReflection.lean)

## What near-tangent velocities measure

Write \(z\) for inward distance, \(N=\nabla z\), \(L=\nabla_T N\), \(\kappa=\operatorname{tr}L=k+l\) for principal curvatures \(k,l\). Use \(f_i=\partial_t^i f|_0\), \(V=|v|\), \(u=\omega\cdot N\), \(w=rV/3\) and the pressure flux \(F=\sum_s\int wv f_s\,d^3p\). The matched target is \(M_s\), \(D=p_M-p>0\), and \(\nu_1=\partial_t\nu|_0\). Maxwell gives \(E_0=E_1=B_1=B_2=0\) in the collar and \(E_2=0\) at the wall since \(f_1\) there is zonal and even. Here \(B_0=H\).

The final N-447 profiles are constant in angle on an open band about \(u=0\). There the first two phase densities \(f_0,f_1\) are spatially uniform radial functions, since the angular corrections vanish on the band and the initial matched target and rate are constant. In that band
\[
 f_2=\nu_1(M_s-f_0)+\nu_0(M_{s,1}-f_1).
\]
Species counts and total energy have zero first derivatives throughout the layer, by the launch fluxes and the conservative mixture law. Thus \(M_{s,1}\) depends only on the first total momentum derivative, through a linear tilt. This tilt vanishes on the wall. Its normal derivative has no tangential component because the reflection-even slope of \(f_1\) is the N-447 slope \(S[f_1]\) with zero first vector moments at each radius. The remaining normal tilt is odd in \(u\).

In the third kinetic derivative the twice differentiated collision term is specular at the material, by the lower-order reflection conditions and the matched target's reflection symmetry. The field derivatives through second order vanish there. The wall value of \(f_2\) on this band is radial in momentum, though its amplitude can depend on position. Tangential streaming is reflection-even. The odd part of transport therefore forces
\[
             Vu\,(\partial_N\nu_1)(M_s-f_0)=0 .
\]
Use any nonzero pitch in the band and an isotropic tail radius where the initial warm background differs from the matched target. The different tail temperatures guarantee such radii. Hence \(\partial_N\nu_1=0\). The pressure equation gives \(p_{tt}=-\operatorname{div}F_1+\nu_1 D+\nu_0D_t\). Here \(D,D_t\) are spatially constant since the resting target pressure has zero first variation in tilt. Scalar C4 at second order requires \(\nabla p_{tt}=0\) because \(B_1=B_2=0\). Consequently
\[
                         \partial_N\operatorname{div} F_1=0.                 \tag{1}
\]
This calculation uses no prescribed third pressure derivative.

## The stress determined by the gas

Use \(R=\sum_s\int wv\otimes v f_{s,0}\,d^3p\). Its wall value is \(aI+bN\otimes N\) with constant \(a,b\). Put \(P=\operatorname{tr}R\), \(R_n=R_{NN}\). Then \(2b=3R_n-P\). With inertia measure \(d\eta=\gamma m f\,d^3p\) summed over species, \(P=\int V^4d\eta/3\), \(3p=\int V^2d\eta\). Cauchy–Schwarz gives \(3p^2\le P\int d\eta\). Also \(3w\le2K\) for kinetic energy \(K\), so \(3R_n\le 4cQ\) by specularity, \(V\le c\) and \(|u|\le1\). The wall data \(p\ge480652\) Pa, \(\int d\eta\le0.52\ {\rm kg/m^3}\), \(Q\le600\ {\rm W/m^2}\) imply \(b<-3\times10^{11}\ {\rm Pa\,m^2/s^2}\). The measured N-447 count permits a substantially smaller inertia cap. [Inertia and incidence](shaped-wall-angular-curvature-rigidity.md)

Extend tangent tensors by parallel translation along normal rays. The initial data give
\[
 R_{NN}=a+b-zb\kappa,\qquad R_{TT}=aI_T+z d,\quad
 d=b(\kappa I_T+2L)/4,\qquad R_{TN}=z^2 U/2 .
\]
Indeed the radial inflow is odd in the normal cosine with no preferred tangent direction, and the quadratic correction is odd in the normal cosine. Only the latter contributes mixed stress. For each angular factor \(A\) put \(g=A'/u\). The corrected condition is \(\int(1-u^2)g=0\) on \([-1,1]\). Integrating by parts gives \(\int u^2(1-u^2)g=\int(3u^2-1)A\), and the fourth tangent weight \(\int(1-u^2)^2g\) is its negative. The azimuthal second and fourth moments of a unit tangent direction are \(I_T/2\) and the three pairwise metric contractions divided by eight. Applying them to the N-447 even slope gives the displayed diagonal blocks. The magnetic part is odd in the tangential variables and drops out of those blocks.

At ignition \(F_1=-\operatorname{div}R+\alpha(z,y)N\times H-\nu_0F_0\), since magnetic rotation preserves the radial weight and the matched target is at rest. The summed magnetic prefactor is a constant times \((\int_0^z V_A(y,s)\,ds)/V_A(y,z)\), with \(V_A\) the parallel area ratio, because each radial shell's first moment has this same dependence. Thus \(\alpha(0)=0,\ \partial_N\alpha(0)=g_0\) constant. The last term has constant divergence. By the shellwise slope condition on \(f_1\), \(F_1=0\) and \((\partial_N F_1)_T=0\) at the material. Tangential divergence and Codazzi now give
\[
 U=-\operatorname{div}_T d+g_0N\times H=-3b\nabla_T\kappa/4+g_0N\times H .
\]
The surface divergence of \(N\times H\) vanishes by curl-freeness and \(N=\nabla z\). Thus \(\operatorname{div}_T U=-3b\Delta_T\kappa/4\).

For completeness, with \(L_z=L(I+zL)^{-1}\), the normal divergence of \(R\) is
\[
 -b\kappa + b(1-z\kappa)\operatorname{tr} L_z-z\,d:L_z
        +z^2\operatorname{div}_{T,z}U/2 .
\]
Take \(\partial_z^2+\kappa\partial_z\) at zero. The tangential part of \(F_1\) contributes zero to (1) since its value and first normal derivative vanish. The radial inflow term's divergence is constant and the magnetic term has zero normal component. Expanding \(L_z\) through \(z^2\) yields
\[
 \partial_N\operatorname{div}F_1
    =\tfrac b4\big[3\Delta_T\kappa-11\kappa(k-l)^2\big].                    \tag{2}
\]

## The integrated obstruction and the missing derivative

Multiply (2) by \(\kappa\) and integrate on the closed surface. By Green's identity (1) would imply
\[
 0=-\tfrac b4\left(3\int|\nabla_T\kappa|^2+11\int\kappa^2(k-l)^2\right).
\]
The bracket is strictly positive. Its vanishing would make \(\kappa\) constant. A compact surface immersed in Euclidean three-space cannot have identically zero mean curvature since its three coordinate functions would be harmonic and hence constant. For nonzero constant \(\kappa\), Gauss–Bonnet on a torus gives \(\int(k-l)^2=\kappa^2\,\mathrm{area}>0\). This proves the contradiction. It needs neither mean convexity nor the small-shaping limit.

A new term \(z^3G(y,p)/6\) in the initial gas with all radial counts and first moments zero leaves the lower compatibility tests intact after recomputing \(\nu_1\) by the N-447 pressure law. It changes the right side of (2) by \(-\sum_s\int w v_n^2G_s\,d^3p\). The required extra third normal derivative of \(R_{NN}\) is exactly the old right side of (2). In particular its integral against \(\kappa\) has the positive value above. Two normalized even zonal angular bumps with disjoint ordered absolute pitches away from grazing have different second moments. Their difference times a single radial bump supported inside a strictly occupied shell realizes this prescribed scalar by multiplication by a smooth function of position. The radial normalization uses the positive integral of \(wV^2\) against the bump. Compactness and the strict occupation margins allow a thinner collar. This construction solves (1) alone. Third reflection at other pitches and the magnetic force at the next order impose further conditions. The present exclusion applies to the specified two-band initial layer, with its fixed third normal stress derivative.
