# A graded hot rim matches the current and cubic pressure response

| Field | Value |
| --- | --- |
| ID | N-434 |
| Kind | Simultaneous kinetic, Maxwell and scalar-pressure derivatives on a smooth tritium transition |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-256 for the smooth accepted D–T channel, N-275 for the kinetic Maxwell model and local evolution, N-384 for the hot moment identities, N-432 for the hot pressure response and the graded-rim method |
| Requires | The nominal homogeneous 15 keV hot initial state on a plateau, an initially harmonic magnetic guide with zero electric field, smooth radial D and electron spectral changes, the actual cutoff D–T reaction and a freely chosen positive common laboratory BGK rate |
| Produces | On an adjoining smooth rim of the physical shaped vessel the true scalar pressure agrees with the nominal hot history through its third time derivative at launch. The first two time derivatives of the electric conduction current vanish there on the same state, including for gradients oblique to the magnetic guide. |
| Status | The geometric kinetic reduction, thermal covariance estimate, packet construction and two implicit calibrations are manuscript proofs. Lean checks the packet rank, spectral splitting, thermal and streaming pivots, local Jacobian and continuous calibration branch, spatial cancellation and positive rate formula. |
| Last updated | 11 December 2026 |

The graded rim can carry actual tritium while matching the hot pressure through **third order at ignition** and keeping **\(j(0)=j'(0)=j''(0)=0\)**. The construction uses positive complete distributions and allows the deuterium count to vary. Its deuterium corrections all lie above the upper incident cutoff for fusion, so their effect on the true reaction derivatives can be identified. An initially harmonic magnetic field remains unchanged through order four and the electric field vanishes through order three. These are time derivatives of one local Maxwell–kinetic evolution on the original shaped gas. A positive-time interval of exact pressure tracking is a stronger requirement. [Original pressure transition](shaped-wall-controlled-pressure-transition.md) · [Lean checks](../../PlasmaLean/Design/GradedCurrentResponse.lean)

## Spectra with one unassigned speed moment

Use \(c=1\) in the derivation and one consistent system of units for energy, pressure, time and charge. Restore \(c^2\) by multiplying the dimensionless mean-square speeds by \(c^2\), and interpreting the rest energies \(m_s\) below as \(m_sc^2\). Write \(w=\boldsymbol p\cdot\boldsymbol v/3,\ V=|\boldsymbol v|^2/3,\ K=E-m\). Choose a smooth scalar \(\sigma(x)\) vanishing on the exact hot plateau, and set the dimensionless tritium depletion \(s=\sigma^2\), uniformly small. The plateau may have a shaped boundary. Use zero bulk momentum and no initial ash, with initial counts per original \(n_0\)
\[
 N_T=1-s,\qquad N_D=1+y,\qquad N_e=2+y-s.
\]
Tritium has the full Jüttner shape \((1-s)n_0 M_{T,15}\). On the accepted incident region the D distribution is exactly \(n_0 M_{D,15}\), including where \(y\ne0\). The true number of initial events, all conditional birth moments, both losses, and the initial raw pressure production \(R=(1-s)S\) therefore scale by \(1-s\), where \(S=h'(0)\) is the nominal hot pressure slope. This uses the **individual incident momentum-energy cutoff** of N-256, in addition to its invariant-energy acceptance. [Accepted reaction](shaped-wall-collisional-thermal-burn.md) · [Kinetic model](shaped-wall-causal-burn.md)

Write \(v>0\) for the initial rate, \(k\) for its time derivative. In all expressions involving \(v\) as a scalar multiplier it denotes this rate. Set \(p=p_*=h(0)\) and \(P_M=p_*+sS/v\) via the total energy stock. The total count and \(P_M\) prescribe a unique initial target temperature \(\theta\), since at zero tilt \(P_M=n_0(4+2y-2s)\theta\). Let \(B_i=\int V_i f_i\) and \(L_i=\int w_i(1-|\boldsymbol v_i|^2)f_i\) for each species. Keep three sums at their hot reference values
\[
 A=\sum_i q_i B_i=A_h,\qquad
 \sum_i L_i=\sum_i L_{i,h},\qquad
 \sum_i (q_i^2/m_i^2)L_i=\sum_i(q_i^2/m_i^2)L_{i,h}.
\]
Consequently \(\sum_i\int w_i V_i f_i\) is constant. The last two constraints determine \(L_D,L_e\) uniquely once \(L_T\) is given, since \(m_D^{-2}\ne m_e^{-2}\). The first fixes \(B_e=B_D+B_T-A_h/e\), leaving \(B_D\) free. Here \(B_T=(1-s)B_{T,h}\).

Realize these assignments with five compact smooth radial packets for each of D and electrons. For example keep the D kinetic energy and raw scalar pressure moments at their original values and put the complementary required energy and pressure in the electrons. The five per-species moments are count, \(K,w,V,L\). In total energy \(E\) they span \(1,E,E^{-1},E^{-2},E^{-3}\), by \(3w=E-m^2/E,\ 3V=1-m^2/E^2,\ 3L=m^2/E-m^4/E^3\). Multiplying by \(E^3\) gives all polynomials through degree four. Hence any five distinct positive energies work as evaluation points. Sufficiently narrow unit-count packets there retain invertibility. Choose all D packets strictly above the 200 keV *incident momentum-energy* cutoff, in a fixed bounded open interval. Choose electron packets within a positive, strictly unfilled part of the hot distribution. The packet coefficients come from fixed linear systems and tend to zero at the plateau. The hot Jüttner density has a positive minimum on these compact supports, even on the rare D tail. Sufficiently small depletion preserves nonnegativity and the electron occupation bound everywhere. The admissible depletion may be extremely small. This argument supplies no minimum engineering width or fuel loss. [Radial spectral controls](shaped-wall-controlled-pressure-transition.md)

## Two current derivatives and a nonzero composition response

Let \(C_0=v(M-f)+{\cal R}(f)\) be the radial local kinetic source at ignition. Then \(f'=-\boldsymbol v\cdot\nabla f+C_0\), because the initial electric field vanishes and magnetic rotation annihilates radial data. Isotropy gives \(j'=-\nabla A=0\). For \(j''\), streaming of \(C_0\) gives \(-\nabla\sum q_i\int V_i C_{0,i}\). Magnetic rotation of the streaming dipole gives \(+\boldsymbol B\times\nabla\sum(q_i^2/m_i^2)L_i=0\). This follows from \(V_i/(\gamma_i m_i)=w_i/(\gamma_i^2 m_i^2)\). The BGK derivative on the odd streaming part has zero current. Its target tilt derivative vanishes because the initial total momentum derivative is \(-\nabla p=0\); its loss is \(-vj'=0\). Double streaming is even, and radial terms have zero vector moment. All these identities hold at oblique gradients on the curved guide.

Define the hot constants \(r_A=\sum_i q_i\int V_i{\cal R}_{i,h}\) and \(d_A\) by the vector moment of the reaction linearization on the streaming dipole,
\[
 \sum_i q_i\int \boldsymbol v_i\,D{\cal R}_i[-\boldsymbol v\cdot\nabla f]
      =d_A\nabla s .
\]
Inside acceptance only the T derivative contributes and equals \(n_0(\boldsymbol v_T\cdot\nabla s)M_{T,15}\). The D parent there is fixed hot. Rotational covariance gives this scalar coefficient, independent of position and of the packet changes. It includes both parental losses and the true charged daughter. Put \(A_M=\sum_i q_i\int V_i M_i\). The longitudinal condition is exactly
\[
 j''=-\nabla\{v(A_M-A_h)-s(r_A+d_A)\}=0 .
\]
The equality \(v(A_M-A_h)=s(r_A+d_A)\) is the first algebraic calibration. Holding the D count fixed would generally remove the needed parameter.

Here is a strict derivative with respect to \(y\) at \(s=y=0,v=1\). Put \(b_i(\theta)=\mathbb E_\theta|\boldsymbol v_i|^2/3\). At fixed matched pressure \(\partial_y\theta=-\theta/2\); hence
\[
 \frac{\partial_y A_M}{e n_0}
 =b_D-\frac\theta2(b_D'+b_T')+(\theta b_e'-b_e).
\]
All \(b_i'\ge0\) by monotonicity of speed in energy and the Gibbs covariance formula. Integrating \(\operatorname{div}_{p}(\boldsymbol v e^{-K/\theta})\) gives \(b_i=(\theta/3m_i)\mathbb E_\theta F\), \(F=2/\gamma+\gamma^{-3}\). Thus \(b_D\le15/1800000\) and \(\theta b_e'-b_e=\operatorname{Cov}(F,K)/(3m_e)\).

For the electron write \(x=K/15\) and \(y_e=15/m_e<0.03\). Its unnormalized density is \(x^{1/2}e^{-x}(1+y_ex)\sqrt{1+y_ex/2}\). The integral is less than one by bounding the last two factors by \(1+5y_ex/4+y_e^2x^2/4\) and taking ordinary gamma moments. Hence \(\Pr(0\le x\le1)>(2/3)e^{-1}>0.24\) and \(\Pr(2\le x\le3)>\sqrt2e^{-3}>0.07\). Across these two panels the energy differs by at least 15 keV; \(F\) decreases by at least \(3(15/512)\), since \(2/\gamma^2+3/\gamma^4>3\) through \(K=45\) keV. In the two-independent-draw covariance formula every other pair contributes nonpositively. The two orders of the selected pair cancel the factor \(1/2\). With \(m_e<512\) keV the displayed derivative of \(A_M/(en_0)\) is strictly less than \(-0.000006\) in units of \(c^2\). The electron relativistic correction provides the strict inequality. [Thermal density and moment estimates](shaped-wall-fuel-buffer-curvature.md)

## Calibrate the homogeneous pressure derivatives first

At each point, freeze its spatial data. Include the **full** reaction in the homogeneous pressure derivatives \(H_2=p''_{\rm hom}, H_3=p'''_{\rm hom}\), temporarily setting \(\nu''(0)=0\). The kinetic sources, target matching and these two quantities depend smoothly on \((s,y,v,k)\). Changing \(B_D\) with these four quantities fixed leaves both \(H_2,H_3\) unchanged. Indeed the species counts, total energy, zero momentum and raw pressure stay fixed. The homogeneous local target and source laws on the entire accepted D and T regions therefore have the same first derivatives. For second reaction derivatives the inputs there are the true \(f,f',f''\). The first energy and count derivatives are their reaction moments, which fix \(M'\); the accepted \(f''\) then follows from \(v(M'-f')+k(M-f)+D{\cal R}[f']\). These are independent of the D packets outside acceptance and of the electron shape at those fixed moments. Second derivatives of energy and counts use \(D{\cal R}[f']\). Thus the homogeneous matched pressure acceleration is independent as well. Variations of \(y,v\) **do** change the target, accepted BGK gain and subsequent reaction derivatives. Those variations remain in \(H_2,H_3\).

Impose the longitudinal equality above, \(H_2=h''(0)\) and \(H_3=h'''(0)\). At \(s=0\) they hold at \((y,v,k)=(0,1,0)\). In the coordinate order \(y,v,k\), their Jacobian is lower triangular at that point. The first pivot is \(\partial_y A_M\ne0\). Its \(v\)-derivative is zero because the target is the hot one there for every \(v\). For the homogeneous gas \(p'=\nu D+R\), \(D=P_M-p\), and at hot ignition \(M=f\), \(D=0\), \(D'_h<-1345\) Pa/s. The second pivot is \(D'_h\), since the initial \(f'\) and \(R'\) are independent of \(v\); the \(k\)-derivative of \(H_2\) is \(D=0\). In \(H_3\) the explicit \(2kD'\) gives the third pivot \(2D'_h\). Neither \(R''\) nor \(D''\) contains a \(k\)-dependence at the base, because its term in \(f''\) is \(k(M-f)=0\). The implicit function theorem gives smooth functions \(y(s),v(s),k(s)\) with the given hot initial values and positive rate \(v(s)\). The count correction \(y(s)\) may have either sign. The matched first derivative at every point is \(p'=v(sS/v)+(1-s)S=S\). [Hot pressure-response derivative](shaped-wall-controlled-pressure-transition.md)

## Correct the true cubic pressure on the curved gas

Use \(F=\sum_i\int w_i\boldsymbol v_i f_i\) and \(W(s)=\sum_i\int w_i V_i C_{0,i}\). The initial \(F\) vanishes and \(F'=-\nabla\sum_i\int w_i V_i f_i=0\), so the full \(p''=H_2\). Since the initial \(\sum_i\int w_iV_i f_i\) is fixed, the function \(W\) is already prescribed by the calibrated targets, rate and \((1-s)\) times the hot reaction. Repeating the vector-moment differentiation with \(w_i\boldsymbol v_i\) gives
\[
 F''=-\nabla W(s)+\boldsymbol B\times\nabla G(s)+d_w\nabla s .
\]
Here \(G=\sum_i q_i\int w_i V_i f_i/(\gamma_i m_i)\); \(d_w\) is the constant analogue of \(d_A\) with the pressure-flux observable. The odd BGK gain again has zero tilt response and the odd loss vanishes since \(F'=0\). The magnetic term has zero divergence because \(\operatorname{curl}\boldsymbol B=0\). An arbitrary harmonic field on the original shaped domain suffices.

In \(R''\), the sole spatial correction to its frozen value is \(r_T\Delta s\) for a fixed scalar \(r_T\). To verify this differentiate the bilinear parent reaction twice under its compact acceptance. The D streaming perturbation and its spatial derivatives vanish throughout acceptance. The cross product of the two odd first derivatives therefore vanishes. Odd-even contributions vanish by simultaneous momentum reversal. The even double-streaming part of the T second derivative is \(-n_0v_{T,i}v_{T,j}M_{T,15}\partial_{ij}s\); the isotropic kernel integrated against the hot D law contracts the Hessian to its trace. The reaction derivative on an odd first perturbation is itself odd, as is magnetic rotation of that perturbation. This accounts for the streaming corrections in both parental second derivatives. Isotropic conditional CM emission and the actual parent removals enter \(r_T\).

The spatial correction to species count acceleration is \(\Delta B_i\); the correction to kinetic energy acceleration is \(\Delta\sum_i\int K_iV_i f_i=-\sum_i m_i\Delta B_i\). Indeed \(K_i V_i=w_i-m_iV_i\) and \(p\) is spatially constant. First derivatives of counts and energy have no streaming correction. The total initial momentum derivative vanishes. At zero tilt the derivatives of the matched pressure with respect to energy and species count are \(1/\bar c\) and \(\theta-u_i/\bar c\), where \(u_i\) is the species mean target energy and \(\bar c\) is the count-weighted heat capacity. It follows that the full spatial correction to \(P_M''\) is
\[
 k_D(s)\Delta B_D+k_T(s)\Delta B_T,\qquad
 k_i=2\theta-(m_i+u_i+m_e+u_e)/\bar c\quad (i=D,T).
\]
The electron coefficient was combined using \(B_e=B_D+B_T-A_h/e\). The initial alpha has no spatial count acceleration beyond its homogeneous value. At the base \(\bar c<1.56\), so \(k_D<0\) on a neighborhood, with a strict rest-energy margin.

Collecting terms in \(p'''=-\operatorname{div}F''+vD''+2kD'+\nu''D+R''\), its excess above \(H_3\) is exactly
\[
 \big[W'-d_w+r_T-v k_T B_{T,h}+v k_D B_D'\big]\Delta s
 +\big[W''+v k_D B_D''\big]|\nabla s|^2+\nu''(0,x)sS/v .
\]
Primes on functions of \(s\) here denote composition derivatives. This uses \(p''=H_2\), so no spatial \(p''\) remains in \(D''\). First select the remaining D speed moment by integrating
\[
 B_D'(s)=-[W'(s)-d_w+r_T-v(s)k_T(s)B_{T,h}]/[v(s)k_D(s)],
 \qquad B_D(0)=B_{D,h}.
\]
Its assigned variation is smooth and arbitrarily small as the depletion shrinks, so the earlier packet system realizes it on the full profile. Put \(J(s)=W''+v k_D B_D''\) and prescribe
\[
 l(x)=\nu''(0,x)=-4v(s)J(s)|\nabla\sigma(x)|^2/S .
\]
Then \(|\nabla s|^2=4s|\nabla\sigma|^2\) gives \(p'''=h'''(0)\) pointwise, also on the zero plateau. The formula extends across an arbitrarily flat start without division by a vanishing depletion. A smooth nonnegative \(\sigma\) zero on the plateau can be used to make the rate exactly nominal throughout that plateau. A positive temporal extension for prescribed \(v,k,l\) is \(v\exp[(k/v)t+(l/v-(k/v)^2)t^2/2]\).

Take smooth interior data on the actual shaped gas, and use the ordinary local Maxwell–kinetic evolution with that prescribed rate. For example the grading may have smooth support away from the material, with homogeneous nominal data near the wall. On such collars the homogeneous radial solution gives the local specular continuation for a short time by domain of dependence. No wall power bound is claimed for that illustrative loading. At ignition the charge and current vanish, \(E=0\) and \(\operatorname{curl}B=0\). Maxwell gives \(E'=B'=0\), then \(E''=0\) from \(j'=0\), and \(E'''=0\) from \(j''=0\); Faraday gives \(B^{(1)},\ldots,B^{(4)}=0\). Charge conservation gives zero charge derivatives through order three. Thus using the initial prescribed harmonic guide in the preceding moment differentiations is consistent with the actual coupled evolution. The scalar static equation \(\nabla p=(\operatorname{curl}B)\times B/\mu_0\) has matching time derivatives through cubic order on the graded rim. The conduction current calculation reaches second order; Maxwell’s displacement current would also enter an attempt to extend its cancellation to cubic order. Exact equilibrium on an open time interval, extension across the zero-response set to a substantially depleted buffer, and material operating data still require a common-state construction. [Local evolution and causal comparison](shaped-wall-causal-burn.md) · [Pressure and current calculations in Lean](../../PlasmaLean/Design/GradedCurrentResponse.lean)
