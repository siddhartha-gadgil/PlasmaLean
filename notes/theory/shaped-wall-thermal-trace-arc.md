# A positive thermal layer with a rotating field and exact scalar trace pressure

| Field | Value |
| --- | --- |
| ID | N-344 |
| Kind | Inverse kinetic construction with a prescribed pair of magnetic field vectors |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-296 kinetic pressure and fourth-moment identities, N-328 species thermometry, N-330 tilted field data, N-332 local frame, N-337 planar ideal energy, N-343 straight trace-balanced comparison |
| Dependency requirement | The actual inner and outer magnetic vectors frozen at a point of a sufficiently weak N-330 interface, a freely chosen finite planar width and two rigid specular cuts |
| Produces | An exact relativistic D/T/e Vlasov–Maxwell layer with the prescribed field directions, an occupied hot core, cold outer cut, balanced laboratory trace pressure, nonzero tangential stress anisotropy and scalar ideal energy minimization |
| Status | Manuscript construction of the kinetic distributions, moments, circular path and ideal equilibrium. Lean checks the circle jets, smoothing inverse, Fourier correction, positivity criterion and thermal margins. The required width has no evaluated upper bound. |
| Last updated | 11 December 2026 |

The field can rotate through the prescribed N-330 angle while its ordinary D/T/e current supports **exactly the pressure measured by the trace of the kinetic momentum flux**. Each hot species is a true relativistic Jüttner distribution multiplied by an everywhere-positive polynomial in its two conserved tangential momenta. The density and charge balances hold pointwise. On an open part of the finite slab every species exceeds its nominal number density and 15 keV pressure temperature. The cold outer cut has all three species below **0.002 keV** and total one-way kinetic heat below **0.02 W/m²**. This construction concerns the frozen tangent geometry, with an auxiliary hot inner cut. The tangential stresses differ even though their sum gives the correct scalar thermometry. [Tilted endpoints](shaped-wall-reflected-thermal-pedestal.md) · [Earlier affine current with isotropic tensor](shaped-wall-affine-thermal-current.md)

The straight field orbit of N-343 uses its transverse anisotropy to close the scalar trace equation. Here the direction of the field itself follows an arc between two specified vectors. [Straight trace-balanced equilibrium](shaped-wall-trace-thermal-equilibrium.md)

## A rotating mechanical orbit determined by the two fields

Use SI numerical coordinates below, with a reference radius of 1 T in the rescaled potential plane. Fix the oriented slab normal \(n\), and set \(U_\pm=-n\times B_\pm\). The N-330 data have \(0<\alpha=\angle(U_-,U_+)<\pi/2\), \(|U_+|^2-|U_-|^2=2\mu p_h\), \(p_h=480652.9902\) Pa and \(\mu p_h<0.605\ {\rm T}^2\). In the cylindrical limit the interior field is 5 T and the outer field has both an axial component above 4.89 T and a nonzero meridional component. The strict inequalities \(|U_-|^2>24\ {\rm T}^2,\ |U_+|<5.12\ {\rm T}\) persist on sufficiently weak shaped members. The construction uses the actual local \(U_\pm\). [N-330 field data](shaped-wall-uniform-tilted-collar.md)

Put physical normal distance \(x=Lt\) and vector potential \(A(x)=L a(t)\). Choose the orientation and origin of \(\theta\) on the unit circle \(a=(\cos\theta,\sin\theta)\) so its positively oriented unit tangents at \(\theta_+-\alpha,\theta_+\) are respectively \(U_-/|U_-|,\ U_+/|U_+|\). Define
\[
 k=\lfloor\pi/\alpha\rfloor+1,\quad
 H(\theta)=\frac{1-\cos(k(\theta-\theta_+))}{1-\cos(k\alpha)},\qquad
 v(\theta)^2=|U_+|^2-2\mu p_h H(\theta).
\]
Since \(\pi<k\alpha<3\pi/2\), \(H\) equals 1 at the first cut, vanishes at the second and has a strict interior maximum between 1 and 2. Over the whole circle \(0\le H<2\), so \(v^2>22\ {\rm T}^2\). Solve \(\dot\theta=v(\theta)>0\) on the indicated arc. Its rescaled transit length \(t_*=\int_{\theta_+-\alpha}^{\theta_+} d\theta/v(\theta)\) is finite. The physical field \(B=n\times A'=n\times\dot a\) has both prescribed vectors exactly at its endpoints and obeys \(|B|\le|U_+|<5.12\ {\rm T}\).

Let \(W(a)\) be a dimensionless pressure potential with these Cauchy data on the circle,
\[
 W(1,\theta)=\varepsilon+H(\theta),\qquad
 W_r(1,\theta)=\frac{v(\theta)^2}{\mu p_h},\qquad
 \varepsilon=10^{-16}.
\]
Then \(\ddot a=-\mu p_h\nabla W(a)\): the radial component of acceleration is \(-v^2\), and its tangential component is \(\tfrac12(v^2)'=-\mu p_h H'\). The value and radial derivative determine the field dynamics. The freedom in the second and higher normal derivatives will give exact trace thermometry.

## A globally positive pressure polynomial

Start with \(W_\infty\) satisfying both Cauchy data and \(\Delta W_\infty=0\) on the circle. The data are finite trigonometric polynomials. For a Fourier mode of order \(m\ge0\) with boundary value \(V\) and prescribed radial derivative \(N\), multiply the corresponding real or imaginary part of \(z^m\), \(z=a_y+i a_z\), by
\[
 q(s)=V+\tfrac12(N-mV)(s-1)
          -\tfrac14(m+1)(N-mV)(s-1)^2,\qquad s=|z|^2 .
\]
Indeed the radial derivative at one has coefficient \(m q(1)+2q'(1)\), and the polynomial multiplying the original mode after applying \(\Delta\) is \(4[sq''+(m+1)q']\). This verifies all three conditions directly. Sum the finitely many modes to get \(P(z)\).

To enforce positivity on the entire potential plane put \(g=s-1\) and add
\[
 W_\infty=P+\lambda g^4(1+s)^N,
\]
where \(8+2N\) exceeds the degree of \(P\) and \(k+4\). This preserves all three circle data. Since \(P\ge\varepsilon\) on the circle, it remains positive in a fixed open tube about it. On the complement, \(-P/[g^4(1+s)^N]\) has finite supremum by its decay at infinity. A sufficiently large finite \(\lambda>0\) makes \(W_\infty\) strictly positive there also. Its top-degree part is a positive constant times \(s^{4+N}\). Consequently \(W_\infty\ge c(1+s)^{4+N}\) globally for some \(c>0\). This last bound will preserve strict positivity under small coefficient changes even at arbitrarily large momentum.

## Match the three densities and the measured trace

Use positive charges \(e\) for D and T and negative charge \(-e\) for electrons, with their physical rest masses. Let \(n_s^0=(5\times10^{19},5\times10^{19},10^{20})\ {\rm m^{-3}}\) in D,T,e order, \(\eta=10^{-10}\), \(\Theta_c=0.001\ {\rm keV}\),
\[
 \Theta_h=15+(15-0.0005)\eta\ {\rm keV},\qquad
 n_s^h=(15/\Theta_h)n_s^0,\qquad n_{c,s}=\eta n_s^h ,
\]
where the temperature ratio uses keV values. Thus \(\sum_s n_s^h\Theta_h=p_h\) in SI energy units. Let \(M_{h,s},M_{c,s}\) be the resulting isotropic Maxwell–Jüttner momentum laws including their densities. For a polynomial \(\Phi\) on the tangential plane define operators using the normalized hot law,
\[
 T_s\Phi(a)=\mathbb E_s[\Phi(a+p_t/(q_sL))],\qquad
 J_s\Phi(a)=\mathbb E_s[(p\cdot v_s/3)\Phi(a+p_t/(q_sL))].
\]
All moments used here exist by exponential decay. On polynomials through a fixed degree the Taylor series is finite. Each homogeneous angular moment averages to a multiple of \(\Delta^j\) at even degree \(2j\) and vanishes at odd degree: the polynomial symbol in a vector \(\xi\) is proportional to \(\mathbb E[(p_t\cdot\xi)^{2j}]\), which by rotations is a multiple of \(|\xi|^{2j}\). This holds for both radial weights. The constant term of \(T_s\) is the identity, and its remainder lowers degree by at least two. Invert it exactly by the finite geometric series in \(I-T_s\).

Choose each species multiplier \(\Phi_s=T_s^{-1}W_L\). The discrepancy of the summed hot trace pressure from \(p_h W_L\) is the polynomial
\[
 E_L W_L
 =\sum_s n_s^h(J_s T_s^{-1}-\Theta_h I)W_L
 =\left(c_1\frac{\Delta}{L^2}+c_2\frac{\Delta^2}{L^4}+\cdots\right)W_L .
\]
The coefficients are independent of \(L\) and the series terminates on the fixed degree space. Isotropy and the Jüttner identity \(\mathbb E_s[p\cdot v_s/3]=\Theta_h\) give
\[
 c_1=\sum_s \frac{n_s^h}{2q_s^2}
          {\rm Cov}_s(p\cdot v_s/3,p_y^2)>0 .
\]
Conditional on \(|p|\), the mean of \(p_y^2\) is \(|p|^2/3\). Both \(p\cdot v_s\) and \(|p|^2\) strictly increase with \(|p|\); average the product of their differences for two independent radii to obtain strict covariance.

Correct \(W_\infty\) by a polynomial \(g^2 B_L\) whose value and radial derivative vanish on the circle. Expand the restriction of \(L^2 E_LW_\infty\) in angular modes. Its coefficients tend to zero as \(L\to\infty\) since \(\Delta W_\infty=0\) there. Only orders zero and \(k\) occur, because the Laplacian preserves angular mode. In the corresponding modes take \(B_L\) as a real linear combination of \(1,\operatorname{Re}z^k,\operatorname{Im}z^k\). For mode \(z^m\), the multiplier of \(L^2 E_L(g^2 z^m)\) on the circle is exactly
\[
 8 c_1+\frac{32(m+1)(m+2)c_2}{L^2}.
\]
This follows by applying the displayed radial Laplacian twice; the third application annihilates \(g^2z^m\). The denominator is positive for large \(L\). Dividing each residual coefficient by this multiplier with opposite sign gives \(B_L\to0\) coefficientwise. The resulting \(W_L=W_\infty+g^2 B_L\) satisfies **\(E_L W_L=0\) on the entire orbit**.

The inverse-density multipliers \(\Phi_s=T_s^{-1}W_L\) converge coefficientwise to \(W_\infty\), have uniformly bounded degree, and retain its leading coercive term. A coefficient change of norm \(\delta\) changes the polynomial by at most \(C\delta(1+s)^{4+N}\) on the plane. Choose one finite \(L\) large enough for all species so \(C\delta<c/2\). Every \(\Phi_s\) is then positive at every real argument. No momentum cutoff or analytic inverse on a space of general functions enters this argument.

## Fields, thermometry and the outer wall

Use the resulting positive distributions
\[
 f_s(x,p)=M_{h,s}(p)\Phi_s\big(a(x/L)+p_t/(q_sL)\big)+M_{c,s}(p),\qquad E=0.
\]
Each multiplier depends on the two conserved canonical tangential momenta; the prefactor depends on the conserved kinetic energy. The steady relativistic Vlasov equations and both specular wall conditions hold. The exact summed density of species \(s\) is \(n_s^h(W_L+\eta)\); charge neutrality follows from the reference proportions. Integration by parts in \(p_x\) gives \(P_{xx,s}=n_s^h(\Theta_h W_L+\eta\Theta_c)\). Integration by parts in either tangential momentum gives \(j_t=(p_h/L)\nabla W_L\); the \(q_s\) in the derivative denominator cancels the charge in the current. With \(\ddot a=-\mu p_h\nabla W_L\) we obtain \(-A''/\mu=j_t\), exactly the curl of \(B=n\times A'\) divided by \(\mu\). Magnetic divergence, Faraday's law and zero normal particle current follow directly. Exact cancellation of \(E_LW_L\) on this same orbit proves
\[
 p_{\rm tr}=\sum_s\int(p\cdot v_s/3)f_s\,d^3p
           =P_{xx}=p_h W_L+\eta\Theta_c\sum_s n_s^h .
\]
Consequently \(j\times B=\nabla p_{\rm tr}\) and \(p_{\rm tr}+|B|^2/(2\mu)\) is constant. The exact pressure drop over the two cuts is \(p_h\).

The tangential anisotropy is genuine at finite width. In the scaled variables the angular integration-by-parts identity of N-296 gives
\[
 (P_{ij}-\delta_{ij}P_{xx})_{i,j=y,z}=L^{-2}\nabla_a^2 U_L,\qquad
 U_L=\sum_s\int\frac{p_x^4}{3q_s^2\gamma_s m_s}
              M_{h,s}(p)\Phi_s(a+p_t/(q_sL))\,d^3p+\text{constant}.
\]
Here \(U_L\) converges coefficientwise to a positive constant times \(W_\infty\) plus the constant cold contribution. At the cold cut the Cartesian tangential second derivative along the unit circle's tangent is \(H''(\theta_+)+W_r(1,\theta_+)>0\). Thus \(L^2(P_{tt}-P_{xx}I)\) has a nonzero component for all sufficiently large finite \(L\). Its two-dimensional trace cancels identically. A full scalar kinetic tensor would satisfy an additional fourth-moment restriction. [Fourth-moment identities for arbitrary canonical equilibria](shaped-wall-gyrotropic-pressure-support.md)

All local species moments of fixed polynomial growth converge uniformly in angle on the compact arc to those of \(W_\infty(a)M_{h,s}+M_{c,s}\). The polynomials have fixed degree and bounded coefficients; the Jüttner exponential supplies a uniform integrable majorant. On the part of the orbit with \(H\ge1\), the limiting density exceeds \(n_s^0\), and the limiting pressure temperature is
\[
 \frac{(\varepsilon+H)\Theta_h+\eta\Theta_c}{\varepsilon+H+\eta}>15\ {\rm keV}.
\]
The inequality follows at \(H=1\) from the N-328 retune and grows with \(H\). Its positive minimum margin holds uniformly on this closed set. The actual finite-width density is already exact and the pressure-temperature inequalities hold after one further increase of \(L\). The hot region includes an open interior interval since \(H>1\) near its maximum. [Retuned density and temperature margins](shaped-wall-pedestal-edge-temperature.md)

At the cold cut the limiting distribution of species \(s\) is \(\varepsilon M_{h,s}+M_{c,s}\), with occupied density \(n_s^h(\varepsilon+\eta)>0\). The limiting pressure temperature is below \(0.002\ {\rm keV}\). The isotropic one-way heat flux equals one quarter of density times the mean of \(K|v|\). Since \(K\le p\cdot v\) and the latter has thermal mean \(3\Theta_h\), the summed hot contribution is at most \(3\varepsilon c p_h/4\). N-328 bounds the summed cold contribution by \(0.0012\ {\rm W/m^2}\). With \(\varepsilon=10^{-16}\) their sum is below \(0.0121\ {\rm W/m^2}\); a common sufficiently large finite width makes the actual gross incidence **below 0.02 W/m²** and each actual species pressure temperature **below 0.002 keV**. These estimates concern the outer cut. The inner material cut sees hot particles. A perfectly reflecting, insulated wall initially at 300 K stays at 300 K under the stated material model with zero additional heat sources. The scale selection depends on the coercivity margin and the Jüttner thermal moments, and provides no practical bound on \(L\). [Cold material calculation](shaped-wall-pedestal-edge-temperature.md)

## Ideal energy and geometric scope

Give the two tangent directions finite periods and retain both rigid planar boundary components. In the static scalar ideal-fluid model give the measured pressure the adiabatic law with constant \(\gamma>1\). Under every smooth orientation-preserving ideal diffeomorphism of this slab onto itself, isotopic to the identity and respecting the fixed walls, the magnetic plus compressive potential energy is at least its value in the reference state. Indeed write \(F=D\Psi,\ J=\det F,\ Y=FB\). The convex pressure tangent gives \(-p_{\rm tr}(J-1)\); the corresponding magnetic tangent gives \(-(|B|^2/(2\mu))(J-1)+B\cdot(Y-B)/\mu\) and leaves \(|Y-JB|^2/(2\mu J)\). The volume integral of the terms in \(J-1\) vanishes since \(p_{\rm tr}+|B|^2/(2\mu)\) is constant and total volume is preserved. At each fixed normal coordinate \(B\) is constant tangentially; periodic integration of \(Y-B=(B\cdot\nabla)(\Psi-\mathrm{id})\) cancels the remaining linear term. This proves nonlinear potential-energy minimization in the declared class and nonnegative second variation. It gives no strict spectral gap or kinetic stability theorem. [Planar ideal energy argument](shaped-wall-affine-thermal-current.md) · [Newcomb, Lagrangian ideal-MHD energy](https://www-thphys.physics.ox.ac.uk/people/AlexanderSchekochihin/notes/PlasmaClassics/newcomb62.pdf)

The construction applies to the actual frozen field pair at each point of a sufficiently weak N-330 template, with the local arc oriented to that pair. These tangent problems do not furnish conserved tangential momenta on a three-dimensional shaped wall. There is no reacting pulse, closed toroidal chamber or C1 marking in the planar theorem.

The companion module checks the pressure angles and speed margin, the three circular seed data, the diagonal Laplacian and bi-Laplacian corrections, the finite inverse used for density smoothing, stability of the positive multiplier, and nominal limiting wall inequalities. The Jüttner moment operators, finite-time mechanical quadrature, Maxwell coupling, spatial interpretation and construction of one sufficiently large common width are manuscript deductions above. [Lean module](../../PlasmaLean/Design/ShapedThermalTraceArc.lean)
