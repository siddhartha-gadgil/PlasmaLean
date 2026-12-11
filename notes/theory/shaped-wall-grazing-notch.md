# A small change at grazing repairs the first curved-wall condition

| Field | Value |
| --- | --- |
| ID | N-447 |
| Kind | Positive second-order specular launch on the shaped wall and curvature and grazing obstructions for two simpler candidates |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 harmonic guide, N-404 nominal burn curve, N-416 matched temperature, N-417 cold angular populations, N-422 material moment corrections, N-443 curved-wall pressure identity and independent pressure transport |
| Requires | Smooth stationary specular material, the actual tangent harmonic magnetic field, zero launch electric field, neutral fuel-free D/e, and local conservative common BGK. The second-order exclusion assumes two classical time derivatives at the material and integrable mixed derivatives of the measured moments. |
| Produces | A positive initial gas through a complete collar with 50 eV raw thermometers, low material incidence, and the first two time derivatives of specularity and scalar C4 at ignition. Ordinary and cubic dipoles in the isotropic cold bands fail second classical reflection. Two angular bands away from grazing admit a regular second normal correction preserving the radial moments. |
| Status | Lean verifies notch normalization, its amplitude bound, Gaussian differentiation, scalar angular integration, reflection cancellation, both low-degree curvature and flux integrals, the one-sign and grazing obstructions, the two-band coefficients and the moment-preserving division in the second normal correction. The full initial distributions and the kinetic/Maxwell derivatives are manuscript arguments. |
| Last updated | 11 December 2026 |

The magnetic force vanishes at the prescribed harmonic launch. The original grazing-peaked wall distributions force a nonzero normal pressure derivative wherever the wall has nonzero mean curvature. The inverse-pitch weight in the derivative suggests a repair. Removing an arbitrarily small fraction of particles in an angular interval about grazing allows the pressure derivative to vanish while preserving all radial moments. A second derivative of reflection then tests *how* matter in the collar supplies the rising pressure. [Curved boundary obstruction](shaped-wall-inflow-pressure-layer.md) · [Lean proofs](../../PlasmaLean/Design/GrazingNotch.lean)

## Preserve radial moments while changing the curvature integral

Let \(r=|p|\), \(N\) be the inward unit normal, \(u=\omega\cdot N\) and \(\omega=p/r\). Write an even positive zonal angular factor as \(A(u)\). For a smooth such factor put
\[
 J(A)=\int_{-1}^1(1-u^2)\frac{A'(u)}u\,du .
\]
The divided derivative has a smooth even extension to zero. If the angular population decreases away from grazing and is nonconstant, \(J(A)<0\). Set \(g_\sigma(u)=e^{-u^2/\sigma^2}\). With \(M(F)=\int_{-1}^1F\), let
\[
 \lambda=\frac{J(A)}{J(g_\sigma A)},\qquad
 \widehat A=\frac{M(A)}{M(A)-\lambda M(g_\sigma A)}(1-\lambda g_\sigma)A .
\]
For small enough \(\sigma>0\), \(0<\lambda<1\). Indeed the derivative of the product has divided derivative \(g_\sigma(A'/u-2A/\sigma^2)\). Substituting \(u=\sigma v\), bounded convergence against the Gaussian gives \(\sigma J(g_\sigma A)\to-2\sqrt\pi\,A(0)\). Thus \(\lambda=O(\sigma)\), \(M(g_\sigma A)=O(\sigma)\), and the normalization is \(1+O(\sigma^2)\). The positive \(\widehat A\) converges uniformly to \(A\); it has **exactly** \(M(\widehat A)=M(A)\) and \(J(\widehat A)=0\). Any factor already satisfying \(J(A)=0\) may be retained. The large response to a small uniform change is possible because \(J\) sees the divided derivative at grazing. [Angular integration by parts](shaped-wall-inflow-pressure-layer.md) · [Normalization and bounds](../../PlasmaLean/Design/GrazingNotch.lean)

Use \(n_D=n_e=3.00\times10^{22}\ {\rm m^{-3}}\) and the two cold and high launch components of N-417. Smooth approximants can be chosen as finite sums \(b_i(r)A_i(u)\) with \(b_i\ge0\) and \(A_i\) even and smooth. For example first smooth the cold belt with a centered monotone angular ramp and a smooth radial boundary, keeping the interior ball radial near \(r=0\). On the remaining compact radii interpolate the positive angular profiles from a sufficiently fine radial partition of unity, independently for each species. Uniform approximation of the smoothed profile gives convergence of every moment needed here on its fixed compact momentum set. The high shell is already separable. Give every angular factor on a positive radius that is to be modified a strictly positive floor as small as necessary. The radial law can include a positive thermal tail of arbitrarily small total count and energy. Restore each component's specified count by scaling and retune the high-shell fraction against its low component to recover exactly 50 eV of raw pressure per particle. Both endpoints strictly straddle this value. The original strict margins persist, including the electron ceiling, \(1.43\times10^6<U_0<1.443\times10^6\ {\rm J/m^3}\), and total gross one-way power below 475 W/m², with the perturbations sufficiently small. The floor on each high shell is chosen after fixing its finite momentum radius; exponentially small floors are allowed. [Physical N-417 launch data](shaped-wall-conservative-edge-trace.md) · [Launch energy and BGK pressure margin](shaped-wall-inflow-pressure-layer.md)

Apply the notch separately to each of the finitely many nonconstant factors. Subsequent normalization preserves the radial angular integral at **every** \(r\) for each species. Counts, energy and raw scalar pressure therefore have the same exact values after this step. Taking the widths sufficiently small retains the spin and incidence margins. Multiply by the physical momentum density \(b_i(r)\) with measure \(r^2dr\,du\,d\phi\). This realizes a smooth occupied volume, including angles arbitrarily close to grazing. The momentum distribution at the material is denoted \(f_{s,w}(r,u)\).

## Exact launch through a collar touching the material

At a material point \(y\) let \(\mathcal B_y=\nabla_TN\) be the tangent derivative of the inward normal, \(\kappa=\operatorname{tr}\mathcal B_y\), and \(\omega_T=\omega-uN\). Keep \(N,\mathcal B_y,H_y\) fixed along its normal ray when extending the following slope. For one angular factor put
\[
 S_s(y,r,\omega)= -\frac{\widehat A'(u)}{u}
 \left[\omega_T\cdot\mathcal B_y\omega_T+
              \frac{q_s}{r}(\omega_T\times H_y)\cdot N\right].
\]
Set \(S_s=0\) for isotropic factors. Use \(b_i(r)(\widehat A_i+zS_{si})\) at inward distance \(z\) and sum them. Anisotropic \(b_i\) have compact support away from zero; the wall is compact and each \(\widehat A_i\) has a strict positive floor. Thus one positive thickness suffices to keep all the factors positive and preserve electron occupation under the finite sum. The smooth radial tail is untouched. At the wall \(|v_s|u S_s\) cancels precisely the angular variation from tangential streaming relative to the curved normal and the Lorentz rotation. The normal electric force vanishes at launch. For these even primary data the entire streaming plus magnetic term vanishes at the wall, since \(v\cdot\nabla_y u=|v|\omega_T\cdot\mathcal B_y\omega_T\) and \((q_s/r)(v\times H)\cdot N=(q_s/r)|v|(\omega_T\times H)\cdot N\).

Azimuthal integration of \(S_s\) in principal axes gives \(-\pi\kappa(1-u^2)\widehat A'/u\). Hence its sphere integral vanishes at each radius. The normal component of \(\int \omega S_s\,d\omega\) is zero by oddness in \(u\); in each tangential component the curvature part vanishes by tangential reversal. The remaining azimuthal matrix is \(\int \omega_T\otimes\omega_T\,d\phi=\pi(1-u^2)I_T\), and its integral against \(\widehat A'/u\) vanishes too. The collar correction contributes zero to **every scalar radial moment and every radial-weighted first vector moment**. In particular it leaves all counts, energies and scalar pressures spatially constant and all particle, mechanical-momentum, energy and pressure fluxes zero. [Azimuth and curvature integrals](../../PlasmaLean/Design/GrazingNotch.lean)

To supply the burn slope let \(h(t)\) be the nominal core pressure and let \(D=P_M-p\) be the launch matched-BGK pressure excess. The zero momentum, fixed counts and fixed energies above imply that \(D\) is constant and \(460000<D<500000\) Pa. Prescribe the constant launch BGK rate \(\nu_0=10^{-8}\ {\rm s^{-1}}\) and \(a=h'(0)-\nu_0D>0\). For normal-coordinate area ratio \(V(y,z)\), give the two species total pressure flux
\[
 F(y,z)=-a N(y)\frac{\int_0^z V(y,z')\,dz'}{V(y,z)} .
\]
Thus \(F(y,0)=0\) and \(\operatorname{div}F=-a\). Choose any fixed split of \(F\) between the species. N-443's three distinct, finite radial energy bands per species provide a signed odd perturbation with the selected pressure flux and zero particle flux, momentum and energy flux. Use smooth compact radial bumps inside regions with positive population, choosing the width of the collar after the moment matrix and its inverse have been fixed. The angular dipole is \(p\cdot N\) times the respective radial bump. Its overall amplitude is \(O(z)\); this preserves positivity, occupation, and gross one-way power below 600 W/m², including the material. At launch the dipoles vanish on the wall, their tangential derivatives vanish there, and their normal derivatives are odd in \(u\). Their contribution to the material kinetic time derivative is therefore even in \(u\), as is the zero-tilt BGK term. The initial data obey the first differentiated specular condition, including at grazing. The wide separation among shell momenta is not required by the signed inversion. Working in a small compact subinterval of the cold isotropic ball may make the inverse large, which only shrinks the guaranteed thickness. [Three-shell moment inversion and real area ratio](shaped-wall-inflow-pressure-layer.md)

On this whole collar, \(E=0,\ B=H,\ \rho=j=0\) initially. Maxwell gives \(E_t=B_t=0\). The raw scalar pressure is uniformly \(480652.9902\) Pa with both raw thermometers equal to 50 eV. The kinetic equation gives \(p_t=-\operatorname{div}F+\nu_0D=h'(0)\) throughout. Both \(\nabla p=(\operatorname{curl}B/\mu_0)\times B\) and its first time derivative hold at ignition for these data. Reflection, low flux and pressure all concern the same material. They are conditions on initial data and on the first derivative specified by the equations.

## Differentiate reflection again

The ordinary dipoles just constructed have a definitive higher-order defect. Write \(f_{s,1}\) for their wall trace of the kinetic time derivative. Since the primary streaming cancels pointwise, the first trace is homogeneous in the wall's moving angular frame and is explicitly
\[
 f_{s,1}(r,u)=\nu_0(M_s(r)-f_{s,w}(r,u)) + L_s(r)u^2.
\]
The smooth signed \(L_s\) include the normal velocity, the dipole's radial factor and its real normal slope. At \(z=0\) the derivative of the area primitive divided by the area ratio is one for every \(y\). Hence \(L_s\) is independent of position along the wall. The total raw pressure carried by the last term is exactly \(a\) Pa/s. Define the pressure-weighted curvature functional of a set of traces by
\[
 \mathcal J(f)=2\pi\sum_s\int_0^\infty r^2 w_s(r)J(f_s(r,\cdot))\,dr,
 \qquad w_s=r|v_s|/3 .
\]
For twice differentiable specular evolution, \(f_t\) must itself satisfy differentiated specularity. At launch its wall trace \(f_{s,1}\) is zonal with homogeneous coefficients. Differentiate the kinetic equation at this instant. The terms involving \(E_t,B_t\) vanish. The BGK source derivative at the material is even under normal reflection: specularity gives zero normal species momentum and zero normal time derivative there, and the matched target shares that symmetry. Apply the N-443 normal-pressure identity to \(f_{s,1}\) at this instant. Consequently
\[
 \partial_N p_t=-\tfrac12\kappa\,\mathcal J(f_1).
\]
This needs no assumption that later wall traces stay zonal. It uses the actual tangential derivative of the zonal **time derivative at ignition**, which is fixed by the chosen boundary data and first slope. The isotropic \(M_s\) and corrected \(f_{s,w}\) each have zero \(J\). The integrals \(J(u^2)=8/3\) and \(\int u^2 du=2/3\) give \(\mathcal J(f_1)=4a\). Thus \(\partial_Np_t=-2\kappa a\) on each curved patch, in conflict with spatially constant \(p_t=h'(0)\). **No twice classically differentiable specular evolution starts from the complete ordinary-dipole launch above.** This exclusion is local in space and time and is independent of the thickness of the collar.

More generally, let \(S(u)\) be the total raw pressure production per unit pitch from inflow, with \(2\pi\) and radial weights already integrated. If \(S(0)=0\), \(S\) is smooth even, and \(S\ge0\), integration by parts gives \(J(S)=\int_{-1}^1(1+u^{-2})S(u)\,du\ge2\int_{-1}^1 S(u)\,du\). Any positive net production of this kind fails the same test. Maintaining the curvature constraint with the above first trace and a positive net inflow requires some directions to **lose** pressure, unless an additional source contributes to the curvature moment. This result uses the specific homogeneous zonal trace, \(E_t=B_t=0\), and the parity properties of the collision source. [Second-order integral and sign check](../../PlasmaLean/Design/GrazingNotch.lean)

Replace the odd angular factor \(p\cdot N\) on every signed inflow band by
\[
                  (p\cdot N)(5u^2-2).
\]
Its angular weight after normal streaming is \(D_4(u)=5u^4-2u^2\), for which
\[
 \int_{-1}^1 D_4(u)\,du=\tfrac23,\qquad
 J(D_4)=\int_{-1}^1(1-u^2)(20u^2-4)\,du=0 .
\]
The first integral equals that of \(u^2\), so **the same three-shell radial coefficients** realize the same pressure, count, mechanical-momentum and energy fluxes everywhere. The bounded cubic change keeps the wall untouched and preserves positivity and the heat margin in a sufficiently small collar. The trace \(f_{s,1}\) now contains \(L_s D_4\), and the second differentiated **pressure** condition holds exactly. It even holds separately for every radial weight and species. The polynomial is the unique angular factor \(a_4u^4+a_2u^2\) satisfying these two normalization conditions. Pointwise grazing velocities give a further test. [Low-degree angular coefficients](../../PlasmaLean/Design/GrazingNotch.lean)

## The cubic supply still fails at grazing

Choose the three radial inflow bands entirely inside the isotropic cold ball as above. At a radius where the perturbation is nonzero, write \(O(u)\) for the odd part of its first inward spatial derivative, including the radial coefficient. The even base here is homogeneous and radial throughout the collar. Set \(v=|v_s|\) and \(K(\omega)=\omega_T\cdot\mathcal B_y\omega_T+(q_s/r)(\omega_T\times H_y)\cdot N\). The spatial plus magnetic transport operator \(L\) at grazing has \(Lu=vK\). At the material \(f_{s,1}=\text{radial}-v u O(u)\). Its angular divided derivative at zero is \(-2vO'(0)\), hence the specular even normal slope for this time derivative would have to equal \(2vO'(0)K\).

The actual normal slope at grazing is different. The perturbation is \(zO(u)+O(z^2)\), with \(O\) homogeneous in the material frame. The derivative in \(z\) of \(L(zO)\) there is \(LO=vO'(0)K\): the term \(v_n O\) has \(v_n=0\) all along the fixed normal ray. Any added smooth \(z^2\) coefficient contributes zero to this derivative at \(u=0\), again by \(v_n=0\). The radial base and the conservative BGK term have zero normal derivative at that momentum for the stated constant launch rate, since all matched moments are constant and \(O(0)=0\). Thus \(\partial_N f_{s,1}=-vO'(0)K\). The two slopes force \(3vO'(0)K=0\). On the prescribed nonzero tangent guide, some tangent direction has \(K\ne0\): tangential reversal flips the magnetic term and preserves the curvature term. Both the original and cubic dipoles have \(O'(0)\ne0\) on an occupied signed band. This excludes a \(C^2\) specular evolution for **both** specified launches, even allowing a freely chosen second normal derivative. The limit from nongrazing directions gives the same test under the stated regularity. [Grazing compatibility algebra](../../PlasmaLean/Design/GrazingNotch.lean)

## Satisfy pointwise second reflection on the shaped material

Choose the original centered ramps flat near \(u=0\). In the notch construction use a nonnegative smooth even bump \(G(u/\sigma)\) instead of the Gaussian, with \(G=1\) on \(|u/\sigma|\le1/2\), \(G=0\) on \(|u/\sigma|\ge1\), and nonincreasing on the positive half-axis. The same signed-response formula works. In fact \(\sigma J(G(\cdot/\sigma)A)\to A(0)\int_{-1}^1G'(v)/v\,dv<0\), by direct substitution. The normalized corrected factors are themselves constant on a common open interval about grazing because there are only finitely many of them. Their angular derivative and their even normal correction \(S_s\) both vanish there.

Choose two nonnegative, smooth even angular bumps \(b_1,b_2\) of integral one, supported on separated intervals in \(|u|\) away from both zero and one, the first closer to grazing. Write \(j_i=\int(1+u^{-2})b_i(u)\,du\), so \(j_1>j_2>0\). Set
\[
 D_b(u)=\frac{2}{3}\frac{j_1 b_2(u)-j_2 b_1(u)}{j_1-j_2}.
\]
It vanishes in a neighborhood of grazing, has integral \(2/3\) and \(J(D_b)=0\). Replace the odd angular factor in the inflow by \(D_b(u)/u\) times \(r\), extended smoothly by zero. It carries exactly the same radial-weighted flux as \(ru\), hence the entire preceding pressure-flux calculation and positive margins survive. The wall trace of \(f_{s,1}\) has angular dependence \(\nu_0(M_s-f_{s,w})+L_s D_b\) and satisfies \(J(f_{s,1})=0\) radius by radius. The initial gas and its first kinetic time derivative are radial and spatially constant in a neighborhood of every grazing material momentum. At such momenta the radial values may depend on \(r\).

Compute \(f_{s,1}(y,z,p)\) in the collar from the kinetic equation on these initial data. Let \(S[f_{s,1}]\) denote the even normal slope that differentiated specularity requires on the wall, obtained by applying the earlier \(S_s\) formula linearly to the wall time derivative. Put
\[
 R(y,p)=(\partial_N f_{s,1})_{\rm even}-S[f_{s,1}],\qquad
 T(y,p)=R(y,p)/v_n .
\]
Extend \(T\) by zero on the common open grazing band. It is smooth, odd under *normal* reflection, and supported on compact radii bounded away from zero. Indeed the homogeneous isotropic gas and its local matched target force no residual away from the compact anisotropic or inflow shells. Fix \(y,p\) when extending \(T\) along the normal ray. Adding \(z^2T/2\) to the initial gas changes \(\partial_N f_{s,1}\) at the wall by exactly \(-v_nT=-R\). Its value and first normal derivative at the wall are unchanged, so the wall trace \(f_{s,1}\) and the required \(S[f_{s,1}]\) retain their values. This enforces the full even-slope condition on the time derivative. The field derivatives at launch vanish and the differentiated BGK source remains even. Thus the second kinetic time derivative is specular **pointwise**, including the common grazing band.

The quadratic correction preserves the launch moments through the whole layer. For the uncorrected gas and each fixed \(r>0\), \(\int f_{s,1}\,d\omega\) is constant in space. The magnetic angular derivative integrates to zero on the sphere, the BGK radial average is constant, and the radial-shell particle current is a fixed multiple of \(N\int_0^z V/V(y,z)\), whose divergence is constant. Here the area expression means \(N(y)(\int_0^z V(y,z')\,dz')/V(y,z)\). Consequently \(\int(\partial_N f_{s,1})_{\rm even}\,d\omega=0\). The required slope has zero angular integral too by \(J(f_{s,1})=0\). It follows that \(\int v_n T\,d\omega=0\) at every radius. Normal reflection parity gives zero scalar and tangential first moments of \(T\). Hence *all* radial scalar and radial-weighted first vector moments remain unchanged. Uniform positivity on the compact support of \(T\) and the strict spin and heat margins allow shrinking the collar again. [Two-band and normal-correction theorems](../../PlasmaLean/Design/GrazingNotch.lean)

One may match the second burn slope as well. Compute \(F_1\), the first kinetic time derivative of the actual pressure flux, from the corrected data and compute \(D_t\) from the differentiated matched moments. Choose the first time derivative of the collision rate through the collar to be
\[
       \nu_t=(h''(0)+\operatorname{div}F_1-\nu_0D_t)/D .
\]
All data in this expression are already determined and smooth. This term in \(f_{s,tt}\) is reflection-even at the wall. The pressure equation with \(E=E_t=0\) gives \(p_{tt}=h''(0)\) uniformly. Maxwell gives \(B_{tt}=-\operatorname{curl}E_t=0\), so C4 holds through its second derivative. The zonal, reflection-even \(f_{s,1}\) has zero first velocity moment at the material. Hence \(j_t=0\) there, and \(E_{tt}=-j_t/\epsilon_0=0\) there also respects the conducting boundary. The positive initial rate admits a smooth positive extension with this derivative on a short interval. These compatible data specify the first two derivatives at the actual material. Existence with higher reflection conditions, positive-time C4, the burning core and a 1.5 s full-device history remain open. [Pressure evolution](shaped-wall-inflow-pressure-layer.md) · [Finite-time obstruction for a different spectral family](shaped-wall-pressure-clock-rigidity.md)
