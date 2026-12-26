# Matching pressure, charge and current derivatives at the material throughout the burn

| Field | Value |
| --- | --- |
| ID | N-422 |
| Kind | Constructive pressure and electric-current compatibility for a transported finite-time kinetic collar |
| Addresses | G-1, G-2, G-4, G-8, G-10, Q-39 |
| Depends on | N-363 first normal pressure and current derivatives, N-371 kinetic boundary curvature identity, N-404 nominal pressure, N-417 conservative wall spectra, N-419 thermally matched grazing strip, N-421 finite-time characteristic collar |
| Requires | The corrected N-419 axisymmetric-in-the-wall-normal, specular and reversal-even boundary data, a smooth stationary material, the prescribed static magnetic guide and zero electric field. The N-421 inner surface supplies its characteristic inflow. The boundary derivatives use the smooth non-grazing transport of the compact perturbation on the thermal background. |
| Produces | A finite-time positive transported D/e collar with exactly zero wall pressure, charge-density and current gradients. All species counts, kinetic energies, scalar pressures, thermometers and the strict heat margin of the tested family are preserved within the stated heat tolerance. |
| Status | The curved-wall kinetic reduction and the positive momentum construction are manuscript proofs. Lean checks the zero spherical mean of the rescaled continuous angular bump, preservation of radial integrals on the product measure, the angular price, two-shell and three-shell independence, simultaneous cancellation, coefficient bound and endpoint interpolation. |
| Last updated | 11 December 2026 |

On the actual shaped material there is a pressure-tracking wall distribution with a collisionless kinetic extension into a nonzero gas layer that also satisfies **\(\nabla p=0,\ \rho=0,\ \nabla\rho=0,\ J=0,\ \nabla J=0\) at every wall point throughout the 1.5 s gate**. Here \(\rho\) is electric charge density. The deuterium and electron counts and kinetic energies are fixed at the material, each pressure temperature stays below 100 eV, and total gross charged incidence is below **480 W/m²** against the 600 W/m² limit. The construction changes the electron angles on three low-energy momentum intervals. It keeps the distribution at grazing exactly equal to its matched thermal target and leaves its angularly integrated spectrum unchanged at every energy. [Transported gas with prescribed inflow](shaped-wall-transported-thermal-edge.md) · [Positive thermal background and fixed moments](shaped-wall-grazing-thermal-trace.md) · [Lean verification](../../PlasmaLean/Design/PressureMatchedEdge.lean)

## The kinetic boundary derivatives

Write \(r=|p_{\rm mom}|>0,\ u=\hat p\cdot n,\ V_s(r)=|v_s|\), and \(\mathrm{II}(a,b)=a\cdot D_b n\) for the outward unit normal \(n\). At either endpoint of the N-419 interpolation, and along the interpolation, the material distribution \(F_s(t,r,u)\) is even in \(u\), independent of tangential azimuth, and the same function in the local normal frame at all wall points. At small normal momentum it equals the fixed spatially uniform radial Jüttner law \(M_s(r)\). All deviations have compact momentum support. For an even angular law define
\[
 I_r(F)=\int_0^1 (1-u^2)\frac{\partial_u F(r,u)}{u}\,du
        =\int_0^1(1+u^{-2})[F(r,u)-F(r,0)]\,du .             \tag{1}
\]
Integration by parts gives the second expression. Near \(u=0\) the bracket vanishes and the upper endpoint factor \(1/u-u\) is zero.

Solving the kinetic equation at the material for its one-sided normal derivative gives
\[
 \partial_n p=-\frac{2\pi}3\,{\rm tr}(\mathrm{II})\,P,\qquad
 \partial_n J=-2\pi(B\times n)\,D,\qquad
 P=\sum_s\int r^3 V_s I_r(F_s)\,dr,\qquad
 D=\sum_s q_s^2\int r V_s I_r(F_s)\,dr .                       \tag{2}
\]
Here \(p\) is the measured one-third stress trace, and \(J\) the physical charge current. For the pressure, the time derivative in transport divides by \(V_su\) and is odd under specular reversal. The magnetic rotation vanishes after integrating by full reversal. Differentiating the material normal along the tangential velocity gives the remaining curvature term, whose azimuthal mean is \((1-u^2){\rm tr}(\mathrm{II})/2\). For the current, this spatial curvature term is odd under full reversal. Azimuthal integration of the time derivative gives only \(-q_s n\,\partial_t n_s=0\). The remaining magnetic term follows from \((\hat p\times B)\cdot n=\hat p\cdot(B\times n)\) and the same transverse angular average. All comparisons can be made on symmetric angular cutoffs and then extended using the thermal strip. N-421 transports the compact nonthermal part transversely, so these are derivatives of an actual gas solution. [Wall curvature and raw pressure identity](shaped-wall-convex-angular-pressure.md) · [First derivatives in the stationary comparison](shaped-wall-grazing-pressure-collar.md)

The same calculation for the charge density gives \(\partial_n\rho=-2\pi\,{\rm tr}(\mathrm{II})\,C\), where \(C=\sum_s q_s\int r^2 I_r(F_s)\,dr\). Its time term cancels under specular reversal and its magnetic term under full reversal. Charge is zero on the wall by neutrality.

## Redistribute angles without changing any radial moment

Take nonnegative smooth bumps \(b,\beta\), supported in \((1,2)\) and \((1/3,1/2)\) respectively, each of integral one. For \(0<a<1/10\), extend
\[
                    B_a(u)=b(u/a)-a\beta(u)
\]
evenly from \(0\le u\le1\). Its angular mean vanishes exactly. In particular, adding \(\chi(r) B_a(u)\) preserves the count, kinetic energy and raw scalar pressure for *every* radial weight, at every radius before radial integration. Its leverage in (1) equals
\[
 L_a=\frac1a\int b(v)v^{-2}\,dv -a\int\beta(u)u^{-2}\,du
 \ \ge\ \frac{0.16}{a},
 \qquad \int_0^1|B_a(u)|\,du\le2a .                         \tag{3}
\]
Choose two nonzero nonnegative electron radial bumps \(\chi_1,\chi_2\) supported strictly inside disjoint ordered compact radial intervals away from zero, inside the populated cold momentum ball. These changes can be confined to energies well below 1 eV. On their supports define
\[
 P_i=\int r^3 V_e(r)\chi_i(r)\,dr,\quad
 D_i=q_e^2\int r V_e(r)\chi_i(r)\,dr .
\]
All four coefficients are positive. The ratio \(q_e^2 P_i/D_i\) is a positive weighted mean of \(r^2\) on packet \(i\). Consequently \(P_1 D_2<P_2 D_1\), so their two effects are linearly independent.

For each original endpoint take its values \(P,D\) from (2) and solve for coefficients \(c_1,c_2\) in
\[
              L_a\,(c_1P_1+c_2P_2,\ c_1D_1+c_2D_2)=(-P,-D).
\]
The determinant is nonzero. Both coefficients are \(O(a)\) with the endpoints held fixed, even when the original angular derivatives were very large. Add \(\sum_i c_i\chi_i(r)B_a(u)\) to that endpoint's electron density. Choose \(a\) small after fixing the thermally matched endpoints. Their densities and their distance below the occupation ceiling are uniformly positive on the compact supports of the signed edits. At the innermost angular bands this follows also from equality to the positive target. Thus positivity and the electron spin ceiling both persist. The alteration of incident power is \(O(a^2)\) by the bound on \(\int|B_a|\) and the bounded radial support. Choose the cost below 5 W/m² for each endpoint. The change preserves charge/current reversal and specular symmetry exactly. The data still equal \(M_s\) on a smaller strictly positive normal-momentum strip (take a half-width below \(a\inf_{\mathrm{supp}\chi_i}r\) and the original strip width) and at all sufficiently large radii.

To cancel the charge-density derivative as well, take three disjoint ordered electron radial packets and solve instead for \((-P,-D,-C)\). The new radial weight \(q_e r^2\) is independent of the first two. Indeed, after dividing by \(rV_e>0\) and removing the fixed nonzero charge and light-speed factors from the rows, the three weights are \(1,z,z^2-m_e^2\), where \(z=r/V_e=\gamma m_e\) and \(r^2=c^2(z^2-m_e^2)\). At three radii the determinant is \((z_2-z_1)(z_3-z_1)(z_3-z_2)>0\). Integrate that determinant over the three independent positive normalized packet measures with weights \(rV_e\chi_i\). Multilinearity leaves the determinant of the three integrated columns; its sign persists on the ordered supports. Inverting this fixed matrix and dividing by \(L_a\) still gives three \(O(a)\) coefficients. Positivity, thermal matching in a smaller strip, and the \(O(a^2)\) incident-power cost follow with exactly the preceding choices of order. [Three-packet linear solve](../../PlasmaLean/Design/GrazingThermalTrace.lean)

Use the same time-dependent convex weight from N-417 between the two fully corrected endpoints. Linearity gives all three cancellations for all times. Since \(p=h(t)\), \(\rho=0\), and \(J=0\) identically on the material, the tangential derivatives vanish too. The N-421 extension on the prescribed guide gives the stated boundary conditions with its same type of inner inflow, for a sufficiently thin nonzero layer.

To include ignition and shutdown in the derivative statement, extend \(w(t)\) briefly beyond both ends of the gate with its actual one-sided first derivatives. Then taper its derivative smoothly to zero and continue constantly. The excursion beyond the gate range can be arbitrarily small. All deviations from \(M_s\) have common compact support and strict uniform positivity and occupation margin on that support, so this short extrapolation preserves the bounds needed for transport. The prescribed histories and numerical operating costs on the gate are unchanged. This supplies spatially smooth data on the two sides of the wall-hit time when N-421's characteristic construction evaluates the endpoint derivatives.

## What this proves about the gas and the wide core

The construction achieves the **actual boundary value** of the scalar force equation under the guide. If the transported moments are spatially \(C^2\) up to that boundary with bounded second derivatives, Taylor expansion yields \(p(t,x)=h(t)+O(d^2)\), \(\rho(t,x)=O(d^2)\) and \(J(t,x)=O(d^2)\) at inward normal distance \(d\). The constants depend on the selected narrow angular bands and can be large. This calculation supplies no macroscopic collar thickness or exact scalar equilibrium throughout an open gas region. The whole-vessel current and the phase-space inflow from the adjoining plasma still have to be realized on the same state. The older fixed-shape example in N-363 illustrates why a second normal derivative of pressure can obstruct such an extension even when the first pressure and current derivatives vanish. The finite-time, energy-dependent populations here have different higher derivatives. [Earlier second-derivative obstruction](shaped-wall-grazing-pressure-collar.md) · [Wide-core energy account](shaped-wall-exterior-burn-budget.md) · [Complete return arcs in a deeper gas](shaped-wall-returning-thermal-floor.md)

There is a definite exclusion if one attempts to fill that surrounding gas in the manner tested by N-420. Take its weak 4.9–5.1 T family, fixed compact belt smoothing, and the three correction packets below 1 eV. Neither the detector directions near 125 eV nor the returning relativistic shell have changed at all; the per-energy angular totals entering the stock estimate also agree exactly. The N-420 proof therefore still rules out this fixed preparation at sufficiently large finite dilation when a surrounding D/e gas with its stated thermal-target bounds contains the full return arcs in the tested **3 µm** neighborhood throughout **4 ps** of rising pressure. In the positive construction the inflow cut intercepts the nonthermal flights first. Extending that construction into a closed plasma must supply the incoming distribution by a different physical process. [Detector, geometry and ordering of the thresholds](shaped-wall-returning-thermal-floor.md)

## Verdict for the open gas collar

The first-derivative cancellations above hold throughout the gate. At some higher even normal order, a signed inverse-speed moment detects the difference between the endpoints and imposes an ordinary differential equation on the wall pressure if the gas is isobaric. The actual nominal pressure violates this equation on every open gate interval. This decides exact C4 for this transported preparation at every positive thickness. [Proof, assumptions and Lean coverage](shaped-wall-pressure-clock-rigidity.md)
