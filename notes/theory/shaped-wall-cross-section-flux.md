# From vessel flux and longitudinal drive to the flux inside the outer mark

| Field | Value |
| --- | --- |
| ID | N-260 |
| Kind | Equilibrium obstruction and measured current requirement |
| Addresses | G-2, G-4, G-8, Q-20 |
| Depends on | N-220 for the actual marked sections and guide, N-251 for the supported-winding alternative, N-253 for the weak transverse stress test |
| Produces | An exclusion using the whole-vessel cut flux and one wall circulation, with a current cost for changing the gap field |
| Status | The laboratory-coordinate reduction and topology are proved below. Lean checks Fubini, finite-area and flux bounds, and the pressure and ribbon-current implications. |
| Last updated | 2026-12-10 |

**A 5.05 T peak is impossible at 320 kPa on the protected inner core of sufficiently weakly shaped N-220 devices if the vessel retains its original cut flux, its longitudinal magnetic period is held fixed and the gap outside the outer mark is vacuum.** The equilibrium may have arbitrary enclosed toroidal current, nonmonotone nonnegative excess pressure and free internal sheets. Only the *vessel* flux must be held fixed. We derive the needed lower bound on the flux of the outer marked solid.

The peak cap applies inside the marked solid, on its exterior trace **and throughout the gap**. The pressure and force hypotheses apply to the solid inside the outer mark. Its magnetic edge transmits the traction of an external field at a constant reference pressure \(p_e\), which is zero for vacuum. Write \(P=p-p_e\); require \(P\ge320\,\mathrm{kPa}\) inside the inner mark and \(P\ge0\) elsewhere in the outer marked solid. Additional positive pressure on the physical vessel boundary is not an input. Mechanically supported forces inside the tested solid require their own stress terms.

## Which part of a cross-section is controlled by the period?

Let \(D\) be the outer marked solid, \(W\) the vessel interior and \(G=W\setminus\overline D\) the gap. Both the original harmonic guide \(H\) and the candidate \(B\) are divergence-free and tangent to both boundary tori of \(G\). At physical laboratory azimuth \(\phi\) the gap cuts out a set \(G_\phi\) in the meridional \((R,Z)\)-plane with area element \(dA=dR\,dZ\). The unit longitudinal direction is \(e_\phi\). The flux of either field through \(G_\phi\) is independent of \(\phi\), by the divergence theorem on the region between two sections. The same holds for \(W\) and \(D\).

Choose a fixed circular annulus \(C\subset G_\phi\) for every \(\phi\), centred on the section point \((R_0,0)\). Every point \(y=(R,Z)\in C\) sweeps an ordinary spatial circle about the laboratory axis. Put \(K=B-H\), fix the positive toroidal orientation, and write

\[
  u(y)={1\over2\pi}\int_0^{2\pi} K_\phi(y,\phi)\,d\phi,\qquad
  E={1\over2\pi}\int_0^{2\pi}\int_{G_\phi\setminus C}K_\phi\,dA\,d\phi .
\]

The signed flux excess of the gap, in webers, is exactly

\[
  \Delta\Phi_G=\int_C u(y)\,dA+E .
\]

This follows by splitting each cut and applying Fubini on the fixed part. In a vacuum gap \(K^\flat\) is closed. Each circle in \(C\) represents the full physical longitude in the gap. Indeed at fixed poloidal angle the circle can be moved radially to the original vessel's longitude graph, keeping the same poloidal angle throughout the deformation. Hence every such circle has the same period difference \(\Delta\Gamma_\ell\), and \(u(R,Z)=\Delta\Gamma_\ell/(2\pi R)\). The meridional period can take any value. In particular, if the original wall circulation is imposed, the entire common part contributes zero. All periods here follow a complete physical circuit around all \(N\) cells. [Toroidal currents, fluxes and cylindrical coordinates, Boozer, Fig. 1](https://massless.info/images/Rev_Boozer.pdf#page=5)

Define \(\bar A_f=(2\pi)^{-1}\int|G_\phi\setminus C|\,d\phi\), the mean area outside \(C\) in each cut. If \(B_\phi\le M\) and \(H_\phi\ge h\) on that remainder, then \(E\le(M-h)\bar A_f\). With \(A_{\rm eff}=V_D/(2\pi R_{\min,D})\) and \(F_D(B)=\Phi_D(B)/A_{\rm eff}\), the measured full-vessel flux error \(\Delta\Phi_W\) gives

\[
  F_D(B)\ \ge\ F_D(H)+{\Delta\Phi_W\over A_{\rm eff}}
  -{\Delta\Gamma_\ell\over 2\pi A_{\rm eff}}\int_C {dA\over R}
  -(M-h){\bar A_f\over A_{\rm eff}}.                         \tag{1}
\]

Equation (1) separates a change of cut flux, a change of the longitudinal magnetic drive and the part of each meridional cut left uncontrolled by the circular periods. A perfect conductor with its original initial flux and \(n\times E_{\rm electric}=0\) supplies \(\Delta\Phi_W=0\) by Faraday's law. Static perfect conduction alone does not prescribe the magnetic longitudinal period. The drive constraint must apply to the actual wall trace on the gap side.

## The physical N-220 geometry

In minor-radius units let \(A\in(33/64,17/32)\) be the fixed limiting radius of the outer magnetic mark. Choose \(\eta\le1/4000\) and take the shaping sufficiently weak that every vessel cross-section has radial graph between \(1-\eta\) and \(1+\eta\), and every outer marked section is between \(A-\eta\) and \(A+\eta\). Uniform convergence of the physical marked embeddings and the prescribed graph allow these choices for the same device. Use \(C=\{A+\eta<r<1-\eta\}\) in every cut. With minor scale \(\ell_0\),

\[
\begin{split}
 \bar A_f&\le4\pi\ell_0^2\eta(1+A),\qquad |C|\le\pi\ell_0^2(1-A^2),\\
 A_{\rm eff}&\ge\pi\ell_0^2(A-\eta)^2,\qquad
 \bar A_f/A_{\rm eff}\le1/120,\quad |C|/A_{\rm eff}\le25/8 .
\end{split}
\]

The lower bound on effective area follows by integrating \(R/R_{\min,D}\ge1\) over the circular disk contained in every marked section. The term \(4\pi\ell_0^2\eta(1+A)\) is the sum of the areas of the two rings covering the uncontrolled inner and outer radii. It involves no derivative of either boundary. [Original physical embedding and guide](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Two fixed marked radii](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

Normalize the original guide toward 5 T. For all sufficiently weak shapes one also has \(H_\phi\ge4.99\,\mathrm T\) throughout the gap, \(F_D(H)\ge4.9995\,\mathrm T\), \(\delta=\sup_D|(R-R_0)/R|\le0.001\), and inner-core fraction at least 0.77 of \(V_D\). These are asymptotic existence conditions or directly checkable finite-device inputs. No numerical upper threshold on the wall amplitude is claimed.

Assume a candidate peak \(M\le5.05\,\mathrm T\) and original vessel flux and drive. The uncontrolled contribution in (1) costs at most \(0.06/120=0.0005\,\mathrm T\), giving \(F_D(B)\ge4.999\,\mathrm T\). In contrast, internal weak MHD balance and the actual magnetic edge traction give

\[
 F_D(B)^2+\mu_0(2-\delta)\langle P\rangle_D\le(1+\delta)M^2 .
\]

Here \(\langle P\rangle_D\ge0.77(320000)\,\mathrm{Pa}\) and \(\mu_0\ge1.25\,10^{-6}\) in SI. Substitution forces \(F_D(B)<4.992\,\mathrm T\), yielding the contradiction. Internal free sheets cancel in the weak stress identity. The gap needs no interior plasma or impressed current in the source-free version; the proof permits magnetic shear, islands, arbitrary smooth currents, or free interfaces inside \(D\) if its boundary conditions and measured pressure hold. [N-253 transverse stress identity](shaped-wall-transverse-virial.md)

## If a winding supplies the missing gap flux

Keep the same caps, whole-vessel flux and original wall longitudinal period. Allow curl in the gap. The loss of marked flux then exceeds \(0.0075\,\mathrm T\,A_{\rm eff}\). If every complete circle in \(C\) had \(u(y)\le0.002\,\mathrm T\), the gap could gain at most

\[
 \big[0.002(25/8)+0.06/120\big]\,\mathrm T\,A_{\rm eff}
 =0.00675\,\mathrm T\,A_{\rm eff}.
\]

Consequently some such circle must have \(\oint K^\flat>2\pi R(0.002\,\mathrm T)\). Give the ribbon joining that circle to the physical wall longitude the orientation with the circle as positive boundary. In magnetostatics its total signed crossing current, including any current sheets, satisfies \(\mu_0 I_{\rm ribbon}=\oint K^\flat\) because the wall difference is zero and \(H^\flat\) is closed. With \(R\ge4\times10^9\,\mathrm m\) it exceeds **\(3.9\times10^{13}\,\mathrm A\)**. This is a poloidal current summed over a full-turn ribbon. It is distinct from the C1 enclosed toroidal current and from an individual winding-conductor rating. If a current lies on the wall itself, specify the inner trace and include only the currents on the chosen side when applying Ampère's law.

The N-253 smooth straight-cylinder example keeps the complete vessel flux and increases the exterior axial field, changing the longitudinal drive. The N-251 impressed-flux construction keeps the external field unchanged by placing current in the gap. Both evade the current-free, fixed-drive hypotheses of (1); the current-carrying alternative must still satisfy the ribbon bound at the specified peak. The N-222 pressure-bearing branch has its own marks, period ensemble and pressure law. This result applies to N-222 or to any proposed replacement only if its outer magnetic region, flux, drive, pressure volume and force support have the values used here. It does not add the flux preparation or peak cap to the five device criteria. [N-251 supported-winding construction](shaped-wall-warped-pressure-jet.md) · [N-222 equilibrium operating conditions](../reasoning/2026-12-10-shaped-wall-equilibrium/README.md)

Lean verifies **section_identity**, **fringe_upper**, **common_ring_geometry**, **marked_flux_lower**, **nominal_marked_flux_upper**, **source_free_excludes**, **required_circle** and **nominal_ribbon_current**. The physical period homotopy, Faraday and Ampère inputs and N-220 geometric convergence are manuscript reductions. [Lean source](../../PlasmaLean/Theory/Equilibrium/SectionFlux.lean)
