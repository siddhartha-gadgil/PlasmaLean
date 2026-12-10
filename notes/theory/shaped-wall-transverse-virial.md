# The pressure and cut flux inside the outer mark impose a peak field

| Field | Value |
| --- | --- |
| ID | N-253 |
| Kind | Static equilibrium obstruction, counterexample and formalization |
| Addresses | G-4, G-8, Q-20 |
| Depends on | N-220 for the marked solids, N-228 for weak stress conventions, N-238 for the free pressure sheet |
| Dependency requirement | Measured toroidal magnetic flux inside the actual outer magnetic surface, nonnegative excess pressure, no separate material forces in the control volume |
| Produces | A finite-bend peak-field bound for smooth equilibria and free sheets, a 5.05 T exclusion, and a straight-cylinder example at fixed vessel flux |
| Status | The stress reduction and counterexample are proved below. Lean verifies contraction, volume and surface estimates, flux inequality and numerical implications. |
| Last updated | 2026-12-10 |

**An equilibrium with the original cut flux inside the outer N-220 mark cannot fit under 5.05 T if the inner marked core carries 320 kPa of excess pressure at 5 T reference guide strength.** This holds for every sufficiently weakly shaped member. Neither net current, pressure monotonicity nor a foliation between the marks enters the proof. The pressure must stay at least at its exterior value throughout the control volume. A distant conducting vessel preserves a different flux unless the flux between the vessel and the outer mark is also controlled.

## Exact transverse stress test

Let \(D\) be the solid bounded by the outer marked torus, \(V=|D|\), \(R\) laboratory cylindrical radius, \(R_0\) the major radius and \(Z\) height. In N-220's embedding, \(R=R_0+x\), \(Z=y\), and \(s=R_0\phi\) has metric coefficient \((1+x/R_0)^2\). The physical displacement \(X=(R-R_0)e_R+Z e_Z\) is smooth and single valued on \(D\), which stays away from the laboratory axis. In the radial, vertical and toroidal orthonormal frame, \(\nabla X=\mathrm{diag}(1,1,\psi)\) with \(\psi=(R-R_0)/R\). The last eigenvalue comes from the derivative of \(e_R\). Put \(|\psi|\le\delta<1\). [N-220 embedding and metric](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

Take static isotropic MHD and subtract the constant edge pressure \(p_e\) from its stress. The excess \(P=p-p_e\) is nonnegative. Define

\[
 T=\left(P+{|B|^2\over2\mu_0}\right)\mathrm{Id}-{B\otimes B\over\mu_0}.
\]

Assume \(\operatorname{div}T=0\) distributionally, including at internal sheets. A free magnetic sheet satisfies this condition when \(B\cdot n=0\) on each side and \(p+|B|^2/(2\mu_0)\) agrees across it. On \(\partial D\) use the actual magnetic traction, equal to \(|B_{\mathrm{edge}}|^2n/(2\mu_0)\) after subtracting \(p_e\). The exterior trace may be used for a free sheet at the boundary itself. A mechanically supported sheet or liner inside \(D\) contributes its force moment, which would have to be measured separately. Windings outside \(D\) enter through the measured boundary trace. [Weak stress and traction conventions](shaped-wall-stress-obstruction.md)

With normalized volume average \(\langle g\rangle=V^{-1}\int_Dg\,dV\), weak balance gives the following equality in \(\mathrm T^2\):

\[
 {1\over V}\int_{\partial D}|B_{\mathrm{edge}}|^2 X\cdot n\,dA
 =\left\langle2\mu_0(2+\psi)P+2B_\phi^2+
                      \psi(|B|^2-2B_\phi^2)\right\rangle .
\]

The cross sections of the outer mark are small smooth perturbations of a circle; in particular they are star-shaped about \(R_0,Z=0\) and \(X\cdot n\ge0\). If \(M\) bounds the field throughout \(D\) and on the boundary trace, the divergence theorem gives a left side at most \(M^2\langle2+\psi\rangle\le(2+\delta)M^2\). In the volume, \(\big||B|^2-2B_\phi^2\big|\le M^2\) and the entire pressure coefficient is at least \(2\mu_0(2-\delta)\). Hence

\[
 (1+\delta)M^2\ \ge\ \langle B_\phi^2\rangle+
                        \mu_0(2-\delta)\langle P\rangle. \tag{1}
\]

There is no upper bound on the pressure in this estimate. For a transverse cut at constant physical azimuth, \(\Phi=\int_{D_\phi} B_\phi\,dR\,dZ\) is the same on every section by tangency and divergence freedom. The volume element is \(R\,dR\,dZ\,d\phi\). Thus \(2\pi\Phi/V=\langle B_\phi/R\rangle\) and Cauchy–Schwarz gives

\[
 \langle B_\phi^2\rangle\ge
 { (2\pi\Phi/V)^2 \over \langle R^{-2}\rangle}
 \ge F^2,\qquad F={2\pi R_{\min}\Phi\over V}.
\]

The normalized flux \(F\) has units of teslas. It uses the full outer *marked solid*, including the plasma core, rather than only the annulus between the marks.

## The two marked solids

The original inner radius lies between \(15/32\) and \(31/64\), and the outer between \(33/64\) and \(17/32\) in minor-radius units in the weak-shaping limit. The corresponding sections converge to circles in the physical frame uniformly in the cell, while \(R/R_0\to1\). The inner/outer volume fraction therefore has limit at least \((15/17)^2>0.778\). For sufficiently small shaping it exceeds \(0.77\), and \(\delta\le0.001\). [Marked radii and transform enclosures](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

If the outer marked flux matches that of the actual filled N-220 guide \(H\) scaled to 5 T, then \(F=\langle(R_{\min}/R)H_\phi\rangle\to5\,\mathrm T\) because the physical guide converges uniformly there and \(R_{\min}/R_{\max}\to1\). It suffices to measure \(F\ge4.999\,\mathrm T\), even without exact matching. With \(P\ge320000\,\mathrm{Pa}\) on the inner core and \(P\ge0\) elsewhere, (1) gives

\[
 1.001 M^2\ge (4.999)^2+
            1.25\times10^{-6}(1.999)(0.77)(320000)
             =25.605693\ \mathrm{T}^2>1.001(5.05)^2\ \mathrm{T}^2 .
\]

The corresponding finite-input lower bound is \(M>5.057\,\mathrm T\). The conditions on volume, bending and matched-guide flux are uniform conclusions for sufficiently weak shaping; no explicit amplitude threshold follows here. In the limit, retaining only the quoted interval bound for the radii gives \(M^2\ge25+2\mu_0(320000)(15/17)^2-o(1)\). This control-volume test allows an arbitrary smooth field or free interfaces throughout the outer mark.

The **distant vessel flux alone** gives a higher pressure threshold in a device with no independently supported forces inside the vessel and a magnetic edge at \(p_e\). Apply (1) to its entire interior. The limiting inner-core volume fraction is at least \((15/32)^2>0.219\), so it exceeds \(0.21\) for sufficiently weak shaping. If the whole vessel has the same \(F\ge4.999\,\mathrm T\) and \(\delta\le0.001\), a core at \(1.10\,\mathrm{MPa}\) gives mean excess pressure at least \(231\,\mathrm{kPa}\). Already \(220\,\mathrm{kPa}\) of volume-averaged excess excludes 5.05 T under those flux and bend inputs. This version requires no flux measurement on a marked torus. At \(320\,\mathrm{kPa}\) the lower bound on the whole-vessel mean from the protected core alone is much smaller.

On the particular N-238 sheet the original guide fills the plasma right up to the free edge. The local jump gives the stronger exact condition \(|B_{\rm out}|^2=|H|^2+2\mu_0\Delta p\) without a flux measurement. For a hypothetical \(320\,\mathrm{kPa}\) member at 5 T guide normalization, the limiting exterior requirement is \(\sqrt{25+2\mu_0(320000)}\simeq5.0798\,\mathrm T\). A 4.9999 T local interior lower bound already gives an exterior field above 5.079 T. N-238 proves existence in a small-pressure interval; this check does not assert that the interval reaches 320 kPa. [Free sheet and supported winding](shaped-wall-tilted-sheet.md)

## Why flux at the distant vessel is insufficient

There is an explicit smooth counterexample in the straight periodic cylinder that underlies the slender limit. Its axial coordinate is periodic with arbitrary length. Normalize the material radius to one and take \(a,b\) in the respective marked radius intervals above. The original field is \(5e_s\) teslas. Choose a smooth nondecreasing \(\chi\) rising from zero to one within \(a<r<b\) and a smooth bump \(0\le f\le1\) supported there such that \(L=\int_a^b f^2\,dr/r>0.03\). This is possible since \(\log(b/a)\ge\log(33/31)>0.062\). For \(5\le c\le5.05\) define

\[
 S=25+(c^2-25)\chi,\quad
 K^2={\mu_0(320000)-(c^2-25)/2\over L},\quad
 B_\theta=K f,\quad B_s=\sqrt{S-K^2 f^2},
\]
\[
 p(r)={c^2-S(r)\over2\mu_0}
           +{K^2\over\mu_0}\int_r^b f(u)^2\,{du\over u}.
\]

Take \(f=0\) outside its support, with the integral constant to the left of \(a\) and zero to the right of \(b\). The numerator defining \(K^2\) stays positive and \(K^2<13.45\,\mathrm T^2<25\,\mathrm T^2\), so the fields are smooth. The exact screw-pinch equation \(p'+(|B|^2)'/(2\mu_0)=-B_\theta^2/(\mu_0r)\) follows by differentiation. The protected core has \(B=5e_s\), \(p=320\,\mathrm{kPa}\); the outer gap is vacuum at \(B=c e_s\). The pressure is monotone, the peak field is \(c\), and the toroidal current enclosed by either marked circle is zero. Intermediate circles carry nonzero enclosed current. [Freidberg, *Ideal MHD*, Ch. 5, screw-pinch radial balance](https://www.cambridge.org/core/books/abs/ideal-mhd/equilibrium-onedimensional-configurations/611F4B794D9C6541921CB9DCE17D7A3D)

The normalized whole-vessel axial flux \(2\int_0^1 B_s r\,dr\) varies continuously with \(c\). At \(c=5\) it is strictly below 5. At 5.05 the exterior gain is \(0.05(1-b^2)>0.0358\,\mathrm T\). In the annulus \(5-B_s=(25-S+K^2f^2)/(5+B_s)\le K^2 f^2/5\), so the normalized annular loss is at most \(2b^2 K^2L/5<0.018\,\mathrm T\). These inequalities use \(b\le17/32\) and \(1.25\times10^{-6}\le\mu_0\le1.26\times10^{-6}\) in SI units. Some \(c\in(5,5.05)\) therefore matches the entire vessel flux exactly. Flux has moved from the outer marked solid into the exterior annulus. The endpoint field-line turns of this cylinder are zero; it proves a limitation on the straight-limit argument and supplies no perturbed equilibrium on the actual N-220 tori.

The Lean module proves **stress_contraction**, **density_floor**, **boundary_work_upper**, **flux_mean_square**, **volume_pressure_bound**, **nominal_peak**, **free_sheet_peak** and **cylinder_flux_compensation**. The last theorem applies the intermediate value theorem to the continuous cylinder flux under the two derived endpoint estimates. The Euclidean weak stress identity with actual boundary traction, the convergence of the marked geometry and the explicit cylinder equilibrium are manuscript inputs or calculations. [Lean module](../../PlasmaLean/Theory/Equilibrium/ToroidalTransverseVirial.lean)

[The outer-gap flux calculation](shaped-wall-cross-section-flux.md) obtains the marked flux from the original vessel flux and wall circulation. [Finite-time sheath traction](shaped-wall-sheath-traction.md) derives a related test for a conducting vessel with a kinetic edge.
