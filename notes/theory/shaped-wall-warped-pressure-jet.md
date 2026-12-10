# Warped pressure surfaces through an actual N-220 torus

| Field | Value |
|---|---|
| ID | N-251 |
| Kind | Local construction and scalar-equilibrium compatibility test |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220, N-235, N-250 |
| Dependency requirement | One embedded N-220 marked torus, its smooth physical-time Diophantine angles and original vacuum trace with zero meridional period |
| Produces | A smooth pressure collar with exact field and current tangency, zero net toroidal current on every leaf, uniform nonzero transform near the mark and scalar force residual flat there |
| Status | Manuscript proof for the geometric construction, recursion and smooth realization. Exact finite-width scalar force balance remains open for the specified trace. |
| Last updated | 10 December 2026 |

**Either marked N-220 torus admits a smooth collar with the original magnetic field on that torus and any prescribed pressure slope there.** The field is exactly solenoidal. Every leaf is tangent to both the magnetic field and the current, has zero poloidal Ampère circulation and carries a nonzero rotational transform. On the center torus the pressure force is exactly balanced. At a transverse label distance \(|t|\) the remaining physical force error is \(O_N(|t|^N)\) for each \(N\). This improves the signed-distance obstruction by allowing the spacing between neighboring pressure surfaces to depend on position. [Full proof and scope](../reasoning/2026-12-10-shaped-wall-equilibrium/warped-pressure-jet.md) · [Signed-distance obstruction, N-250](shaped-wall-pressure-leaf-hodge.md)

## What must change to carry pressure

Use \(2\pi\)-periodic meridional and longitudinal angles \(q^1,q^2\) that straighten the **physical magnetic flow** of the original guide \(H\) to \(\omega\) on the mark. The selected winding \(\omega^1/\omega^2\) is \(\sqrt2/8\) or \(\sqrt2/2\). Move the embedding by \(X_t=u n\). Let \(g\) be its induced metric, \(A=\sqrt{\det g}\), \(\nu=uA\), \(\alpha\) the tangential magnetic one-form, and \(b=g^{-1}\alpha\) its coordinate vector. Positive normal spacing at the mark is forced to be \(u_0=C/A_0\). Static scalar MHD in these coordinates requires
\[
d_q\alpha=0,\qquad \partial_i(\nu b^i)=0,\qquad r:=\dot\alpha(b)+\mu_0P'=0.
\]
The first two conditions hold on every constructed leaf. They make the physical force error exactly \(-r n/(\mu_0 u)\). Write \(C_\ell=(2\pi)^{-1}\oint_\ell B\cdot dl\) for the longitudinal circulation and retain the zero meridional circulation of \(H\). Taking the invariant-angle average at the mark gives
\[
C_\ell'(0)=-\mu_0P'(0)/\omega^2 .
\]
Thus demanding both magnetic periods be stationary would rule out a nonzero first pressure derivative. The longitude frequency in this identity is the second component of \(\omega\). It is measured with the magnetic parameter \(dX/ds=H\). [Fixed-device physical-time conjugacy](../reasoning/2026-12-10-shaped-wall-equilibrium/moving-sheet-extension.md)

At every higher order the derivative of the longitudinal period absorbs the mean source in the normal force equation. A periodic potential for the new closed-form coefficient solves a scalar equation along \(\omega\). Differentiating solenoidality gives a second equation along \(\omega\) for the next normal spacing. Its source integrates to zero by the divergence theorem on the two-torus. Fourier division at the single original Diophantine frequency solves both equations. Smooth Borel extension realizes the embedding jets, and a smooth change of surface coordinates removes the flat tangential velocity. A periodic elliptic solve corrects the divergence exactly, by adding an exact one-form flat at the mark. The angular smoothness required at each order is finite but increases with the order. For the fixed analytic N-220 seed the invariant-circle regularity bootstrap and return-time correction provide smooth data. A single finite-regularity estimate only supports the corresponding finite-order result. [Induction, Borel extension and elliptic projection](../reasoning/2026-12-10-shaped-wall-equilibrium/warped-pressure-jet.md)

## Exact consequences and tests on nearby leaves

With \(\langle f\rangle_\nu=\int f\nu\,dq/\int\nu\,dq\), the constructed field satisfies \(\langle r\rangle_\nu=C_\ell'\langle dq^2(b)\rangle_\nu+\mu_0P'\). When the Taylor series is the prescribed pressure data one may reset \(P'\) using this identity to eliminate the mean error exactly on every leaf. The modified profile has all the originally prescribed derivatives. The change in \(2\pi C_\ell/\mu_0\) between two leaves measures the current through a ribbon connecting their longitude loops. The meridional circulation remains zero on both.

The closed magnetic flux form \(\iota_b(\nu dq^1\wedge dq^2)\) gives a global straight poloidal angle with **physical cylindrical longitude** as the second angle. Its two periods determine a continuous rotation ratio, equal to the original transform at the mark. On a small collar its absolute value is bounded below, including on any rational leaves. Embeddedness and meridional winding one persist there. This gives exact continuum C1 geometry, with zero allowable poloidal loop current, within the constructed collar. Applying the construction separately at both marked surfaces supplies two local results. Joining them into one field throughout the region between the marks is a distinct boundary-value problem. [Physical-angle construction](../reasoning/2026-12-10-shaped-wall-equilibrium/warped-pressure-jet.md) · [Embedded C1 contract](../../PlasmaLean/Theory/Contract/EmbeddedSurfaces.lean)

On a rational leaf, homologous magnetic lines with physical magnetic periods \(T_1,T_2>0\) give the independent diagnostic
\[
\|r\|_\infty\ \ge\ \mu_0|P'|\,\frac{|T_1-T_2|}{T_1+T_2}.
\]
The longitudinal circulation derivative has the same line integral on both orbits. Subtracting their integrated force equations proves the bound. An exact equilibrium with active pressure requires equal periods. This supplies a test for an exact continuation outside the central irrational mark.

## A minimum change in the outer magnetic field

Suppose an exact smooth continuation agrees with the vacuum guide \(H\) on the inner mark, has zero enclosed toroidal current on every leaf, and sustains a monotone drop \(\Delta p>0\). Use the positive laboratory longitude clock and bounds \(R\ge R_{\min}>0\), \(|B|\le B_{\max}\) throughout the layer. For any outer longitude of length \(L_\ell\), the integral of \(B-H\) equals \(\mu_0\) times the full ribbon current. This follows from the common inner trace and the identity \(dH^\flat=0\) on the ribbon, by Stokes' theorem. The signed demand in N-252 therefore gives
\[
\|B-H\|_{\infty,\mathrm{outer}}\ L_\ell
\ \ge\ \mu_0\,\frac{2\pi R_{\min}}{B_{\max}}\,\Delta p .
\]
This restricts the outer trace even when its periods are free to change. With 320 kPa of pressure drop, a 5 T field ceiling and \(L_\ell\le1.1(2\pi R_{\min})\), the field must change by **more than 0.073 T** somewhere on the outer loop. The bound is invariant under uniform spatial dilation. [Integrated force identity](shaped-wall-poloidal-current.md) · [Lean integral and numerical bounds](../../PlasmaLean/Theory/Equilibrium/WarpedPressureJet.lean)

The length condition holds when the outer boundary is the second original marked torus at sufficiently weak shaping, with \(R_{\min}\) the actual minimum cylindrical radius in the layer inside the original tube. In unit-minor-radius coordinates its fixed-poloidal-angle curve is a graph \(r=r_\epsilon(s)\) tending to a constant in the one-cell \(C^1\) norm. The identical cells repeat around the device. The metric gives longitudinal speed \(\sqrt{(\partial_s r_\epsilon)^2+(1+x/N)^2}=1+o(1)\) uniformly in every cell. The full loop has length \(2\pi N(1+o(1))\), while \(R_{\min}=N+O(1)\). The ratio tends to one. A freely moved outer surface requires its own length estimate. [Full-turn embedding and metric](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Fixed-cell regularity of the marks](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

## Boundary and regularity limits

If the unchanged vacuum field fills an entire side and the gluing is smooth, its current vanishes at the lip, forcing \(P'=0\) there. With all pressure derivatives zero the constructed field instead agrees to all orders with the original vacuum field at the lip and permits smooth gluing there. An onset flat in the transverse coordinate can have the same order of magnitude as its force error. For a nonzero pressure gradient at the mark, shrinking the collar gives arbitrarily small relative force error. Neither the size of the resulting collar nor the error at an independently specified width has been certified. The exterior field, coils, positive-volume exact C4 equilibrium and physical C3 stability still require separate results.

Hamada's formal expansion treats prescribed toroidal surface data and transform and pressure profiles under solvability conditions. Sato and Yamada construct exact tangent fields with tangent curls by elliptic methods. Sato and Abe identify the remaining scalar equation after weighted harmonic reduction. A recent construction of exact smooth nonsymmetric equilibria of arbitrary knot type chooses its surfaces and gives a different global existence theorem. [Hamada (1972)](https://doi.org/10.1088/0029-5515/12/5/002) · [Sato and Yamada (2023)](https://doi.org/10.1063/5.0151955) · [Sato and Abe, Theorems 1.7–1.9](https://arxiv.org/html/2608.11547v1#S1.SS3) · [Enciso, Peñafiel-Tomás and Peralta-Salas (2026 preprint)](https://arxiv.org/abs/2611.21574)
