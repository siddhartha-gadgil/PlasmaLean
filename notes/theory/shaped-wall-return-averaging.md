# Returning electrons require new cold pressure at the material

| Field | Value |
| --- | --- |
| ID | N-423 |
| Kind | Finite-time recurrence bound for a nonnegative material spectrum, with a conditional transfer to the shaped guide |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-275 physical kinetic model, N-398 dilation of the weak shaped wall, N-404 and N-411 pressure windows, N-417/N-419/N-422 actual wall preparations, N-421 inner inflow |
| Requires | A stationary specular wall, zero electric field and complete returning trajectories. The planar theorem uses a constant tangent magnetic field, and a spatially homogeneous trace or an area mean over the full tangential torus. The shaped transfer uses a fixed smooth material prototype and sufficiently large dilation. |
| Produces | A multiplicative bound on recurrence between two windows, a required regenerated cold electron pressure above 159,334 Pa for the tested preparations in the plane, and a test using only total pressure and kinetic energy for arbitrary D/e spectra. |
| Status | Planar orbit parametrization, optical-history disintegration and the finite-dilation limit are manuscript proofs. Lean verifies the finite-window sandwich for a nonnegative periodic function, uniform multiplicity ratio, stock and survival bounds, and physical constants. |
| Last updated | 11 December 2026 |

The nominal N-417, N-419 and N-422 wall histories require **more than 99.5% of the late cold electron \(K/\gamma\) moment to be regenerated after an early material encounter**, if the cold electrons complete their flights in a purely magnetic half-space. Two windows of 4 µs in the finite 1.5 s gate suffice. The required regenerated material population carries over **239,002 J/m³ of kinetic energy and 159,334 Pa of scalar pressure**. These are means of material trace densities. They carry different units from gross incident power, and counting them supplies no absorbed-energy debit. A genuinely collisionless closed gas fails the test. [Fixed-energy spectra](shaped-wall-conservative-edge-trace.md) · [Matched grazing repair](shaped-wall-grazing-thermal-trace.md) · [Angular correction preserving the radial laws](shaped-wall-pressure-matched-edge.md)

## The finite-window recurrence inequality

Take the half-space \(x>0\) with a specular wall at \(x=0\), \(E=0\) and constant \(B\) along the \(z\) direction. Parametrize a departing momentum by \(p_x>0,p_y,p_z\). Magnetic rotation preserves \(r=|p|\), \(p_z\), and the canonical tangential momentum \(p_y+qBx\) in this orientation. In the normal plane the free path is circular with angular speed \(|q|B/(\gamma m)\). It reaches \(x=0\) with the same \(p_y,p_z\) and reversed \(p_x\). The specular reflection restores the exact departure momentum. Its first return takes a time \(0<\tau(p)\le2\pi\gamma m/(|q|B)\) and translates the wall position by a fixed tangential vector \(\Delta(p)\). The maximum depth is at most \(2r/(|q|B)\). The zero-normal-velocity plane has zero \(d^3p\) measure for the kinetic densities under study. A specular second wall or a supplied inner surface cutting a counted arc changes this return map. [Canonical magnetic orbits](shaped-wall-canonical-belt.md) · [Curved-wall return geometry](shaped-wall-curved-belt-momentum.md)

In the collisionless half-space the trace satisfies \(f(t+\tau,y+\Delta,p)=f(t,y,p)\). Thus the wall-area mean at fixed departing \(p\) is \(\tau\)-periodic on the available gate when the tangent directions are periodic and the entire area is included. The same is true pointwise for a spatially uniform wall prototype. Finite-gate recurrence suffices: a representative phase profile on a complete period inside the gate extends periodically to the line and agrees almost everywhere on the gate. The translation need not have a finite spatial period. An observation on a partial patch of a spatially varying planar wall does not in general have this time periodicity.

Let \(I_e,I_l\) be disjoint equal windows of duration \(L\), with \(I_e\) earlier. For each departing momentum fix \(\phi=t\bmod\tau\), and write \(N_e,N_l\) for the numbers of phase representatives in the two half-open windows. For almost every \(\phi\), each count equals \(\lfloor L/\tau\rfloor\) or \(\lfloor L/\tau\rfloor+1\). When \(0<\tau\le\tau_*<L\),
\[
 R^{-1}\le N_l/N_e\le R,\qquad R=L/(L-\tau_*).
\]
For any nonnegative weight depending only on the recurring momentum, the two window integrals of the collisionless spectrum lie within these relative factors. Equivalently, the integral of any nonnegative periodic waveform over one window lies between the two adjacent integer multiples of its period mass. This controls pulses concentrated in tiny parts of a gyrophase and arbitrary pitch distributions, without any bound on their maximum. Use plain \(d^3p\), including both specular halves, for a material moment. If using a one-way flux observable, include its normal-speed factor in the momentum weight. [Checked interval-integral inequality](../../PlasmaLean/Design/WallReturnAveraging.lean)

For a nonnegative kinetic gain and a nonnegative loss rate along the arcs, pair each late representative with **all** early representatives at its phase, equally weighted, translating the spatial footpoint on each pair. The mild identity gives
\[
 f_l=e^{-A_{el}}f_e+G_{el},
\]
where \(A_{el}\) is the accumulated loss along all intervening returns, and \(G_{el}\ge0\) is the surviving integrated gain since that early encounter. After the phase pairing and momentum, time and area averages denote the three terms by \(W_l,S_{\rm old},G\), respectively. The initial term before attenuation has multiplicity \(N_l/N_e\) relative to the early window. Consequently
\[
 W_l=S_{\rm old}+G,\qquad 0\le S_{\rm old}\le R W_e .
\]
If each paired history has \(A_{el}\le A_*\), also \(S_{\rm old}\ge e^{-A_*}W_e/R\). For a general measured hazard the exact lower comparison retains the pair-weighted survival multiplying the early trace. Losses alone can never explain \(W_l>R W_e\). An upper bound on the dose alone gives no upper bound on an unrestricted inhomogeneous gain source. With BGK, \(G_{el}\) counts velocity-space density last refreshed during the intervening history. It can include the same electrons whose old velocities were lost.

## What the measured pressure requires

Take \(w=p\cdot v/3\), in joules, at each momentum. The relativistic mass shell gives \(3w=K+K/\gamma\). For the electron define \(W=\int(K/\gamma)f_e\,d^3p=3p_e-U_e\). In the first 4 µs the measured total pressure is below 480665 Pa; throughout the last 4 µs it exceeds 640000 Pa. For each tested prototype \(p_e=p/2\), and the full electron energy is constant with \(149.8<U_e/(ne_0)<150\) eV, \(n=3\times10^{22}\ {\rm m}^{-3}\). Thus \(W_e^{\rm all}<979.33\ {\rm J/m^3}\) early, \(W_l^{\rm all}>239020.5\ {\rm J/m^3}\) late, and the two averages differ by more than \(239002.5\ {\rm J/m^3}\). [Finite pressure windows](shaped-wall-pressure-driven-refill.md)

Select \(\gamma\le1.0062\), which contains the full low and warm belts and every compact correction packet. At higher \(\gamma\) the only time-varying N-417 component is a decreasing ultra-relativistic shell. N-419 replaces it by a fixed thermal background and a nonnegative, time-independent multiple of that shell. The N-422 angular correction preserves every radial integral. Thus the high contribution to \(W\) is nonincreasing in all three cases. The cold \(W_l-W_e\) exceeds \(239002.5\) and \(W_e<979.33\).

At \(B\ge4.9\) T, the cold electron return time is below \(7.34\) ps and its depth below \(78\) µm. Equal 4 µs windows give \(R<1.000002\); even the central 2 µs of each window gives \(R<1.000004\). Subtracting \(RW_e\) from \(W_l\) proves \(G>239002\ {\rm J/m^3}\) and \(G>0.995 W_l\). The refreshed energy moment with weight \(K\) is at least \(G\) and its actual refreshed scalar pressure is at least \(2G/3\), since \(w=(\gamma+1)(K/\gamma)/3\). If the two cold window means are individually known only to within \(1000\ {\rm J/m^3}\) of the prescribed means, the planar test still forces \(G>237002\ {\rm J/m^3}\). No density, temperature or positivity assumptions on a fitted Maxwellian are used here. [Spectral balance and certified margins](../../PlasmaLean/Design/WallReturnAveraging.lean)

If the **actual gas on the paired trajectories** also satisfies the N-416 bounds for neutral D/e with zero matched tilt, the required optical depth can be priced despite variable targets. Write \(P_0=955137\) Pa. Energy matching gives \(n\theta e_0\le P_0\), since \(3n\theta e_0\le U_{\rm gas}\le3p_{\rm gas}\), and \(24\le\theta\le600\) eV. For quadratic momentum energy \(E\) in eV, the cutoff gives \(K/e_0\ge E/c_0\), \(c_0=1.0031\), and \(K/\gamma\le E e_0\). The Gaussian lower bound on the true number partition therefore bounds every target by
\[
 \frac{P_0/e_0}{(2\pi m_e e_0)^{3/2}}\,
 H(E),\qquad H(E)=\sup_{24\le\theta\le600}\theta^{-5/2}e^{-E/(c_0\theta)} .
\]
The supremum occurs at \(2E/(5c_0)\) clipped to the temperature interval. Thus the cold \(K/\gamma\) integral of this common upper density is bounded by \(2P_0/\sqrt{\pi}\) times \(\int_0^\infty E^{3/2}H(E)\,dE\). On the two endpoint pieces, setting \(v=E/(c_0\theta)\) gives complementary halves of the gamma integral split at \(v=5/2\). The middle piece integrates \(1/E\). Altogether the cap is
\[
 P_0 c_0^{5/2}\left[\frac32+\frac2{\sqrt{\pi}}(2.5/e)^{5/2}\log25\right]
 <4.32\times10^6\ {\rm J/m^3}.
\]
Here \(e\) is Euler's number. The four scalar factors are bounded by \(1.008,1.13,0.82,3.22\), respectively; the exponential Taylor sum to degree 12 at 3.22 exceeds 25. Along each history of dose \(A\), positivity and the same radial envelope bound the new density by \(1-e^{-A}\) times the envelope. If essentially all paired histories had dose at most 0.055, then \(G\le0.055(4.32\times10^6)=237600\ {\rm J/m^3}\). The measured rise therefore requires **dose greater than 0.055 on a positive-measure family of paired histories**, including in the shaped result below. Fixed-point integrated rates at individual gas locations do not measure these moving histories. [Variable matched targets](shaped-wall-variable-target-refill.md)

## A version without a prescribed spectrum

The same comparison works for an arbitrary mixture whose massive species have these magnetic returns. Let \(p_e,p_l\) now denote early and late **total scalar pressure**, and \(U_e,U_l\) the corresponding total kinetic-energy means. Choose \(\Gamma>1\) and assume the common recurrence factor for \(\gamma\le\Gamma\) satisfies \(R\le1+1/\Gamma\). The omitted nonnegative \(K/\gamma\) moment at late time is at most \(U_l/\Gamma\), and the early retained moment is at most \(3p_e-U_e\). Since \(U_e\le3p_e\), the regenerated retained moment therefore satisfies
\[
 G\ \ge\ 3[p_l-(1+1/\Gamma)p_e]
              -(1+1/\Gamma)(U_l-U_e).
\]
Only the two measured pressures and the change in energy enter. Arbitrary changes in species counts or angular shape do not affect this necessity, provided all gains and losses are included in the physical histories. If the measured stock grows, its displayed contribution must be kept.

For a purely magnetic closed D/e half-space with equal early and late stock, the nominal two **total** pressures give the following values. The larger D period sets the common \(R\). The depth is a sufficient upper bound on all selected free flights; the full tangential torus is observed.

| Retained species and \(\Gamma\) | Sufficient depth at 4.9 T | Required regenerated \(K/\gamma\) on 4 µs windows |
| --- | ---: | ---: |
| D/e, \(\Gamma=4\) | 10 m | \(>117506\ {\rm J/m^3}\) |
| D/e, \(\Gamma=11\) | 29 m | \(>346900\ {\rm J/m^3}\) |
| Electrons alone, \(\Gamma=100\), measured \(p_e^{\rm electron}=p_e/2,\ p_l^{\rm electron}=p_l/2\) and fixed electron stock | 7 cm | \(>231792\ {\rm J/m^3}\) |

For D at \(\Gamma=11\), \(\tau_*<295\) ns, hence \(R<12/11\). For electrons at \(\Gamma=100\), \(\tau_*<0.74\) ns and \(R<1.01\). The third entry uses the separate electron pressure readout. The first two permit any split of the total pressure between species. A pressure supplied by fields or neutrals would require the charged kinetic part separately.

## Transfer for a fixed physical shaped-wall spectrum

Fix one of the smooth N-417/N-419/N-422 wall prototypes and one weak N-398 member with the static, nonvanishing 4.9–5.1 T tangent guide. Under uniform dilation its material curvature and physical field derivatives tend to zero uniformly. In local physical coordinates the gas and field converge to a planar half-space and its constant tangent guide on every fixed bounded neighborhood. Give the smooth material trace in each local normal frame as in the candidate, or assume uniform convergence of the actual measured trace to this prototype on the regions used. Require zero electric field and a physical mild specular history throughout every selected return between the thought experiment's two windows. For the cold electron cutoff a complete gas layer of 80 µm over the whole material suffices for the following sufficiently-large-dilation argument. A local alternative must cover the full tangential motion over the gate, potentially tens of thousands of kilometres. A short patch around an impact alone does not determine this comparison. [Physical fields under dilation](shaped-wall-curved-belt-momentum.md) · [Transport with an inner inflow boundary](shaped-wall-transported-thermal-edge.md)

Use the central 2 µs of the early and late windows, retaining room between the early integration window and the ends of the pulse. Integrate late material states backwards, first in the planar limit. On the bounded selected momentum ball, remove a neighborhood of zero normal speed so small that the removed late \(K/\gamma\) integral is less than any chosen tolerance. The fixed smooth prototype is bounded on the compact set, so this is legitimate even for extremely grazing belts. On the remaining compact set the planar first returns are uniformly transverse and have a positive minimum time. Thus the number of reflections on any paired path in the finite gate has a finite upper bound. The tangential motion is bounded by the maximum retained speed times the gate length. In a chart of that fixed physical radius, continuous dependence of the smooth free flow and of its successive simple wall roots gives uniform convergence of all these reflected segments and collision times as dilation increases. The upper bound on the number can be immense. It stays finite for each fixed cutoff. The frozen depth is strictly below 78 µm, leaving room for this perturbation.

For each late state, take the list of early encounter indices given by the **planar** phase pairing. Follow exactly those return indices in the actual gas. Their actual times differ uniformly little from the planar early times and remain in the gate. Values of the actual smooth early trace converge uniformly there to the corresponding translated planar values. This works at jumps in the number of early representatives, since the same finite list is used in both calculations for each late state. The contribution of every attenuated old trace is at most its nonattenuated early value. The surviving Duhamel gains along these actual histories, averaged over the chosen indices, must therefore make up at least \(239002\ {\rm J/m^3}\) minus an arbitrarily small additive tolerance for all sufficiently large finite dilations. For example one can retain **more than \(239000\ {\rm J/m^3}\)**. This gives a positive-area patch contradiction for a closed collisionless gas and tests the gain of a reacting or relaxing gas without assuming convergence of its collision rate. The local pressure and incoming power at the material do not imply the required complete-flight hypothesis. The N-421/N-422 thin open layer supplies independent inflow at its inner surface.

## Comparison with the heat that a renewed population carries

Under the N-416 gas-side target bounds, the returning electrons produced by thermal relaxation can carry less than 566 J/m³ of the late moment at the allowed count and peak heat. The requirement above exceeds 239,000 J/m³. This additional test excludes the specified thermal source for every nonnegative rate, and a longer pair of windows also fails the integrated heat limit. [Thermal aperture bound](shaped-wall-thermal-return-aperture.md)
