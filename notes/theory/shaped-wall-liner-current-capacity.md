# How much current can fit between the hot core and the liner?

| Field | Value |
|---|---|
| ID | N-325 |
| Kind | Meridional circulation and kinetic current bound on a finite annular section |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-318 exterior harmonic period and wide third surface, N-322 selection of a close magnetic liner |
| Dependency requirement | The four-metre, weakly shaped N-318 branch, the two specified meridional circulations, and the charge-carrier inventory on the chosen section |
| Produces | Minimum radial width or carrier density for a smooth current layer, tolerance to trace errors, and an electric endpoint test on a finite pulse |
| Status | Lean verifies the circular-limit period bound, its persistence given convergence, the signed carrier measure inequality, polar area estimate and numerical thresholds. The identification of the periods on the shaped torus uses the N-318 geometric construction and the physical Ampère–Maxwell law. |
| Last updated | 11 December 2026 |

The wide N-318 tilted sheet requires **over 8 MA** of toroidal current in order to maintain the difference between its two meridional magnetic circulations. A selected liner within 40 μm of the core leaves room for **less than 6.83 MA** of conduction at the nominal density, even if every charge moves at light speed in the most favorable direction. This excludes all stationary, carrier-only replacements of the sheet confined to that gap at the stated density. The bound also applies with broad velocity spectra, charge counterstreams, nonaxisymmetric currents and a finite-width distribution that reaches all the way to the liner. [Fixed-guide pressure equilibrium](shaped-wall-fixed-guide-tilted-sheet.md) · [Close liner and kinetic first contact](shaped-wall-thermal-sheet-first-contact.md) · [Lean results](../../PlasmaLean/Design/LinerCurrentCapacity.lean)

## Measure the period on a single meridional cut

Use the proposed wider core with fixed dimensionless radius \(0.68<A<0.70\) and physical minor-length unit \(\ell=4\) m. Fix a toroidal angle and take the planar section there. Let \(C_i\) be the meridian of the actual third magnetic surface. Use its interior guide trace. Let \(C_o\) be the corresponding meridian of a closed stable liner, using the vacuum-side trace immediately inside the liner. Orient both curves positively about the plasma disk and orient their intervening annular section \(D\) by the same right-hand rule. The guide circulation on \(C_i\) vanishes since the guide is curl-free on its spanning disk. On the exterior side, the one-form of the vacuum is closed. Its integrals on \(C_o\) and the exterior side of the third surface agree exactly by Stokes on the intervening annulus. This is the meridional period of the actual harmonic field. The reasoning needs no pointwise match of the two boundary fields after smoothing.

Write \(I_B=(\oint_{C_o}B^\flat-\oint_{C_i}B^\flat)/\mu_0\). The N-318 exterior invariant curve converges in a fixed real norm to the cylinder with meridional speed \(v=A\rho z\), \(\rho=\sqrt2/8\), and axial speed \(z>0\) in tesla. Thus

\[
 I_B\longrightarrow {2\pi\ell A^2\rho z\over\mu_0},\qquad
 z^2(1+A^2/32)=25+2\mu_0(480652.9902).
\]

For \(1.256\times10^{-6}\le\mu_0\le1.257\times10^{-6}\) the axial component exceeds 5 T throughout the wide bracket. Using \(\rho>0.176\), \(\pi>3.14\) and \(A>0.68\) gives a limiting circulation difference exceeding 10.22 T m. In particular \(I_B>8\times10^6\) A persists for every sufficiently weak shape for a fixed chosen limiting radius in the bracket. The shaping cutoff is existential. The enclosed current at the original two interior C1 marks can still be zero. A supported conductor further outside the section does not cross this cut. [N-318 harmonic continuation and wider placement](shaped-wall-fixed-guide-tilted-sheet.md) · [CODATA 2022 SI constants](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=45)

The section of the third surface is a polar graph about the circular axis, converging in \(C^1\) to a circle of radius below 2.80 m. For each such device choose the enclosing liner sufficiently close in \(C^1\) that both sections are ordered polar graphs, both circumferences are below 18 m, both radii are below 2.81 m and their largest radial separation is \(w\le40\,\mu\mathrm m\). The N-318 exterior invariant tori accumulate on the third torus in this topology, and the ideal energy condition holds for sufficiently close enclosing liners. This selection can be imposed together with the earlier normal-distance and area conditions in N-322. For the polar radii \(r_i(\theta),r_o(\theta)\), the planar section has area

\[
 |D|=\int_0^{2\pi}\frac{r_o^2-r_i^2}{2}\,d\theta
 \le 2\pi(2.81)w<7.1\times10^{-4}\ {\rm m^2}.
\]

Only the width in this particular section enters Ampère's law. A bound on Euclidean distance to the plasma taken alone would need to be related to these polar sections. [Enciso, Luque and Peralta-Salas, Theorem 6.2 and Corollary 6.3](https://arxiv.org/pdf/2104.08149#page=25)

## Test all smooth carriers at once

Let \(N_+,N_-\) denote the integrals over \(D\) of each sign's number density in units of elementary charge. For example the tritons and deuterons each count once and a fully stripped helium ion counts twice. Their units after integration are \({\rm m^{-1}}\). The signed toroidal projection of the current satisfies

\[
 I_{\rm cond}=\int_D j\cdot n\,dA\ \le\ ec(N_++N_-).
\]

Indeed each charge-weighted velocity distribution is a nonnegative measure and each signed normal velocity lies between \(-c\) and \(c\). Integrating gives the inequality regardless of temperature or preferred direction. This permits using measured inventories without a pointwise density cap or pointwise neutrality. For the stated test assume \(N_++N_-\le2(10^{20})|D|\), as holds for a neutral plasma with charge density per sign everywhere at most \(e\,10^{20}\ {\rm m^{-3}}\). Here the upper bound is an explicit assumption about the repair, while \(10^{20}\ {\rm m^{-3}}\) is the charge-number density of each sign in the initial N-320 hot state. At the measured section,

\[
 I_{\rm cond}\le9.61\times10^9 |D| <6.83\ {\rm MA},\qquad
 I_B-I_{\rm cond}>1.17\ {\rm MA}.
\]

In equilibrium Ampère's law requires equality of the two currents. This stationary exclusion needs no assumption about pressure isotropy, omnigeneity, loss fractions or reactions. It is independent of the duration the candidate is meant to operate. A more than **47 μm** maximum radial width is necessary at the same density and the 2.81 m radial ceiling, by inserting 47 μm into the polar area bound and using \(\pi<3.15\). Keeping the 40 μm section instead requires a charge-number density averaged over both signs and over the section exceeding **\(1.17\times10^{20}\ {\rm m^{-3}}\)**. These conditions are necessary. The participating carriers would have to deliver a large signed current even if there were space for them.

The estimate tolerates field errors on the two loops. At the same 40 μm width and bounded inventory, stationarity requires the difference of the candidate circulations to decrease by more than \(\mu_0(1.17\ {\rm MA})>1.46\) T m. The change of each integral is at most its loop length times the supremum of the magnetic trace error there. Since both lengths are below 18 m, the sum of the required supremum errors exceeds **81 mT**. For example, allowing 40 mT error on each loop still excludes a stationary carrier-only repair. Altering either field in the intervening volume while preserving both measured periods leaves this test unchanged. In the circular limit current and circumference both grow proportionally to \(\ell\), so a larger device with a fixed physical gap does not remove their ratio.

## Finite pulse and displacement current

Use the same two fixed loops and their fixed cut. For fields with the required traces, the integral Ampère–Maxwell law averaged over \([0,T]\) gives

\[
 T\big(\overline I_B-\overline I_{\rm cond}\big)
 =\epsilon_0\big[\Phi_E(T)-\Phi_E(0)\big],\qquad
 \Phi_E(t)=\int_D E(t)\cdot n\,dA .
\]

The same current deficit holds if the magnetic-period requirement and charge inventory hold on average over the gate. Writing \(\Delta\overline E_n=[\Phi_E(T)-\Phi_E(0)]/|D|\), and using \(\epsilon_0<8.86\times10^{-12}\) F/m, this gives \(\Delta\overline E_n>(1.85\times10^{20})T\) V/m with \(T\) in seconds. At 1.5 s the endpoint change exceeds **\(2.7\times10^{20}\) V/m** in the direction fixed by the circulation. Equal endpoint fluxes already exclude every positive duration in this class. Endpoint flux, or a bound on it, is essential in the time-dependent test. Matter outside the cut, material surface currents on a loop, a layer extended into the hot core, or a field with different periods require their own accounting. These estimates leave the general stellarator and the existence of a thicker, stable, self-consistent transition open. [Integral Ampère–Maxwell law](https://openstax.org/books/university-physics-volume-2/pages/16-key-equations) · [Earlier localized sheet-current and electric-endpoint test](sharp-sheets-finite-pulse.md)
