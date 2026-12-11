# Which particle directions pass every planar depth test in an isolated pair?

| Field | Value |
|---|---|
| ID | N-403 |
| Kind | Exact magnetic orbit test, harmonic extension and angular phase-volume bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-392 semiclassical electron count and energy-tail bound, N-394 section Jacobian, N-401 deeper ion comparison |
| Requires | Planar constant tangent guide for the orbit test, specular wall spectra, and equal weights of the two transverse tangential signs for the pair interpretation. The count estimate uses positive wall traces, the electron spin ceiling and the specified raw thermometry and gross heat readout. |
| Produces | Exact angular thresholds for sharp and Poisson-averaged depth probes, and a quantitative need for compensation between direction classes at the operating densities |
| Status | The physical change of variables, Poisson integral and angular phase volume are manuscript calculations. Lean proves both threshold criteria, the semiclassical cost coefficient, the count cap and the operating fractions. |
| Last updated | 11 December 2026 |

A spectrum can satisfy normal momentum balance at one depth and fail at another. An individual equal-weight pair of directions passes the entire planar family precisely when
\[
             |p_{\perp,t}|\le\sqrt3\,|p_n|,
\]
where \(p_{\perp,t}\) is the tangential component perpendicular to the field. Concentrating all electrons in this cone costs too much gross incidence for the shaped-wall operating pressure. At an ash-free launch of 480,652 Pa, **more than 15%** of electrons by count must be outside the cone. At 636,000 Pa with no more than 10,000 Pa of helium pressure, the fraction exceeds **34%**. For sign-symmetric spectra, any successful design therefore needs some populations to compensate the positive stress excess of others. This is a restriction on methods of constructing equilibria. It permits compensation across directions, momenta and species. [Coupled depth tests](shaped-wall-depth-duality.md) · [Pressure and heat of the original wall populations](shaped-wall-gyrophase-density.md)

## A complete calculation for one pair

In momentum units let \(a=|p_n|>0,\ b=|p_{\perp,t}|\ge0,\ d=|qB|x\), with \(x\) the depth below the material. Keep the momentum radius fixed and pair the signs of the tangential component. The sign of the field-parallel component leaves the formula unchanged. After the canonical change of variables from wall to section, the contributions to wall and visible section normal stress, up to their common positive factor, are \(2a^2\) and
\[
 a\left[\sqrt{(a^2+2db-d^2)_+}+\sqrt{(a^2-2db-d^2)_+}\right].
\]
When both radicands are nonnegative, concavity bounds the mean of their square roots above by \(\sqrt{a^2-d^2}\le a\). When just one is positive, its maximum over \(d\) is \(\sqrt{a^2+b^2}\). Thus \(b^2\le3a^2\) suffices for every nonnegative depth. Conversely, if \(b^2>3a^2\), take \(d=b\). Only the positive branch contributes and \(\sqrt{a^2+b^2}>2a\). The equality case belongs to the admissible cone. Exactly grazing momenta carry zero physical crossing weight and have zero Lebesgue volume under the occupation hypothesis. A tangential reflection of one momentum pair is a comparison; drawing a conclusion for an actual equal-weight pair requires that those signs have equal occupied weight. [Physical section formula](shaped-wall-canonical-belt.md) · [Finite-gate ion example](shaped-wall-deep-skipping-stress.md)

## A smooth weight from a complex analytic function

A family of smooth averages can detect the same mechanism. Extend the pair expression evenly to signed depth and convolve the single semicircle with the Poisson kernel at scale \(y>0\). Equivalently, integrate the pair mean over physical \(d\ge0\) with probability density \(2y/[\pi(d^2+y^2)]\) in the scaled depth. For \(R^2=a^2+b^2\), the analytic function
\[
    \sqrt{z-R}\sqrt{z+R}-z,\qquad \operatorname{Im}z>0 ,
\]
uses the two principal roots. It decays at infinity and its imaginary boundary values are \(\sqrt{(R^2-x^2)_+}\). The Poisson integral therefore evaluates the smoothed square-root mean explicitly at \(z=b+iy\) as \(v-y\), where \(v=\operatorname{Im}(\sqrt{z-R}\sqrt{z+R})>0\). Squaring gives \(v^4-(a^2+y^2)v^2=b^2y^2\). Factoring its difference from the trial value \(v=a+y\) yields
\[
 (v^2-(a+y)^2)(v^2+2ay)
   = y\,[b^2y-2a(a+y)^2].
\]
Hence the smoothed mean exceeds \(a\) at some scale if and only if \(b^2>8a^2\). The choice \(y=a\) works whenever this inequality holds, since \((a+y)^2/y\ge4a\). The resulting smooth probe can supply a trial positive depth measure without numerical search. For a mixed spectrum the same physical probe has to test all momenta together. A bounded slab needs a finite-depth weight or a controlled truncation of the Poisson tail. [Poisson integral on the upper half-plane](https://complexanalysis.org/web/sec_poisson-integral-formula.html)

## What the operating density requires

Use the pitch angle \(\theta\) relative to the tangent guide and transverse gyrophase \(\phi\) measured from the wall normal. The cone is \(|\cos\phi|\ge1/2\) away from the field axis. At nonrelativistic momenta the full-sphere specular cost is \(C=r^3\sin\theta|\cos\phi|/(4m_e^2)\). The exact sublevel phase volume inside this cone is
\[
 |\{C<u,\ |\cos\phi|\ge1/2\}|
 =\frac{4m_e^2u}{3}\int_0^\pi d\theta
     \int_{|\cos\phi|\ge1/2}\frac{d\phi}{|\cos\phi|}
 =\frac{16\pi}{3}m_e^2u\log(2+\sqrt3).
\]
Multiply by \(g=2/h^3\) for the occupied count. An angular distribution inside the cone can fill sublevels preferentially; no gyrophase uniformity is assumed. The sharp linear-capacity bound from N-392 makes the power needed by a cone population of count \(k\) at least \(2/\log(2+\sqrt3)\) times the power \(Q_{\rm ball}(k)\) of an isotropic filled electron ball. This applies on the product with a normalized wall-area or wall-time measure. The full-sphere cost represents physical one-way incidence when the measured population is specular. The cone selection preserves this symmetry.

Below 10 keV the relativistic correction exceeds 0.97, and the raw 100 eV electron thermometer puts at most \(0.0152\bar n_e\) above 10 keV. The 600 W/m² gross cap bounds the low-energy count inside the cone by \(1.25\times10^{22}\ {\rm m^{-3}}\). These are bounds on measured counts, independent of an assumption that the actual spectrum has paired tangential signs. For \(p_m=p_e+p_D+p_T\) local charge balance and all three thermometers give \(\bar p_m\le2(100\,{\rm eV})\bar n_e\). Subtracting the count of low-energy cone particles and the entire high-energy tail proves both stated fractions at the indicated aggregate pressures. In a calculation with a nonsymmetric tangential spectrum the geometric count still applies, while missing partners change the section stress. A successful launch example with a radially filled cold ball already illustrates compensation between pairs. Bulk force balance, continuation through a burning gate and placement on the actual curved material are separate requirements. [Spin, SI constants and relativistic cutoff](shaped-wall-gyrophase-density.md) · [Sharp-pair and harmonic tests in Lean](../../PlasmaLean/Design/DepthSafeDirections.lean)
