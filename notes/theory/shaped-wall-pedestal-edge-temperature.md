# Cooling the populated edge of the relativistic pedestal

| Field | Value |
|---|---|
| ID | N-328 |
| Kind | Obstruction and explicit repair in the exact planar kinetic equilibrium |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-285 operating limits, N-318 fixed-pressure magnetic traces, N-320 thermal species, N-323 neutral Jüttner pedestal |
| Dependency requirement | Use the two ignorable planar coordinates, the actual magnetic endpoints of N-318, the N-323 tail estimate for each species at 0.41 m, and an insulated specular wall |
| Produces | An occupied cold edge and low one-way material incidence on one magnetic equilibrium, with a hot-side adjustment meeting both nominal core density and temperature floors |
| Status | Manuscript stationary solution and kinetic moments. Lean checks the bare-edge contract obstruction, mixed-temperature bounds, cold radial flux numerator, field-pressure accounting, finite-position core implication and wall bounds. |
| Last updated | 11 December 2026 |

Low gross incidence alone misses a failure of the N-323 slab. Its thermal tail at a finite wall has pressure temperature **at least 10 keV for each species**, even arbitrarily deep on the dilute side. Adding a neutral, spatially uniform 1 eV population preserves the stationary magnetic field. At its original hot preparation and a cold density fraction \(10^{-10}\), all three species now have edge pressure temperature **below 0.011 keV**. Gross kinetic incidence stays **below 15.0012 W/m²**, and an ideally insulated specular wall initially at 300 K stays at 300 K. A slight adjustment to the hot populations also meets the nominal core density and temperature floors on a finite inner half-slab. These quantities apply to the same exact planar collisionless state. [N-323 construction and finite standoff](shaped-wall-juttner-pedestal.md) · [N-285 limits of 0.1 keV, 305 K and 600 W/m²](shaped-wall-protected-pulse-performance.md)

## What the dilute hot population measures

Use the material rest frame and the kinetic trace readout \(\Theta_{\rm tr}=\int p\cdot v f\,d^3p/(3n)\) in keV. The distribution of each N-323 species is \(M_h(p)g_s(a+p_e/q_s)\), with a 15 keV relativistic Boltzmann factor and an energy-independent tangential canonical-momentum cutoff. More precisely, the cutoff can depend on \(p_e\), and stays constant when either perpendicular momentum component varies at fixed \(p_e\). For a unit vector \(i\) perpendicular to \(e\), integration by parts in \(p_i\) gives \(P_{ii}=n\Theta_h\). There are two perpendicular directions. The third diagonal entry is nonnegative since \(v\) is a positive scalar multiple of \(p\). Hence \(3n\Theta_{\rm tr}\ge2n\Theta_h\). The density is strictly positive at every finite point because the hot momentum distributions are unbounded. The N-285 edge cap therefore fails there for every species on every interval, however small the particle flux. The conclusion uses the stated lab pressure trace; an instrument measuring only the normal pressure reports 15 keV on this bare edge. [Pressure fibre identity](../../PlasmaLean/Design/JuttnerPedestal.lean) · [Finite-pulse species edge readout](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

## An exact common cold background

Add to each species a spatially constant isotropic Maxwell–Jüttner distribution \(M_{c,s}\) at \(\Theta_c=0.001\) keV with density \(\eta n_s^h\), keeping the D:T:e ratios \(1:1:2\). The full distribution is \(f_{h,s}+M_{c,s}\). In \(E=0\) the Lorentz force is orthogonal to \(\nabla_p K_s=v_s\), so this addition solves stationary Vlasov for every spatial magnetic field. It also obeys specular reflection. It contributes zero electric charge in total, zero current per species and a uniform scalar pressure \(p_c=\sum_s\eta n_s^h\Theta_c\). Ampère's equation, the magnetic field, the current profile, both magnetic endpoint values and the pressure jump are all preserved. The inner and outer absolute normal pressures become \(p_h+p_c\) and \(p_c\). For the original \(n^h_D=n^h_T=5\times10^{19},\ n^h_e=10^{20}\) in m⁻³ and \(\eta=10^{-10}\), \(p_c=3.204353268\times10^{-9}\) Pa. The exterior contains occupied cold plasma.

At any \(x\ge0.41\) m measured from the N-323 midpoint, let \(C\) be its hot density fraction and let \(H_s=\mathbb E[X_s g(a+\sum_rY_r)]<10^{-13}\) with \(X_s=K_s/\Theta_h\) under the product of the hot preparations. The mass-shell identity \(p\cdot v=K(2M+K)/(M+K)\le2K\), \(M=m_sc^2\), bounds the full hot pressure trace, including its component along \(e\). After adding the cold gas in the same frame,
\[
 3(C+\eta)\Theta_{{\rm tr},s}\le2\Theta_h H_s+3\eta\Theta_c,\qquad
 0\le\Theta_{{\rm tr},s}<0.001+\frac{10^{-12}}{\eta}\quad(\Theta_h=15\ {\rm keV}).
\]
All species are populated, so this uses no convention for zero density. The temperature cap holds for \(\eta\ge2\times10^{-11}\) with room to spare.

## One-way kinetic flux and material temperature

Isotropy of each cold species makes its one-way incident flux \(n_{c,s}\langle K_s |v_s|\rangle/4\) in SI units. This counts the incident energy of every reflection. Put \(x=K/\Theta_c,\ \tau=\Theta_c/M\le2\times10^{-6}\) including electrons. With the N-323 normalization \(Z=\int_0^\infty \sqrt{x}(1+\tau x)\sqrt{1+\tau x/2}e^{-x}dx\ge\sqrt{\pi}/2>0.88\), multiplying the normalized density by \(x|v|/c\) gives
\[
 \frac{\langle K|v|\rangle}{c\Theta_c}=
 \frac{\sqrt{2\tau}}{Z}\int_0^\infty\!\!(x^2+\tau x^3/2)e^{-x}dx
 =\frac{\sqrt{2\tau}(2+3\tau)}{Z}<0.0046 .
\]
This integral includes the unbounded cold relativistic tail. At \(\eta=10^{-10}\) the total cold density is \(2\times10^{10}\ {\rm m^{-3}}\), giving less than \(0.0012\) W/m² of cold gross incidence. The N-323 all-species hot contribution is below 15 W/m². More generally every \(2\times10^{-11}\le\eta\le5\times10^{-5}\) meets the 0.1 keV species cap and the 600 W/m² combined gross cap for the original hot preparation. A specular, stationary, perfectly conducting wall exchanges zero net particle energy. With positive heat capacity, no internal heat sources, no radiation or neutral heating, thermal insulation and initial uniform temperature 300 K, the constant material temperature solves its heat equation and stays below 305 K for every duration. The *gas* temperature in keV and the *material* temperature in kelvin are distinct measurements. Accommodation, photon or neutron energy and recombination would change this boundary model. [One-way radial flux convention](shaped-wall-electron-accommodation.md) · [N-285 material model](shaped-wall-protected-pulse-performance.md)

## Meeting both strict core floors while keeping the magnetic jump fixed

Adding cold particles to an unchanged 15 keV population makes even the hot *asymptotic* mixture temperature slightly less than 15 keV. This matters for the nominal electron floor. Take \(\eta=10^{-10}\) as the ratio of cold to new hot density and write \(n_s^0\) for the original nominal densities. Choose
\[
 \Theta_* = 15+(15-0.0005)\eta\ \mathrm{keV},\qquad
 n_s^h=(15/\Theta_*)n_s^0,\qquad n_{c,s}=\eta n_s^h .
\]
The hot partial pressure jump is still exactly \(15 n_s^0\) for each species in keV density units. Thus the full pressure jump stays 480652.9902 Pa and N-318 gives the very same magnetic endpoint pair. Use N-323's inverse quadrature with the new hot momentum marginals. It recomputes the interior magnetic profile. The two limits of hot-side density and trace temperature now strictly exceed the chosen benchmarks:
\[
 (1+\eta)\frac {15}{\Theta_*}>1,\qquad
 \frac{\Theta_*+0.001\eta}{1+\eta}>15\ {\rm keV}.
\]
The first compares the density to \(n_s^0\) and the second includes the cold pressure in the trace. Dominated convergence of the hot density and trace as \(x\to-\infty\) gives both strict inequalities throughout a finite-position inner half-slab for all three species. One may cut the inner end at any such finite plane with specular boundary. The derived excesses are very small; the particular pressure budget provides no broad core robustness margin.

The retuned hot temperature has \(50\Theta_*<750.001\) keV and \(\Theta_*/M\le0.03\) for all species. The N-323 squared rigidity margins still hold at this enlarged energy, with the same \(0.18,0.22,0.004\) T m cutoffs. Its normalized tail bound \(H_s<10^{-13}\), cold-side potential slope \(>0.99\) T and 0.41 m placement therefore apply unchanged. The hot incident-energy bound uses \(n_s^h\Theta_*=15n_s^0\) and stays below 15 W/m². The cold density is slightly smaller than before, and the edge trace is below **0.0111 keV** even with the warmer hot population. One finite slab can consequently meet both nominal density/temperature floors on its inner region and all three edge and material ceilings on its outer plane, with the original magnetic pressure jump.

The proof assumes exact planar symmetry, fully ionized collisionless species and no reacting source or sink. The fitted equilibrium at each pair of shaped-wall traces still needs a three-dimensional self-consistent realization and an admissible stable liner. This result establishes neither a burning pulse nor material performance with neutron or photon loading. [N-318 stability scope](shaped-wall-fixed-guide-tilted-sheet.md) · [Lean deductions](../../PlasmaLean/Design/PedestalEdgeTemperature.lean)
