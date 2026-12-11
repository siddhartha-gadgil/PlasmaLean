# A strictly positive pressure-tracking wall trace with a thermal grazing strip

| Field | Value |
|---|---|
| ID | N-419 |
| Kind | Construction in material momentum space and a necessary aperture bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-275 conservative multispecies relaxation, N-404 pressure curve, N-416 common thermal subpopulation, N-417 fixed-energy wall spectra, N-418 grazing obstruction |
| Requires | Smooth material normal, specular symmetry and neutral D/e counts of \(3.00\times10^{22}\ {\rm m}^{-3}\) each. The grazing equation uses purely magnetic transport. |
| Produces | Smooth strictly positive spectra, thermal near every grazing momentum and at every sufficiently large momentum, with the original counts, species energies and pressures exactly and gross incidence below 475 W/m². |
| Status | The smooth packet and density realizations are manuscript proofs. Lean checks the determinant, linear correction and its size, weighted convergence, interpolation and quantitative margins. |
| Last updated | 11 December 2026 |

For the entire nominal 1.5 s pressure history the material can have a **single, fixed matched Maxwell–Jüttner state at every grazing momentum**, while its total scalar pressure rises from 480,652.9902 Pa to above 637 kPa. At every point and time both species have positive density at every finite momentum, zero mean velocity, constant count, constant kinetic energy, and pressure temperature below 99.5 eV. Their combined gross one-way incident power stays below **475 W/m²**. A common finite \(R\) and common \(\epsilon>0\) work for the whole wall, both endpoints and both species. The nonthermal changes have compact momentum support inside \(\{|p|\le R,\ |p\cdot n_W|\ge\epsilon\}\). This provides boundary data satisfying the local grazing transport equation. A kinetic history in an adjacent open region has further transport constraints. [Operating pressure history](shaped-wall-full-buffer-tracking.md) · [Original compact trace](shaped-wall-conservative-edge-trace.md) · [Returning-particle test](shaped-wall-returning-trace-gap.md)

## Determine the thermal state from the actual trace moments

Write \(F^0_s,F^+_s\) for the original N-417 wall spectra, \(s=e,D\). Both have count \(n=3.00\times10^{22}\ {\rm m}^{-3}\), zero momentum by reversal, and kinetic energy \(ne_{\rm V}u_s\), where \(149.8<u_s<150\) eV and \(e_{\rm V}\) converts eV to joules. Their raw pressure per particle is respectively 50 and 99.5 eV. The two species may have different \(u_s\). The conservative BGK law matches *total* charged energy and momentum and the two species counts. The matched pair consequently has zero tilt and a single temperature \(\theta\) determined by
\[
 u_{e,{\rm th}}(\theta)+u_{D,{\rm th}}(\theta)=u_e+u_D.
\]
The equilibrium energy is strictly increasing by the positive energy variance divided by \(\theta^2\). Its range runs from zero to infinity. Thus this match is unique and is independent of wall position and of endpoint. In physical \(d^3p\) write \(M_s^*(p)=n Z_s^{-1}e^{-K_s(p)/\theta}\), with \(K_s,\theta\) measured in eV. [Matching and radial Jüttner moments](shaped-wall-causal-burn.md) · [Thermal defect estimate](shaped-wall-coupled-collisional-burn.md)

For \(m=m_sc^2/e_{\rm V}\) in eV, write \(u_{s,{\rm th}}=3\theta/2+D_s\). The energy upper bound first gives \(\theta<100\) from \(D_s\ge0\). The Jüttner bound \(D_s\le15\theta^2/(8m-6\theta)\), with \(m_e>510000\) and \(m_D>1.8\times10^9\) in these units, bounds the two defects together by 0.037 eV. Thus **\(99.85<\theta<100\) eV**. This equilibrium readily obeys the electron momentum-occupation ceiling \(g=2/h_{\rm P}^3\). Since \(K_s(p)\le |p|^2/(2m_s e_{\rm V})\), \(Z_s\ge(2\pi m_s\theta e_{\rm V})^{3/2}\). Let \(r_F=(3n/(4\pi g))^{1/3}\) and \(E_{F,s}=r_F^2/(2m_s e_{\rm V})\). N-417's sphere estimate gives \(E_{F,s}<0.000353\) eV for either mass, hence
\[
 0<M_s^*(p)/g\le M_s^*(0)/g\le
 \frac{4}{3\sqrt{\pi}}\left(\frac{E_{F,s}}{\theta}\right)^{3/2}<10^{-8}.
\]
The same numerical cap is permissible for the constructed ion spectra. Only the electron ceiling was required.

## Replace the spectrum and restore three moments exactly

Use the axial, reversal-even smooth momentum prototypes of N-417. Choose the finite ultra-shells large enough that their full-count peaks are at most \(0.98g\). The belt mollifications also have this headroom. In each species' original cold ball, both endpoints have a common open subball of strictly positive occupation; the warm endpoint contains a strictly positive multiple of the launch fill. All rotations into the material normal are smooth and independent of a tangent-frame choice.

Choose smooth even cutoffs \(0\le\chi,\rho\le1\). Let \(\chi=1\) on \([-1,1]\) and \(\chi=0\) outside \((-2,2)\). Let the radial \(\rho_R(|p|)\) be zero for \(|p|\le R/2\) and one for \(|p|\ge R\), taking \(R/2\) above every original shell of both species. With \(0<\delta<1/2\), use the fraction
\[
 a(p,n_W)=1-(1-\delta)[1-\chi((p\cdot n_W)/\epsilon)][1-\rho_R(|p|)].
\]
For either endpoint \(j\in\{0,+\}\) set \(\widetilde F_{s,j}=(1-a)F_s^j+aM_s^*\). This is precisely \(M_s^*\) on the closed strip \(|p\cdot n_W|\le\epsilon\) and at \(|p|\ge R\). On \(|p\cdot n_W|\ge2\epsilon,\ |p|\le R/2\) it equals \((1-\delta)F_s^j+\delta M_s^*\). The width \(\epsilon\) is an **absolute momentum** in \({\rm kg\,m/s}\); its angular aperture shrinks with radius. For each species and each of the four kernels \(1,K_s,w_s,K_s e_{\rm V}(v_s\cdot n_W)_+\), the raw replacement's moment converges to the original moment as \(\delta,\epsilon\downarrow0,\ R\uparrow\infty\). Indeed \(a\to0\) off the grazing plane almost everywhere, and the absolute weighted change is dominated by the corresponding kernel times \(F_s^j+M_s^*\). N-417 has compact support and \(M_s^*\) has an exponential tail. This convergence includes gross incidence in W/m² and is uniform in wall position by rotational covariance. The choice of normal orientation for the one-way flux is immaterial by specularity.

Use the three-component linear readout
\[
 L_s(F)=\int(1,K_s,w_s)F\,d^3p,\qquad
 w_s=\frac{p\cdot v_s}{3e_{\rm V}}
     =w(K_s),\qquad w(K)=\frac{K(K+2m)}{3(K+m)}.
\]
Pick three separated, strictly ordered compact radial intervals inside the common original cold subball, away from zero. On each choose a smooth, nonnegative unit-mass packet \(B_{si}\), specular and reversal-even, supported at \(0.4<|p\cdot n_W|/|p|<0.8\). Keep all three supports strictly inside that subball. Each endpoint has a positive lower margin and a positive margin below \(g\) on these supports. For all sufficiently small \(\epsilon\) the supports lie outside the doubled strip.

The moment matrix \(S_s=(L_s(B_{s1}),L_s(B_{s2}),L_s(B_{s3}))\) is invertible. At three kinetic energies \(a<b<c\) the determinant for the three columns \((1,K,w(K))^\top\) is exactly
\[
 -\frac{m^2(b-a)(c-a)(c-b)}{3(a+m)(b+m)(c+m)}<0.
\]
Indeed \(3w(K)=K+m-m^2/(K+m)\). For finite-width packets the determinant is the expectation of this formula at independent momenta drawn from the respective normalized packets, by multilinearity and Fubini. Ordered radial supports give strictly ordered kinetic energies everywhere. Thus every triple gives the same strict sign. This argument still works for momenta deep in the cold ball, where a nonrelativistic approximation \(w=2K/3\) would make the matrix singular.

Set
\[
 c_{s,j}=S_s^{-1}[L_s(F_s^j)-L_s(\widetilde F_{s,j})],\qquad
 G_{s,j}=\widetilde F_{s,j}+\sum_{i=1}^3 c_{s,j,i}B_{si}.
\]
Then each \(G_{s,j}\) has exactly the original count, energy and pressure. The fixed inverse has finite row norms, so all coefficients tend to zero. On the packet supports \(a=\delta\). Choose the parameters so that the absolute signed correction there is less than half the lower bound for \((1-\delta)F_s^j\) and less than half the upper occupation headroom. Everywhere else there is no packet correction. Consequently \(0<\delta M_s^*\le G_{s,j}<g\) globally. The packets have finite one-way flux, so by the same choice both species' corrected endpoint powers differ from their original values by less than 1 W/m² each. A common \(\delta,\epsilon,R\) suffices for four endpoints. This is an existence construction. The cold moment matrix may have a very large inverse, so these arguments supply no engineering lower bound on a usable strip width.

Use N-417's single weight \(\lambda(t)=(h(t)-480652.9902)/(956499.450498-480652.9902)\) to interpolate \(G_s=(1-\lambda)G_{s,0}+\lambda G_{s,+}\). The exact count and species kinetic energy remain fixed, the total pressure equals \(h(t)\), and the individual temperatures equal \(h(t)/(2ne_{\rm V})\). The interpolation preserves strict occupation bounds, all symmetries, the thermal strip and the high-radius thermal tail. Its combined incident power is below \(470+2<475\) W/m². The retuning has zero net startup energy cost relative to N-417, including both thermal tails. Outside the packets, inside \(|p|\le R/2\), and beyond the doubled strip, the complete time-dependent trace is exactly \((1-\delta)F_{417,s}(t)+\delta M_s^*\).

## Grazing transport and an upper bound on the strip

For a classical gas-side realization with these boundary values, the zero-tilt collision match at the wall is \(M_s^*\). At any fixed grazing momentum, holding the laboratory momentum fixed and varying the point slightly along the smooth wall stays within the strip. The time and tangential spatial derivatives therefore vanish there. The momentum derivative equals the radial \(\nabla_p M_s^*\). With \(E=0\), the magnetic force \(q_s(v_s\times B)\) annihilates this derivative. At \(p\cdot n_W=0\) the coefficient of the unknown normal spatial derivative vanishes. Finally \(\nu(M_s^*-G_s)=0\) for every finite rate. D/e alone have no accepted D–T source. These identities verify the local grazing transport equation for all times. This inference assumes boundary values determine the classical gas-side collision moments. A weak trace alone need not have that property. Nongrazing returns sample gas over a positive path length and can impose further constraints. [Returning flights](shaped-wall-returning-trace-gap.md) · [Gas-side thermal refill](shaped-wall-variable-target-refill.md)

A finite dose is unnecessary to obtain a **necessary width bound** for this new template. Its target satisfies N-416's count-temperature bounds. In \(20\le |p|^2/(2m_e e_{\rm V})\le160\) eV the isotropic lower envelope \(G_*\) has more than 11,850 J/m³ of kinetic energy with speed greater than \(2.6\times10^6\) m/s. On a sphere of radius \(r\), the one-sided angular mean of the normal cosine restricted to the thermal strip is \(u(r)^2/4\), where \(u(r)=\min(1,\epsilon/r)\). Thus the strip alone forces
\[
 Q_e>7.7025\times10^9\min(1,\epsilon/r_{160})^2\ {\rm W/m^2},\qquad
 r_{160}=\sqrt{2m_e e_{\rm V}\,160}<6.84\times10^{-24}\ {\rm kg\,m/s}.
\]
The 600 W/m² material limit requires \(\epsilon/r_{160}<2.8\times10^{-4}\), hence **\(\epsilon<1.92\times10^{-27}\ {\rm kg\,m/s}\)**. Since the constructed trace also retains \(\delta M_s^*\) everywhere, that same full annulus gives \(Q_e>7.7025\times10^9\delta\) W/m². This bounds the permitted thermal fraction by \(7.80\times10^{-8}\). Both restrictions are compatible with arbitrarily small positive choices. They apply pointwise to the present uniform wall prototypes, hence also to their area-time averaged incidence. [Thermal band in SI units](shaped-wall-variable-target-refill.md) · [Lean determinant, correction and bounds](../../PlasmaLean/Design/GrazingThermalTrace.lean)
