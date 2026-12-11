# Opposite bulk drifts in the shaped-wall gas layer

| Field | Value |
|---|---|
| ID | N-370 |
| Kind | Counterexample |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-275 common-rate BGK moment matching, N-350 initial wall distribution, N-358 mass-shell crossing law, N-365 common-gain test |
| Requires | Laboratory raw pressure thermometry, local charge neutrality and zero total particle current, semiclassical electron occupation, specular initial trace, a nonvanishing tangent field at the material |
| Produces | A smooth instantaneous layer in which every common lower bound for the normalized BGK gains carries less than \(0.00007\) W/m². A separate material preparation exceeds the 50 m/s momentum budget while staying below 597 W/m². |
| Status | Constructed at one time. The boost, occupation, normalization, overlap integration and numerical margins have compiled Lean checks. The profiles and change of variables are derived below. |
| Last updated | 11 December 2026 |
| Difficulty / barrier | A finite-pulse obstruction without momentum information would need to control which gains individual particle histories encounter over time. |

Two short sublayers of the original vessel can have the same laboratory pressure and opposite, nearly cold collective velocities. Their locally matched electron distributions barely overlap. The material can simultaneously have a low gross charged power and the prescribed raw temperatures. The results apply to the initial data of a fixed harmonic guide with \(E=0\), including the instantaneous Maxwell charge and current constraints. [Magnetized wall refill](shaped-wall-magnetized-wall-refill.md) · [BGK closure](shaped-wall-causal-burn.md)

## Two exact local equilibria

Write \(e_0=1.602176634\,10^{-19}\) J/eV, \(c=299792458\) m/s and \(P=480652.9902\) Pa. The proper number densities are \(n_e^*=4\,10^{22}\) and \(n_D^*=n_T^*=2\,10^{22}\) m\(^{-3}\). The common proper energy temperature is \(\tau=0.0008\,e_0\) J. This temperature describes the centered equilibrium. The edge readout is one third of the lab stress trace divided by the lab number. Use the SI masses \(m_e=9.1093837139\,10^{-31}\), \(m_D=3.3435837768\,10^{-27}\) and \(m_T=5.0073567512\,10^{-27}\) kg.

For each species set \(E_s(p)=\sqrt{m_s^2c^4+c^2|p|^2}\), \(K_s=E_s-m_sc^2\), and define the proper kinetic-energy partition function and radial distribution by
\[
 Z_s=\int_{\mathbb R^3}e^{-K_s(p)/\tau}\,d^3p,\qquad
 F_{s,0}(p)=(n_s^*/Z_s)e^{-K_s(p)/\tau}.
\]
Choose a unit direction \(e\) in Cartesian space. In each interior plateau use one of the two Lorentz boosts
\[
 F_{s,\pm}(p)=\frac{n_s^*}{Z_s}
 \exp\!\left[\frac{m_s c^2-\Gamma(E_s(p)\mp w e\cdot p)}{\tau}\right],
 \qquad \Gamma=(1-w^2/c^2)^{-1/2}.
\]
This is exactly in the common-velocity, common-energy-temperature exponential family matched by the laboratory BGK gain. Each state supplies its own prescribed lab species numbers, energy and momentum, hence each is its own target. In the N-365 exponent convention its temperature parameter in joules is \(\tau/\Gamma\). The sign of \(e\) has no effect on the radial normalization.

For completeness, resolving \(p\) parallel and perpendicular to \(e\) gives \(E^*=\Gamma(E\mp w p_\parallel)\), \(p_\parallel^*=\Gamma(p_\parallel\mp wE/c^2)\) and \(p_\perp^*=p_\perp\). These formulas preserve \(E^2-c^2|p|^2=m^2c^4\). Differentiating the parallel momentum at fixed \(p_\perp\) gives \(dp_\parallel^*/dp_\parallel=\Gamma(1\mp wp_\parallel/E)=E^*/E\), hence \(d^3p/E=d^3p^*/E^*\). In the number integral \(E/E^*=\Gamma(1\pm w p_\parallel^*/E^*)\), and the odd term integrates to zero. It follows that \(n_s=\Gamma n_s^*\) for either sign, and that each species has mean velocity \(\pm we\). The total charge four-current is zero in either plateau. Since \(E^*\ge m_sc^2\), the highest lab occupation is \(n_s^*/Z_s\). The pointwise inequality \(K_s(p)\le |p|^2/(2m_s)\) gives \(Z_s\ge (2\pi m_s\tau)^{3/2}\). For electrons the ratio of peak occupation to \(2/h^3\) is thus at most \(0.29282\), with \(h=6.62607015\,10^{-34}\) J s. [Covariant moment and wall-crossing identities](shaped-wall-drifting-thermal-wall.md)

## Exact tuning to the same raw pressure

Radial integration by parts gives \(\langle p\cdot v_s\rangle_*=3\tau\). Use \(K_s\le p\cdot v_s\le2K_s\) to enclose the proper kinetic mean by \(1.5\tau\le\langle K_s\rangle_*\le3\tau\). The proper pressure and enthalpy density are
\[
 p_*=\tau\sum_s n_s^*=10.2539304576\ {\rm Pa},\qquad
 H=\sum_s n_s^*(m_s c^2+\langle K_s\rangle_*+\tau).
\]
In the proper frame the energy-stress tensor is \(\operatorname{diag}(H-p_*,p_*,p_*,p_*)\). Boosting along \(e\) adds \((\Gamma^2-1)H\) to its parallel stress and preserves its two transverse stresses. Choose
\[
 y=\Gamma^2-1=3(P-p_*)/H,\qquad w=c\sqrt{y/(1+y)}.
\]
Both lab raw pressures are then exactly \(P\). The enclosures \(1.50141769\,10^{13}<H<1.50141770\,10^{13}\) Pa and \(9.60377\,10^{-8}<y<9.60379\,10^{-8}\) imply \(92905<w<92906\) m/s. The lab pressure temperature of species \(s\), expressed as an energy, is
\[
 \frac{\tau+(y/3)(m_sc^2+\langle K_s\rangle_*+\tau)}{\Gamma}.
\]
The three readings are approximately \(0.01716,\ 60.04403,\ 89.92164\) eV for electrons, D and T. All are below 90 eV even using the upper bound \(3\tau\) on the proper kinetic mean. Thus the preparations meet the separate 100 eV readings in addition to the summed edge inequality.

## An upper bound on every common lower profile

Let \(L(p)\) be any nonnegative profile below the two normalized electron gains. It can depend on the full momentum. Pointwise, the geometric mean removes the tilt exactly and gives
\[
 L(p)\le\sqrt{F_{e,+}(p)F_{e,-}(p)}
 =F_{e,0}(p)\exp[-(\Gamma-1)E_e(p)/\tau]
 \le F_{e,0}(p)e^{-d},\qquad d=(\Gamma-1)m_ec^2/\tau.
\]
Rationalizing \(\Gamma-1=y/(\Gamma+1)\) gives \(d>30.67\). For every unit measurement normal \(n\), radiality gives the exact angular average \(1/4\) of the incoming cosine. Therefore even when all momentum magnitudes are counted,
\[
 \int_{p\cdot n>0}K_e|v_e\cdot n| L\,d^3p
 \ \le\ e^{-d}\frac{n_e^*c}{4}\langle K_e\rangle_*
 \ \le\ e^{-d}\frac{3n_e^*c\tau}{4}
 \ <\ 0.00007\ {\rm W/m^2}.
\]
The flux of either gain evaluated individually can be much larger. The estimate limits how much flux any pointwise lower profile can guarantee in every part of this collar. It applies to truncated energy balls and arbitrarily chosen angular supports. [Compiled gain and integrated flux bound](../../PlasmaLean/Design/OppositeBulkDrifts.lean)

## A low-power material trace on the same preparation

At the material use the even N-350 distribution along the actual local guide. It has the same \(P\), zero total charge and particle current, raw species temperatures \(99.6678\) eV and gross charged incidence below 600 W/m². Each smooth species profile contains an almost filled cold momentum ball and rare high-momentum beams along both guide directions. Small smoothing and beam corrections can be chosen to give \(Q<596\) W/m². Both layers with opposite drift can lie strictly inside the exterior 0.83 µm of gas. Choose disjoint open plateaus and smooth nonnegative cutoff weights supported away from the material that sum to at most one. In the collar take the corresponding convex combination of the two boosted distributions and the smooth extension of the material law supplied by N-350. Density, current, mechanical pressure and the electron phase density are linear in the distribution. Thus the interpolant has exactly \(P\) throughout, zero charge and particle current and a valid occupation ceiling. For each species the deficit \(100e_0 n_s-p_s\) remains positive. Changes in \(n_s\) between the plateaus and the material are allowed. The wall keeps its specular trace and its low incidence, and the two pure sublayers keep their original matched gains. [Initial distributions on the actual shaped wall](shaped-wall-gyrotropic-isobaric-slab.md)

## The material measurements also allow excess net momentum

A separate comparison is available directly at the material. Boost the preceding N-350 wall law by \(w_0=100\) m/s along its local tangent magnetic direction. The boost keeps the specular trace, the electron occupation and the vanishing total charge four-current. Write \(N_s\) for the unboosted one-way number crossing per unit area and time. The boost preserves the crossing measure \(v_n\,d^3p\) because the normal momentum is fixed and \(d^3p/E\) is invariant. The unboosted distributions are even in their parallel momentum, so the tangential term in the transformed energy has zero crossing integral. Thus
\[
 Q'=\Gamma_0 Q+(\Gamma_0-1)c^2\sum_s m_sN_s .
\]
For a filled ball of density \(n_s\), radius \(R_s=h(3n_s/(8\pi))^{1/3}\), the cosine integral and \(|v|\le |p|/m_s\) give \(m_sN_s\le3n_sR_s/16\). Inserting \(n_e=1.505\,10^{22}\) and \(n_D=n_T=n_e/2\) gives a summed upper bound \(0.000040771\) kg/(m² s). Ball smoothing converges in the crossing moment. The sparse beam contributions tend to zero since their number fractions tend to zero and \(|v_n|\le c\). Choose the smoothing and beams with \(\sum_s m_sN_s<0.0000411\) and \(Q<596\) simultaneously. The boost has \(\Gamma_0<1.00000000000006\) and \((\Gamma_0-1)c^2<5001\) m²/s², so \(Q'<597\) W/m².

Let \(E_b,\Pi_\parallel,\rho_b\) be the unboosted total energy density including rest energy, parallel stress and rest-mass density. The lab longitudinal momentum density and lab rest-mass density satisfy
\[
 |g'|/\rho'=\Gamma_0 w_0(E_b+\Pi_\parallel)/(\rho_b c^2)\ge\Gamma_0 w_0>100\ {\rm m/s}.
\]
The pressure increases by \(y_0(E_b+\Pi_\parallel)/3\), where \(y_0=\Gamma_0^2-1\). Here \(\rho_b=6.28546\,10^{-5}\ {\rm kg/m^3}\) to the stated precision and \(0\le E_b+\Pi_\parallel-\rho_b c^2\le6P\), since \(U\le3P\) and \(\Pi_\parallel\le3P\). The increase is below \(0.211\) Pa. For each individual species the analogous inequality gives an increase below \(0.001\) eV in the pressure-per-particle reading. The measurements still satisfy all the specified numerical bounds. If exactly \(P\) is desired for this second example, choose the unboosted target pressure in \([P-0.22\,{\rm Pa},P]\) and retune the beam fractions continuously as in N-350. The boosted total crosses \(P\) by the intermediate value theorem. The wall-power, mass-crossing and thermometer margins hold throughout this compact tuning interval by fixing sufficiently narrow smoothing and sufficiently high finite beam momenta.

These constructions satisfy the instantaneous moment and trace requirements. The BGK equation can change mixtures away from the pure plateaus. An evolution maintaining the pressure, thermometers and material cap for the entire operating interval has yet to be exhibited. N-376 subsequently obtained a finite-pulse bound by counting births in the actual local gains and following their repeated impacts, under the indicated layer and rate measurements. [Forward emission estimate](shaped-wall-emitted-wall-returns.md) [Small-drift finite-pulse obstruction](shaped-wall-magnetized-wall-refill.md)

## Verification

`boost_mass_shell`, `lab_number`, `peak_occupation`, `tune_pressure`, `enthalpy_trial`, `boost_trial`, `debit_trial` and `species_thermometer` check the mass-shell algebra, normalized count, proper-frame occupation and pressure budget. `gain_product`, `common_gain` and `opposite_plateau_flux` check the normalized overlap and the flux integral. `mix_bound`, `material_ball_trial`, `material_gamma_trial`, `boosted_wall_trial` and `boosted_momentum` address mixing and the second wall preparation, using the N-358 crossing transformation and evenness identity. The module builds without warnings. All 18 theorems were audited and use only `propext`, `Classical.choice` and `Quot.sound`. The constructions of the smooth plateau fields and the wall beam fractions are analytic arguments in this note and N-350. [Lean module](../../PlasmaLean/Design/OppositeBulkDrifts.lean)
