# A radiating kinetic burn and a test for photon escape

| Field | Value |
|---|---|
| ID | N-261 |
| Kind | Finite-time kinetic construction, charged pressure and photon transport |
| Addresses | G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-242, N-256, N-258 |
| Dependency requirement | The N-258 charged mixture and certified microscopic reaction, a specified electron–ion free–free slowing law, and a common isotropic collision rate |
| Produces | A four-percent burn with radiation loss, finite electron temperature and pressure bounds, and a separate Compton first-scattering test |
| Status | The homogeneous kinetic construction and emissivity normalization have manuscript proofs. Lean checks the energy, electron, pressure and first-scattering estimates. |
| Last updated | 10 December 2026 |

At the N-258 initial densities and temperatures, **four percent of the fuel still burns before 6.2 s** when electrons continuously lose energy to an optically thin electron–ion bremsstrahlung model. The loss law reproduces the NRL free–free power for nonrelativistic thermal electrons and applies to the actual evolving electron distribution. The burn and fuel-temperature estimates hold up to twice that law's nominal strength. With a common collision frequency at least \(1\,\mathrm{s}^{-1}\), actual electrons stay above 11.86 keV. At the gate, charged pressure exceeds **884 kPa** at nominal strength and **729 kPa** at double strength. These are constructive results for a homogeneous kinetic surrogate with isotropic CM emission; the coefficient multiplier tests sensitivity to this cooling law. [Closed charged mixture and cross-section certificate](shaped-wall-coupled-collisional-burn.md) · [NRL Plasma Formulary, rates of energy loss, Eq. 30](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2019.pdf#page=59) · [Lean bounds](../../PlasmaLean/Design/RadiativeBurnPulse.lean)

## A cooling operation on the actual electrons

Use the original \(n_0=5\times10^{19}\,\mathrm{m}^{-3}\) of each fuel, two electrons per pair, initial temperature 15 keV, energy-matched four-species BGK relaxation and the selected N-256 reaction with both incident momentum energies below 200 keV. Keep all born alphas in the charged collisional mixture and use the zero conditional CM dipole of the original angular law. For burn fraction \(b\) the electron count is \(n_e=2n_0\). The ion factor entering electron–ion bremsstrahlung is \(Z_2=\sum_i Z_i^2n_i=2n_0(1+b)\), since each new alpha has charge number two.

Let \(A=1.69\times10^{-38}\) be the NRL coefficient when \(n_e,Z_2\) are in m⁻³, electron temperature is expressed in eV and power density is in W/m³. Let \(j_{\rm eV}=1.602176634\times10^{-19}\) joules per eV. For SI electron momentum and speed use the individual power and radial friction

\[
 C=A\sqrt{\frac{\pi m_e}{8j_{\rm eV}}},\qquad
 L(p,t)=\lambda(t) C Z_2(t)|v(p)|,\qquad
 \dot p=-\lambda(t) C Z_2(t)\,p/|p| \quad (p\ne0).
\]

Take \(\lambda=1\) for the nominal model, or any prescribed measurable \(0\le\lambda(t)\le2\). An electron reaching zero momentum stays there until its next collision refresh. Along a radiation-only segment the momentum modulus is \((|p_0|-C\int\lambda Z_2\,dt)_+\); its kinetic energy decreases by exactly the time integral of \(L\). Adding an isotropic photon energy source of this bolometric strength balances the emitted energy. A nonrelativistic Maxwellian has mean speed \(\sqrt{8j_{\rm eV}T_{\rm eV}/(\pi m_e)}\), giving exactly \(A n_e Z_2\sqrt{T_{\rm eV}}\) at \(\lambda=1\). The model uses a stationary-ion emissivity and continuous average energy loss. It does not specify a photon spectrum or resolve individual photon and ion recoil. Emission and the isotropic distributions carry zero *mean vector* momentum here.

This defines a positive homogeneous evolution, including at zero speed. In the electron Duhamel formula push each initial or collision-gain distribution through the explicit radial transport before applying its survival weight. The initial and gain weights sum to one for each electron. For local existence, one may use the integrated drag coefficient as a scalar unknown with bounded rate determined by \(b\). A thermal radial momentum density \(g(r)=\mathrm{const}\,r^2 e^{-K(r)/\theta}\) transported by a dose \(d\) becomes \(g(r+d)\,dr\) for \(r>0\), with the missing integral at zero. Its dependence on \(d\) is Lipschitz in the total-variation norm weighted by \(1+K\): bound translations by \(\int(1+K)|g'|\) and the zero-atom mass change by \(\sup g\,|\Delta d|\). Both bounds are uniform on compact positive temperature intervals. The same thermal family is locally Lipschitz in \(\theta\). These bounds, the temperature inversion and the bounded bilinear nuclear source of N-258 give a local solution by the integral-equation contraction on a sufficiently short interval. Nonnegative gains, bounded losses and the bounds below continue it to the gate. The rotationally invariant evolution remains compatible with \(E=0\) and the actual static magnetic guide on the homogeneous solution. A finite-vessel embedding needs regularity and finite-propagation control for its own edge model.

## Why emission cannot quench this burn in the specified model

The relativistic electron mean speed can be bounded without assuming that the surviving electrons are thermal. For an individual Jüttner target at \(\theta\), in energy units with \(c=1\), put \(a=\theta/m_e\). Using \(v\,dp=dK\), the radial numerator for the mean speed is proportional to \(\int(2m_eK+K^2)e^{-K/\theta}\,dK\). The thermal normalization relative to a Gaussian in momentum is

\[
 Z_{\rm rel}=\mathbb E[(1+a x)\sqrt{1+a x/2}]\ge 1+3a/2,
 \qquad x\sim\operatorname{Gamma}(3/2,1).
\]

The exact ratio of its mean speed to the classical mean at the same temperature is \((1+a)/Z_{\rm rel}\le1\). Each radiation-only characteristic lowers \(|v|\), hence a positive mixture of refreshed laws with source temperatures at most 44 keV also has mean speed bounded by the classical mean at 44 keV. The temperature upper bound already holds with cooling: the initial charged energy is below 94 keV per pair, the mean upper alpha addition is below 4110 keV per reaction, and the charged energy can only decrease from emission between reaction additions. The N-258 energy matching gives \(1.5(4-b)\theta\le U\le94+4110b\), hence \(\theta<44\) up to four-percent burn.

Divide the population power by \(n_0 j_{\rm keV}\), with \(j_{\rm keV}=1.602176634\times10^{-16}\) J/keV. The upper limit \(A (10^{20})(1.04\times10^{20})\sqrt{44000}/(n_0 j_{\rm keV})\) is 4.603 keV per initial pair per second, rounded up. We use 4.7 at nominal strength and 9.4 at double strength. This estimates the actual radiating electron distribution by monotone transport, through the given density and atomic charge factors.

At the initial 15 keV, replacing a D and a T by one alpha never increases the energy of the matched thermal reference. Thus \(U\ge U_0\) suffices for \(\theta\ge15\). As long as this condition has held, the certified N-258 envelope gives \(b'\ge0.005(1.749-20b)\). The mean net charged addition is at least \(3020 b'\) keV per initial pair per second. Up to the gate it exceeds 14.32 in those units, whereas the radiative power is below 9.4. Consequently \(U'>4.9\) there even at the largest multiplier. This closes the bootstrap: at an attempted first departure from \(U\ge U_0\), the strictly positive energy-growth margin persists locally by continuity of the burn rate and of the mean speed against the bounded cooling multiplier. Thus the matched temperature remains in 15–44 keV, the fuel comparison remains valid and the same integrating factor gives the first four-percent crossing before 6.2 s. The actual surviving D/T pressure temperatures remain above 10 keV. [Microscopic lower bound and finite burn clock](shaped-wall-coupled-collisional-burn.md)

For \(q=p\cdot v/2\) one has \(dq/dK=(1+\gamma^{-2})/2\le1\). The two electrons' actual half pressure trace \(Q_e\), per initial fuel pair, starts at 45 keV. Its BGK target is \(3\theta\ge45\), and radiation drains at most 9.4 keV/s from it. If \(\nu(t)\ge1\,\mathrm{s}^{-1}\), the integrating-factor comparison at \(Q_e=35.6\) gives \(Q_e\ge35.6\) keV, so the actual pressure temperature is at least \(35.6/3>11.86\) keV. This last estimate has a frequency hypothesis. The burn and fuel comparisons allow any nonnegative locally integrable common rate.

All particles' kinetic energy minus half pressure trace is nonnegative. Its electron value \(K-q=K^2/[2(K+m_e)]\) increases with speed and is lowered by the radiation transport. The total correction therefore remains below the N-258 upper bound of 16 keV per pair, including the unrelaxed portion of the alpha source and all thermalized ash. At the gate \(U\ge210.8-Q_\gamma\), where \(Q_\gamma\) is emitted energy per pair. Taking all emitted energy away from the charges gives

\[
 p_{\rm charged}\ge n_0 j_{\rm keV}\,(2/3)[210.8-Q_\gamma-16],\qquad
 Q_\gamma<6.2(4.7)\ \text{nominally},\qquad Q_\gamma<6.2(9.4)\ \text{at double strength}.
\]

This yields the pressure floors quoted above. At the initial hot point the charged pressure is about 481 kPa. Even this irreversible internal energy conversion leaves a substantial additional pressure obligation at four-percent burn. Photon production by itself earns no electrical credit. In a finite causal region radiation occupies the material or radiation inventory until it exits or is absorbed. Absorption returns energy to the relevant material or charged ledger, and collection at a blanket requires arrival, deposition and conversion on the chosen cycle. Electron–electron bremsstrahlung, quantum Gaunt factors, ion motion, cyclotron radiation, inverse processes and full Coulomb evolution require their own rates. The factor of two is an allowance on the specified radial law, not a measured joint upper bound on these channels. [Relativistic thermal radiation rates and their fitted range](https://doi.org/10.1093/mnras/204.4.1269)

## A measured electron column can rule out transparent flight

For the modeled charged population, the mean electron kinetic energy is below \(1.5(44)+7.62=73.62\) keV. Each positive thermal component has this bound and cooling decreases its energy. Markov's inequality then puts at least 63% of the electrons below 200 keV; that subpopulation is isotropic. Consider a laboratory photon with energy at most 100 keV passing through **an actual interval of material with these electron data**. The rest-frame photon energy in electron-mass units satisfies \(x\le (2.4)(100)/510\) for these slower electrons, since \(\gamma(1+\beta)\le (1+200/510)+\sqrt{(1+200/510)^2-1}<2.4\).

For unpolarized scattering by free electrons the Klein–Nishina differential cross section is \((r_e^2/2)h^2[h+1/h-\sin^2\chi]\), where \(h=[1+x(1-\cos\chi)]^{-1}\). Since \(h+1/h\ge2\), it exceeds or equals \((1+2x)^{-2}\) times the Thomson angular cross section. Integration gives over 26% of the Thomson total for every accepted electron. The lab collision rate per path length includes the relative photon flux \(1-\beta\cdot\hat n\). Its angular mean is one on the isotropic energy-selected subpopulation. The omitted faster electrons add nonnegative opacity. Hence

\[
 \alpha_{\rm first\ scatter}>0.16 n_e\sigma_{\rm T},\qquad
 P(\text{no scattering to the detector})\le
     \exp\!\left[-0.16\sigma_{\rm T}\int_{\rm verified\ path}n_e\,d\ell\right].
\]

For a 6.2-light-second path at \(10^{20}\,\mathrm m^{-3}\) the lower optical depth is over 1.97. Less than 15% of such photons traverse that column unscattered. The path qualifier matters: the burn deadline alone does not establish this column, its persistence after the gate, or the fraction of the unmodeled photon spectrum below 100 keV. Compton scattering can redirect a photon, give energy to an electron, or take energy from one. A first-scattering bound rejects a transparent-flight assumption on this measured column; determining absorbed heat or eventual collection requires solving radiative transfer. [Klein–Nishina differential law, Eq. 11](https://www.govinfo.gov/content/pkg/GOVPUB-C13-45527c9fffab3eaca1a1cfefd6388d43/pdf/GOVPUB-C13-45527c9fffab3eaca1a1cfefd6388d43.pdf#page=11) · [CODATA Thomson cross section](https://physics.nist.gov/cgi-bin/cuu/Value?sigmae)
