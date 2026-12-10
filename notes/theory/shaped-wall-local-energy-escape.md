# What can a calorimeter on the material wall recover?

| Field | Value |
|---|---|
| ID | N-276 |
| Kind | Energy-delivery bounds and a causal transport counterexample |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-247, N-255, N-258, N-259, N-261, N-264, N-265, N-267, N-275 |
| Dependency requirement | Actual local wall, tritium support, tagged product spectrum, collection deadline and declared microscopic or macroscopic response |
| Produces | Whole-source causal delay, minor-radius transmission estimates, a closed-fuel direct-collection exclusion and a conservative late-recovery model |
| Status | Geometric and stopped random-flight arguments are in manuscript. Lean checks the probability integral, causal distances, budgets, generator and stopped-time implications. |
| Last updated | 10 December 2026 |

**No energy from an N-275 D–T reaction can reach its material wall before 33.28 seconds** at the stated minimum minor scale. Its four-percent local burn occurs before 6.2 seconds. Even an uncollided primary neutron born during that gate cannot arrive before 147.28 seconds. This separates the established absorbed fusion gain from delivery of electricity by the burn gate. At a much smaller minor radius, up to **100 km**, the same accepted neutron spectrum gives a positive finite-horizon collection budget under the opacity and plant inputs below. Finite neutron lifetime and finite mean daughter range alone cannot prohibit eventual recovery of the energy deposited in the fuel. A finite-speed model transporting that heat to the surrounding wall gives a counterexample at every finite size. [N-275 protected core and cold material trace](shaped-wall-causal-burn.md) · [Compiled collector inequalities](../../PlasmaLean/Design/LocalEnergyEscape.lean)

## Whole-source causal delay on the N-275 geometry

Write \(\ell\) for the reference minor radius and \(d(x)\) for physical distance to the circular centreline. The latter is 1-Lipschitz in laboratory coordinates. N-265 places the entire material wall at \(d\ge .99966\ell\). N-275 initially supports tritium only at \(d\le .75\ell\) and uses \(\ell\ge4\times10^{10}\) m. Follow a triton to its reaction and follow *any part of its released energy* through any causal sequence of particles, photons, electromagnetic signals or local energy transfers until the first credited wall encounter. Concatenation bounds its initial-to-collector separation by \(ct_{\rm readout}\). Thus

\[
t_{\rm readout}\ \ge\ .24966\ell/c\ \ge 33.28\ {\rm s}.
\]

The argument includes every material point, every transition-region event and every direction. It allows subsequent reabsorptions and reemissions. An externally powered converter drawing on previously stored energy can operate before then; this does not deliver newly generated nuclear energy to the wall. The premise is original, closed tritium support, with no other tritium source at the edge. [Physical wall radius](shaped-wall-electrostatic-sheath.md) · [Core, tritium support and geometric clearance](../../PlasmaLean/Design/CausalCoreBurn.lean)

For the accepted N-258 law, let the CM quantities be \(p_*,E_n^*\). With \(c=1\) the bounds \(p_*<165,\ E_n^*<960,\ \gamma_{\rm CM}<1.00012,\ \gamma_{\rm CM}\beta_{\rm CM}<.01502\) give \(p_{n,\rm lab}<179.44\) MeV in every direction. Since \(m_n>939\) MeV, the lab speed is below \(.192c\). Allow the triton to travel at \(c\) until birth at time \(t\le6.2\) s. For an uncollided neutron,

\[
 .24966\ell\le ct+.192c(t_{\rm readout}-t).
\]

This gives the quoted 147.28 s lower bound for the earliest delivery from that gate. It applies to free primary flight. A faster secondary can change the second velocity while still obeying the first causal delay. [Two-body kinematics of the accepted channel](shaped-wall-coupled-collisional-burn.md)

**A measured standby debit gives an all-channel test.** Let \(P_{\rm wait}\) be a lower bound on required grid draw through first readout in keV electric per radius-one reference pair per second. Use \(N_\circ=n_0\,2\pi^2R\ell^2\). No newly generated nuclear energy is available at the wall at earlier readouts, while even a full thermal recovery of startup gives less electricity than the startup draw at the stated efficiencies. Any later readout has already paid \(P_{\rm wait}(.24966\ell/c)\). The original tritium inventory is at most \(.75^2N_\circ\). At the protected gate at least \(.96(.65)^2N_\circ\) tritons remain; thus at most \(.1569N_\circ\) events by that time can be credited, including the entire transition. Allow all descendants of every credited primary to deliver a total of 18.4 MeV of new nuclear energy, and return the entire initial kinetic stock \(U_0\ge90(.70)^2\) as useful heat. Taking 40% heat-to-electric and 50% grid-to-plasma efficiency ceilings, the most the gate's nuclear and thermal stocks can repay beyond startup is

\[
.4(18400)(.1569)-1.6(90)(.70)^2=1084.224\ {\rm keV/reference\ pair}.
\]

With no restriction on burn duration, allowing every original triton to react raises the ceiling to **4069.44** in the same units. If the corresponding ceiling is met or exceeded by the compulsory wait debit, positive net electricity from these tagged reactions is impossible at *every* readout, including arbitrarily late storage and full delayed heat recovery. The gate version counts only events through the specified gate; the all-stock version covers later burns as well. At the minimum scale, sustained draw of 261 kW/m³ of the radius-one reference volume is already sufficient in the gate case; 980 kW/m³ suffices in the all-stock case. The required power densities decrease as \(1/\ell\). A geometric delay does not by itself bill electricity. A fixed total wattage or a wattage per square metre has a different scaling from a measured wattage per cubic metre. Independent electricity generation, extra fuel or additional nuclear reactions change the account. [All-product and startup ledger](shaped-wall-magnet-cycle-budget.md)

Even if an unburned triton's eventual beta-decay energy is credited, its original source has the same causal wall gap. Grant its entire mass defect up to 18.7 keV, including neutrino energy. Counting primary events and original-triton decays disjointly leaves the all-stock ceiling at 4069.44 and raises the gate ceiling to at most **1087.258** keV per reference pair; **262 kW/m³** suffices at the minimum scale in that case. A prepaid external magnet independently discharged as a power supply, or an accessible non-plasma energy store, would require its own initial inventory and recharge account. [Disjoint tritium-decay and fusion accounting](shaped-wall-passive-maxwell-burn.md)

## Large-radius ballistic collection, even with a close-fitting calorimeter

Use the conservative range input \(850\le\tau_n\le900\) s for neutron rest lifetime. Lab mean flight length equals \(c\tau_n p_{n,\rm lab}/(m_nc)\), below **172.1 light-seconds**. With zero *conditional* CM dipole, \(\mathbb E[K_{n,\rm lab}\mid\text{incident pair}]=K_n^*+(\gamma_{\rm CM}-1)E_n^*\). The CM available energy is \(Q+E_{\rm CM}<17.680\) MeV and \(K_\alpha^*>3.42\) MeV. Hence that conditional mean is **below 14.38 MeV** for every accepted pair, including a nonthermal pair population. The corresponding lower bound is 13.47 MeV. Pooled isotropy alone does not imply either conditional mean. The lifetime interval is deliberately wider than the PDG determination. [N-258 CM data](shaped-wall-coupled-collisional-burn.md) · [N-267 lower bound](shaped-wall-compact-fuel-gain.md) · [PDG neutron lifetime](https://pdg.lbl.gov/2024/listings/rpp2024-list-n.pdf#page=3)

Every birth in the protected N-275 core \(d\le.65\ell\) has straight path length at least \(.349\ell\) to the surrounding material. At \(\ell\ge4\times10^{10}\) m even eventual free-neutron survival to that first wall is less than \(\exp[-.349\ell/(172.1c\,{\rm s})]<.765\). This is a pointwise angular and energetic bound, so it multiplies the mean newborn energy. N-275 itself omits neutron beta decay and scattering. This comparison replays its tagged birth source under a specified free-decay law. If the daughters affect the charged plasma during the gate, proving the same source in that modified evolution is a separate step. Additional *removal from the direct beam* can only lower its uncollided response. Crediting returning energy after scattering or decay is a different physical channel.

Use \(N_\circ=n_0\,2\pi^2R\ell^2\). At the protected gate there are exactly \(.04(.65)^2N_\circ\) protected events. The initially uniform hot portion through \(d=.70\ell\) costs at least \(2(90)(.70)^2=88.2\) keV electric per reference pair at grid-to-hot efficiency at most 50%. Even perfect direct capture and up to 40% conversion return at most **74.365 keV electric per reference pair** from the protected portion. The cold and transition startup can only add to the debit. This comparison uses the radius-one tube reference volume, and its circular sub-tube volumes follow exactly from the toroidal Jacobian. The N-275 unknowns in the smooth transition matter to the *whole* device: the protected yield is a lower bound on total births.

During the 6.2 s gate, \(cT<.05\ell\), so all other original-tritium births occur at \(d<.80\ell\). The same lifetime argument with at least \(.199\ell\) to the wall gives survival below .858. Write \(e_{\rm tr}\) for the number of other births, divided by \(N_\circ\). Even after collecting arbitrarily late, the gate's neutron-only electrical surplus per reference pair is at most

\[
.4(14380)\,[.04(.65)^2(.765)+.858 e_{\rm tr}]-88.2\quad {\rm keV}.
\]

Thus \(e_{\rm tr}\le.0028\) suffices for failure even with perfect neutron thermalization. With thermalization capped at 90% the corresponding sufficient allowance is \(e_{\rm tr}\le.00478\). N-275 supplies neither upper bound on the transition event count. Alphas, bremsstrahlung, thermal stock, beta daughters, other transfers and a multiplying blanket are uncredited in this comparison. A net-electric failure of **the entire gate by the burn deadline** follows from the earlier whole-source causal test; a failure of eventual electricity from **all channels** would require their own ledgers.

There is an all-burn, all-duration **direct-channel** test at still larger scale. If \(\ell\ge6\times10^{11}\) m, the return probability from \(d\le.65\ell\) is less than .02. Consider a campaign in which total births in this birth region are bounded by the entire stock of \(N_h\) paid 15-keV-equivalent hot pairs, with no replenishment. Count births anywhere else as \(eN_h\), regardless of the nuclei's origins. A late campaign needs an independent bound on those births or their locations; the 6.2 s causal collar does not persist indefinitely. Grant all the startup energy back as heat and credit every outside neutron up to 18 MeV. For initial thermal inventory \(U_0\ge90\) keV per paid hot pair, net electric is at most

\[
.4[U_0+14380(.02)+18000e]-2U_0.
\]

Even \(e=.004\) leaves a deficit. No rate or stopping gate occurs in the inequality. This uses the actual spatial support of the counted events, and allows a perfect collector touching every point of the vessel. N-259 instead trades a specified horizon and a microscopic reaction-rate bound against a deep protected volume. [N-259 independent protected-volume argument](shaped-wall-any-horizon-neutron-budget.md)

## What changes when beta daughters carry energy farther?

Let \(d_0\) be a minimum birth-to-collector distance. Weight each possible history by its available neutron-family energy \(K_n+Q_\beta\) at emission; its conditional mean is at most \(15.17\) MeV in this spectrum. Neutrino loss may be ignored for this upper estimate. With splitting distance \(0<h<d_0\), any directly collected tag must either travel at least \(d_0-h\) in the parent or travel at least \(h\) subsequently. The triangle inequality does not require fixed daughter directions. If the conditional mean *total remaining path length of that energy tag* after decay is at most \(\lambda_d\) before irreversible loss of eligibility, the fraction reaching the wall satisfies

\[
 F_{\rm direct}\ \le\ e^{-(d_0-h)/\lambda_n}+\lambda_d/h,\qquad
 \lambda_n=172.1\,c\,{\rm s}.
\]

This also describes splitting among descendants by following an infinitesimal energy tag with energy weights. For instance, \(d_0\ge4.5\lambda_n+100\lambda_d\) gives \(F_{\rm direct}<.022\), choosing \(h=100\lambda_d\) for positive range. The zero-range case follows by a limit. With arbitrary core burn up to the whole initial hot stock, 0.1% extra unprotected births, 18.8 MeV credited to each such neutron family, and even complete thermal recovery of the startup, the same 40%/50% ledger is still negative: \(0.4[15170(.022)+18800(.001)]-144<-2.9\) keV per paid pair. It credits direct neutrons and their daughters. The stopping range of a proton or electron bounds its own transport until it shares energy with other matter. That is a loss of eligibility only when downstream heat is genuinely uncredited. An upper scattering cross section and a density ceiling bound an encounter *rate from above*; neither supplies an upper stopping range nor an irreversible energy loss.

## Finite positive window from a mean first flight across the minor radius

Take any bounded vessel inside the round Euclidean tube of major radius \(R\) and minor radius \(a<R\). Let \(l(x,\omega)\) be first material distance from a birth \(x\). At fixed \(x\) assume its **energy-weighted** emitted direction is isotropic. No spatial uniformity of the births is needed. For \(\omega\) uniform on the sphere, integrate along rays up to first exit, then enlarge the domain of integration to the whole round tube:

\[
\mathbb E_\omega l(x,\omega)
\le \frac1{4\pi}\int_{\Omega_{\rm round}}\frac{dy}{|x-y|^2}
\le \frac{\pi a}{2}\sqrt{\frac{R+a}{R-a}}.
\]

For the second inequality write \(x=(\rho_0,0,z_0)\) in cylindrical coordinates, \(w=(\rho,z)\), \(D=\{|w-(R,0)|\le a\}\), \(s=|w-(\rho_0,z_0)|\). Integrate the azimuth using the tangent-half-angle substitution:

\[
\int_0^{2\pi}\frac{d\phi}{s^2+4\rho\rho_0\sin^2(\phi/2)}
=\frac{2\pi}{s\sqrt{s^2+4\rho\rho_0}}\quad(s>0).
\]

After multiplication by \(\rho/(4\pi)\) the density in \(dw\) is bounded by \(\sqrt{(R+a)/(R-a)}/(4s)\). Layer cake on the disk gives \(\int_D s^{-1}\,dw\le\int_0^\infty\min(\pi a^2,\pi/t^2)\,dt=2\pi a\), uniformly in \(x\). Narrow corrugations, inward reentry of rays, and a large toroidal circumference cannot increase the bound. In the N-220 aspect range its right hand side is below \(1.58a\). The leading coefficient \(\pi/2\) is attained on the axis of the limiting straight round cylinder. This pointwise mean-length estimate differs from the earlier projected-area formula for spatially uniform births. [N-247 collection surfaces](shaped-wall-neutron-escape-area.md)

Assume a verified upper first-loss coefficient \(\kappa\) per metre along actual paths and speeds \(v_n\ge .15c\). Include decay and every interaction counted as removing energy from the selected direct beam. The probability of transmission on length \(l\) is then at least \(e^{-\kappa l}\); disregarding scattered energy is conservative for this lower bound. For cutoff length \(L>0\), the pointwise inequality \(e^{-\kappa l}{\bf1}_{l\le L}\ge1-(\kappa+1/L)l\) gives the finite-time energy fraction

\[
F_{\rm direct}(t_{\rm gate}+L/(.15c))\ge1-1.58a(\kappa+1/L).
\]

For \(a\le100\) km, \(\kappa\le10^{-7}\,{\rm m}^{-1}\) and \(L=4\times10^7\) m, over 98.02% of the born neutron kinetic energy reaches the wall in less than 0.90 s after the gate. At the stated aspect this covers, for example, minor radii 1 m through 100 km, for arbitrarily large finite major radii with the specified aspect and a locally covering calorimeter. It assumes a birth law with the N-267 spectrum; the independent **cold-edge causal construction** needs much larger \(\ell\), so the two intervals cannot simply be combined. In a homogeneous specular comparator the emitted energy-weighted direction is indeed isotropic at each position. In an actual coupled plasma, inserting spatially nonuniform charged reaction products changes the evolution, which must still supply the tagged births.

At four-percent birth yield **per actually paid hot pair**, capture 90% of arriving neutron energy, convert 40%, charge \(U_0<94\) keV at 50% and allow up to 1 keV per pair for *all* other grid draws. This gives over \(0.4(.9)(.04)(13470)(.98025)-188-1>1.13\) keV electric per pair. A finite thermal conversion/readout time follows the arrival window. All other sinks, magnet recovery, collecting area, material heat capacity, refrigeration and net draw require an operating specification as in N-267. The assumed opacity is an explicit transport parameter. At 14 MeV on stationary D and T, JENDL-5 gives 0.8023 and 0.9913 barns total. At \(5\times10^{19}\) of each per cubic metre this gives \(8.97\times10^{-9}\,{\rm m}^{-1}\). At the large N-275 minimum path this *single homogeneous sample* would have optical depth above 125, whereas the actual N-275 collar contains cold dilute deuterium and the traversed hot column depends on the birth position. This sample establishes neither a uniform spectral upper bound on a hot moving population nor a lower absorption probability in a dilute collar. Elastic recoil, breakup, delayed secondaries and photons require their own transport. [JENDL-5 deuterium](https://wwwndc.jaea.go.jp/jendl/j5/elm/Table/z001/T2.html) · [JENDL-5 tritium](https://wwwndc.jaea.go.jp/jendl/j5/elm/Table/z001/T3.html)

## A causal counterexample to all-duration loss after thermalization

Consider a passive test of the proposed inference from *finite microscopic range* to *permanent* energy loss. Let a freely moving primary neutron either hit the collector or decay. At decay place its available charged kinetic energy in a local recoverable reservoir, either immediately or after a finite mean daughter thermalization time \(T_d\). There is no external heat source. A tag from a local deposit travels through the material at speed \(0<u\le c\); at a Poisson rate \(\nu>0\) it hands all its energy to a new local carrier with independent uniform direction. Every single carrier has a finite mean free path \(u/\nu\). The entire actual material wall absorbs the exiting tag. Competing irreversible losses, external storage costs and thermodynamic conversion quality are separate parameters; in this comparator each transfer preserves eligible energy. A mean thermalization time must be supplied independently of a mean path length.

There is an explicit minor-radius bound for that transfer, even at high opacity. With vertical position \(z\) and velocity \(w\), \(|z|\le a,\ |w|\le u\). The transport generator is streaming at \(w\partial_z\) plus isotropic refresh at rate \(\nu\), with refreshed mean zero and second moment \(u^2/3\). Put

\[
G(z,w)=(z+w/\nu)^2+w^2/\nu^2,\qquad {\cal L}G=2u^2/(3\nu).
\]

Stop at material exit \(\tau\), truncated at any \(t\). Up to that stop the polynomial and its drift are bounded, so the drift-compensated process has zero mean increment. The identity also follows by conditioning over a small flight interval with at most one jump, then summing. Since \(0\le G\le a^2+2au/\nu+2u^2/\nu^2\), monotone convergence yields

\[
\mathbb E\tau\le T_c=\frac{3\nu a^2}{2u^2}+\frac{3a}{u}+\frac3\nu.
\]

Every tagged deposit reaches a collector in finite time almost surely; increasing scale can increase the necessary waiting time quadratically. Finite flight speed holds for each path. For an imperfect wall the proof stops at *first* encounter: count just the specified absorbed fraction there, or supply a separate rule for unabsorbed returns. A leak into an uninstrumented wall or a cooling system that discards heat changes the capture fraction. [Davis, piecewise deterministic transport and extended generator](https://doi.org/10.1111/j.2517-6161.1984.tb01308.x)

Quantitatively, for the accepted N-258 neutrons the neutrino or total uncredited massless radiation in a free beta decay has lab energy below \(.783(958+179.44)/939<.949\) MeV. This follows by boosting the entire rest-frame radiation four-vector, whose energy is at most \(Q_\beta<.783\) MeV. The charged daughters therefore retain at least \(K_n+.782-.949>K_n-.17\) MeV. Reserve exactly \(K_n-.17\) at emission for this test; that tag can be paid whether the neutron exits intact or decays. Its mean is above **13.30 MeV per accepted event**, and its weight is determined by the original emitted neutron, independently of later random flights. The mean time to free decay or exit is bounded by \(900(958/939)<920\) s. The ensuing \(T_d,T_c\) are uniform over origin and state. Markov's inequality gives at least 99% arrival of this reserved energy by \(100(920\,{\rm s}+T_d+T_c)\) after the last credited birth, at any finite size. This deliberately conservative deadline can be very long. The modeled free neutron has no fuel collision; a physical response including such encounters must conserve or debit each descendant's eligible share. [Beta daughter and radiation ledger](shaped-wall-neutron-daughter-pulse.md)

For a four-percent whole-paid-pair yield as in N-267, 90% passive thermalization of arriving tags, 40% conversion, \(U_0<94\) keV at 50% heater efficiency and up to 1 keV per pair of cumulative remaining grid draw, the eventual readout exceeds **0.60 keV electric per initial pair**. This calculation gives no electric credit to the ordinary fusion alpha, startup heat or a separate photon channel. It is a causal passive-response comparator with a specified energy store and conversion efficiency. It does not construct physical alpha/daughter transport, a heat engine at the required temperature, a finite-loss material, affordable standby power over the delivery deadline, or a self-consistent cold edge. A lower bound on continuous facility draw, irrecoverable thermal losses, exergy loss, absence of a sufficiently absorbing local collector, or a prescribed short readout can reject it. Bounded single-particle range, finite neutron lifetime and the size of the device alone cannot.

### Applying the late-response test to a paid cold edge

The N-275 family permits a choice of smooth initial transition. Keep it uniformly hot through \(d=.70\ell\), choose it fully cold from \(d=.701\ell\) onwards, and use the original 0.1 keV cold deuterium and electron population \(n_c=10^{13}\,{\rm m}^{-3}\) outside. This still obeys the specified cutoff at .75. Make the dilation large enough for the smooth kinetic comparison for this fixed cutoff, and for \(6.2c\,{\rm s}<.001\ell\). The backward cone of every \(d\le.699\ell\) point then stays in the initial hot portion until the local gate; the actual material retains its cold initial law through this interval. This is a different allowed initial temperature transition on the same prescribed wall shape. The physical scale is large, \(\ell>1.86\times10^{12}\) m being sufficient for the geometric clearance. The general continuation theorem may require a larger scale.

Now replay only the protected births in the stated causal collector model. Normalize all energy by \(N_\circ j_{\rm keV}\). Protected collected heat is at least \(.9(.99)(.04)(13300)(.699)^2\); the entire absorbed startup is at most \(94(.701)^2+.6(n_c/n_0)(1.00034)^2\). At the same efficiencies, the electric margin exceeds **0.25770 keV per reference pair** before other grid draw, or **0.0577** if that cumulative draw is capped at 0.2. No annular yield is needed. In the original N-275 *stable free-neutron* evolution there is a simpler exact collection postprocessing: at finite diameter all gate neutrons reach a surrounding material wall in finite time, each carrying at least its assigned energy in expectation. The delayed-decay/thermal-transfer model instead tests the reserve and capture fractions derived above. For that response to describe a common physical device would require the physical charged-daughter source to preserve the hot-core and cold-edge results during the burn, plus a collector meeting the cumulative heat, conversion and grid budgets through readout. [N-275 smooth transition and whole-load budget](shaped-wall-causal-burn.md)
