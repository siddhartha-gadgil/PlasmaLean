# Finite-pulse loss budgets for a stellarator

A finite pulse permits a specified amount of stored thermal energy to be spent. Its duration also limits the fusion yield available to repay startup energy and the time available for fusion-born alphas to heat the fuel. These competing effects give a design test with a physical endpoint. An orbit count alone does not determine either effect.

## What the existing project permits

| Claim | Adopted requirement and freedom |
| --- | --- |
| C1, C3 and C4 | C1 bounds net toroidal current and requires nonzero transform on the stated invariant tori. C3 concerns stability at specified positive β. C4 requires existence of the field, surfaces and force balance in the proposed scope. A finite operating interval in C5 leaves these clauses in force for a full project claim. A finite-time perturbation-amplification bound could be a separately named milestone. [Implementation plan, lines 24–34](../../implementation-plan.md) |
| C2 | The band route permits a predeclared species, birth law, elementary support, energy/pitch windows, radial excursion and finite horizon. The numerical fraction is an input in \((0,1]\). Its denominator is the trapped reference mass inside the specification. A claim about the whole Maxwellian or the fraction of fusion-born alphas requires its own denominator. I find no universal 95% threshold in the adopted clauses or the kinetic/coil source brief. A 95% operating case may use this value by choice. [Model contracts, lines 85–94](../../formalization/00-model-contracts.md) · [BandSpec.lean, lines 72–89, 109–129](../../../PlasmaLean/Theory/Contract/BandSpec.lean) |
| One bounce | Under the adopted review rule a horizon below one physical bounce does not qualify as confinement of trapped particles. The excursion must also be compared with the orbit width and minor radius. A direct short-time transport or wall-load bound can have independent physical meaning even when there is no full bounce. A result through one bounce still needs a bridge to the burn interval, with repopulation, collisions, fields and turbulence accounted for. [N-213, lines 90–103](../../theory/band-form-fixed-inputs.md) |
| C5 | A finite interval already qualifies in principle. State the core temperature threshold (10 keV is the plan's example), core observable, permitted edge and wall loads, and transport law on the same finite-β candidate. C5 requires a connection from C2 to thermal neoclassical losses and a named turbulent contribution. A scalar energy balance establishes only its stated observable unless it is coupled to profile estimates. A supplied transport solution is permitted if identified in the claim. [ThermalPerformance, lines 148–159](../../formalization/00-model-contracts.md) |
| Gain and plant power | C5's temperature criterion sets no numerical gain or net-electric threshold. The kinetic/coil brief requires a gain definition and input-power accounting for a fusion-performance claim. Its broader finite-horizon maintained state with coils, a self-consistent reference, flux uncertainty and coupled fuel/alpha/radiation balance is recorded as a proposal. [Goals checklist, lines 39–68](../../goals/README.md) |

The [annular bounce result](../2026-12-09-shaped-wall/annular-bounces.md) supplies an independently chosen cohort with genuine mirror reversals in a static vacuum guiding-centre model. Its positive whole-device probability is a lower bound for that cohort. The thermal energy conducted by the remaining particles, the effect of repeated collisional changes of pitch, and turbulent cross-field energy transport need separate estimates. Even for a single three-dimensional Maxwellian cohort, the hottest 5% by number carry approximately 16.675% of the kinetic energy. Indeed for \(x=E/T\) the number and energy tails are \(Q(3/2,x)\) and \(Q(5/2,x)\), with \(Q\) the regularized upper incomplete gamma function. The 5% cut is \(x=3.90736\). This is an initial-cohort example. A continuously fueled plasma also needs a loss rate.

## Time scales and an operational inequality

Prescribe the flat-top interval \([0,T_p]\) in seconds. Treat startup and shutdown explicitly when evaluating cycle yield. The bounce time concerns individual trapped orbits. The thermal energy confinement time \(\tau_E=W/P_{\rm tr}\) below uses an outward thermal transport power and removes radiation separately. A convention that includes radiation in its reported loss power requires repartition before using this equation. The alpha slowing time concerns energy transferred by fast ions to the background and varies with plasma conditions and the endpoint used to define slowing. These clocks can differ considerably. W7-X experiments, for example, report improved-performance scenarios lasting up to 5 s and an energy confinement time of 0.3 s. [Langenberg et al., 2024](https://doi.org/10.1063/5.0199958)

Take a specified plasma volume or fixed core control volume. Put temperatures in joules and use thermal energy \(W=\tfrac32\int (n_eT_e+\sum_i n_iT_i)\,dV\) for locally isotropic Maxwellian species with the fast-alpha reservoir excluded. Write the independently partitioned power balance in watts as

\[
\dot W=P_{\rm aux,abs}+P_{\alpha,\rm dep}-P_{\rm rad}-P_{\rm tr}-P_{\rm other}.
\]

Here \(P_{\rm tr}\) is surface-integrated thermal energy flux, including conductive and convective components under the declared flux convention. Volume work, particle source/sink enthalpy and moving-boundary effects, when present, must appear with their physical sign in the balance. Flux through an internal core boundary and divertor/wall heat flux are different observables. For an absolutely continuous solution with a proved or supplied lower bound \(W_0^-\) on its initial energy, sufficiency for \(W(t)\ge W_{\min}(t)\) throughout the interval follows by integration if for **each** \(0\le t\le T_p\),

\[
\boxed{\int_0^t P_{\rm tr}^{+}\,du\ \le
W_0^- - W_{\min}(t)+\int_0^t(P_{\rm aux,abs}^{-}+P_{\alpha,\rm dep}^{-}-P_{\rm rad}^{+}-P_{\rm other}^{+})\,du .}
\]

All terms are joules. Superscripts denote conservative one-sided bounds valid on the same evolving state. A lower bound directly on cumulative alpha deposition works as well. For a constant floor and constant bounds, initial margin \(M=W_0^--W_{\min}\ge0\) adds \(M/T_p\) watts to the allowable constant net loss. For example a 20 MJ margin pays for a 2 MW shortfall for at most 10 s. Late heating may repair an end-time deficit after the floor was breached, which is why every prefix enters. For a uniform, fixed-density single-temperature model, \(W_{\min}=\tfrac32 V(\sum_s n_s)T_{\min}\). A local core-temperature condition in a nonuniform plasma needs species-resolved temperatures and a profile estimate. A bound on mean energy alone permits cold fuel ions and hot electrons or a hollow profile. Wall protection requires a spatially resolved peak or material thermal-response bound as appropriate and a separate neutron/material load ledger.

As a dimensional check, if \(P_{\rm tr}=W/\tau_E\) and the remaining net heating \(P_0\) and \(\tau_E\) are constant, then \(W(t)=P_0\tau_E+(W(0)-P_0\tau_E)e^{-t/\tau_E}\). An underpowered state can coast only while this expression exceeds the floor. In the ideal rectangular Lawson scenario, initial heating is billed, charge-product heat is supplied as it is produced, density and temperature are held constant, and radiation and conduction are specified. Under those assumptions \(1/\tau_{\rm eff}=1/T_p+1/\tau_E\). For general time-dependent profiles the prefix balance retains the actual histories. [Wurzel and Hsu, §III.C, equations 11–13](https://arxiv.org/pdf/2105.10954#page=7)

## What a slowing-down calculation must deliver

For thermal D–T reactants define \(P_f=E_{DT}\int n_Dn_T\langle\sigma v\rangle\,dV\), with \(E_{DT}\simeq17.6\) MeV per reaction converted to joules. The alpha birth energy is about 3.5 MeV, giving \(f_\alpha\simeq0.20\) of this particular fusion-power convention. Neutron energy enters plant and wall accounting. The spatial fusion birth law follows the local reaction rate. A collisionless survival fraction on a single flux surface is insufficient to identify the deposited share.

For an alpha born at time \(s\), let \(D(t,s)\in[0,1]\) be its expected fraction of birth energy actually deposited in the specified thermal volume by time \(t\), averaged over that time's fusion birth law. State the ion/electron split if separate temperature bounds are needed. For a fixed thermal volume and an initially empty fast-alpha reservoir, linear accounting over births gives

\[
E_{\alpha,\rm dep}(0,t)=f_\alpha\int_0^t P_f(s)D(t,s)\,ds.
\]

An initial fast-alpha distribution adds its own deposited-energy contribution. This expression permits background-dependent drag and escape histories through \(D\). The fast-population identity globally is birth energy = thermal deposition + escaped residual energy + change in stored fast energy, with extra work or sink channels entered if the chosen model contains them. Particle loss near the end of slowing can carry little energy, while a prompt loss can carry nearly the full 3.5 MeV. Thermalization outside the core contributes to the thermal volume actually heated. Stellaris calculates both energy and particle loss with collisions. At its 3% volume-averaged β design point, Stellaris reports about 0.7% lost particles at 100 ms in collisionless tracing and about 0.8% total lost fast-alpha energy in a separate collisional run. The authors use 100 ms as a representative momentum-exchange scale. These two simulations report different observables. [Stellaris, §2.2 and figure 5](https://publikationen.bibliothek.kit.edu/1000179851/172386752#page=5)

A convenient sufficient input is \(D(t,s)\ge d\) whenever \(t-s\ge\tau_d\), for all birth times and admissible backgrounds in scope. Then

\[
E_{\alpha,\rm dep}(0,t)\ge d f_\alpha\int_0^{(t-\tau_d)_+}P_f(s)\,ds .
\]

With constant birth power, the guaranteed pulse-average alpha heating is \(d f_\alpha P_f(1-\tau_d/T_p)_+\). This lower bound can vanish for a short pulse even if eventual deposition is perfect. Post-pulse deposition can still count as recoverable heat over a defined plant cycle. A numerical survival target for the thermal population therefore cannot substitute for a deposition history for fusion alphas. Alonso et al., for example, explicitly *assume* 90% alpha energy deposition for a steady design study. They choose \(Q=40\) and include blanket breeder energy in their quoted fusion power, giving a fusion-to-alpha power ratio of 6.4 under their convention. [Alonso et al., §2, table 1 and equation 7](https://sites.fusion.ciemat.es/jlvelasco/files/papers/alonso2022reactor.pdf#page=4)

## Pulse gain and electrical output

Choose a claim boundary before specifying a minimum gain. For illustration, use D–T reaction energy as output, credit all production inside the declared interval, and bill all absorbed startup and sustainment energy. For a positive denominator define

\[
Q_{\rm pulse,abs}=\frac{\int_0^{T_p}P_f\,dt}{E_{\rm start,abs}+\int_0^{T_p}P_{\rm aux,abs}\,dt}.
\]

Include any additional external energy transferred to the plasma in the denominator under this convention, and assign any fusion during ramps consistently to the declared cycle. For a flat top, a positive startup cost and a prescribed \(Q_*>0\), feasibility requires \(P_f>Q_* P_{\rm aux,abs}\) and \(T_p\ge Q_*E_{\rm start,abs}/(P_f-Q_*P_{\rm aux,abs})\). If there is also a constant net thermal deficit \(D_P>0\) and initial usable thermal margin \(M\), the duration must simultaneously satisfy \(T_p\le M/D_P\). Failure of these two bounds to overlap excludes that specific operating point. Lower startup cost, reduced transport, earlier alpha deposition and changed heating all move the bounds in quantifiable ways. A short pulse may pass the temperature test while producing too little fusion to pass the gain test.

For electrical export, choose a cycle including recharge and dwell with stores returned to their initial state. A transparent electrical ledger is

\[
E_{\rm net,e}=E_{\rm gross,e}(E_{\rm recoverable\ heat},\text{cycle})
-E_{\rm aux,e}-E_{\rm coils,cryo,pumps,etc.}-E_{\rm other,e}.
\]

Account for storage losses in exactly one of these terms. Thermal conversion and recirculating efficiencies, neutron/blanket multiplication, recovered self-heat and external heat, startup, cooldown and duty cycle need explicit conventions. Average export is \(E_{\rm net,e}/T_{\rm cycle}\). For example, under the restricted model \(E_{\rm gross,e}=\eta_{\rm th}f_{\rm rec}E_f\), \(E_{\rm aux,e}=E_{\rm aux,abs}/\eta_{\rm aux}\) including startup, and total other electricity \(E_o\), positive export requires \(Q_{\rm pulse,abs}>(\eta_{\rm aux}^{-1}+E_o/E_{\rm aux,abs})/(\eta_{\rm th}f_{\rm rec})\). A design can state its own \(Q_*\), export and duty requirements. The existing C5 criterion supplies none of these numerical targets. [Wurzel and Hsu, gain definitions](https://arxiv.org/abs/2105.10954)

## Route from a shaped wall to a physical claim

Choose a finite-β equilibrium, profiles, boundary conditions, allowed heating, duration, wall limits and desired yield first. Work backwards from the prefix inequality to the remaining thermal transport power available at every time. Derive or bound radial energy flux from both thermal ions and electrons on that equilibrium, while separately tracking alpha deposition. This permits losses, diffusion and replacement of fuel. It allows geometric constructions to compete on the physically affordable transport instead of demanding identical trajectories for every particle. To use this as C5 under the current contract, supply its required C2-to-neoclassical connection and a stated turbulent model. A directly measured or modeled total flux can alternatively support a named finite-pulse milestone if neither contribution can be allocated reliably.

The GENE–KNOSOS–Tango study coupled turbulent and neoclassical calculations to a transport solver and compared profiles and selected turbulence trends with W7-X over the modeled radial domain, for specified edge inputs. It provides an example of the information needed from a transport closure. Its benchmark alone supplies no error bound for another geometry. The present shaped-wall construction has no same-candidate finite-β profiles, transport envelope, collisional alpha deposition history or wall response with which to evaluate the pulse and gain inequalities. [GENE–KNOSOS–Tango W7-X validation](https://doi.org/10.1063/5.0267879)
