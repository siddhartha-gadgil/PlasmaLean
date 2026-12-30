# The fixed stellarator problem

**Version 1.0 · Decision of 27 December 2026 · Private research standard**

The object of the search is a compact, ground-supported stellarator. A solution has to keep one hot plasma, its edge, wall, magnets, controls and protection system within their limits for the entire test. Mathematical freedom belongs in the choice of proof, geometry, parameter values and causal policy. Changing the physical laws or making a more forgiving meter would answer another question.

## What stays fixed

- The 21 December 2026 brief, §§01 and 22, supplies the two operating tests and their common physical requirements. Either route suffices. The short gain test requires actual deuterium and tritium. The longer confinement test accepts H, D or D–T in this search.
- Pages 2–7 define the state, equations, interfaces and meters. Pages 8–12 fix the engineering class, disturbances and evidence. They apply during the same history. No substitute ideal wall, heating term, prescribed current, return law or new technology is an optimization variable.
- Data uncertainty is compulsory. A missing rating, calibration or physical transfer law leaves the affected claim **unresolved**. Missing information never becomes a favorable coefficient. Requirements apply to runs, proofs and searches, including reduced models.

## What can change

Choose the plasma and vessel shapes, the finite winding paths and their placement, clearances, support and cooling layout within the equipment class, operating point, allowed current settings, heating geometry, fuel timing and feedback law. Choose analytical coordinates, trial functions, numerical representation, optimization algorithm and proof. Changing a design triggers recomputation of all affected tests.

## How decisions are made

The December requirements apply to the broad physical question. The equipment limits below are additional conservative **project decisions** for the active search. Failure of this restricted search cannot establish impossibility over every physically permitted stellarator. A design inside all numerical screens still needs the independent qualification of its parts in combination.

The previous unconventional proposals are archived and excluded from further search. No performance estimate carries over. This version is fixed. An error invalidates the affected inference. Report it, preserve the version and obtain a deliberate user revision before changing a rule. Resolving an outstanding measurement by applying the existing rule does not change the rule.

# What counts as success

**One history.** Fix the fabrication and installation, launch state prepared by that plant, controller including its memory, uncertainty record, disturbances, wall reservoirs, instrumentation and common clock before evaluation. Specify one closed interval $[t_0,t_0+T]$ beginning in a reachable hot state. Include preparation, replacement, run-down and safe shutdown in the engineering account. No stitching shots, resetting states or dropping bad samples.

## P · Conditions on either route

Use finite physical windings, no transformer drive, continuous magnetic field, a finite-width transition to the exhaust and bounded volume currents. Thin layers are resolved or enclosed with positive physical thickness. Include vessel response and plasma return paths. Require nonzero **coil-only** rotational transform in the fixed frame throughout. External current drive by the allowed waves is metered. Bootstrap and induced current enter the same plasma measurement.

At increasing cylindrical toroidal angle $\phi$ use the fixed laboratory $(R,Z)$ section. At each time reconstruct the Biot–Savart field of the closed winding circuits alone in the actual pose, including leads and returns. Use measured through currents with charge accumulation removed by the circuit continuity balance. Enclose uncertainty in that projection. Require monotone toroidal traversal, a regular one-turn closed axis and a nonsingular return map. Follow the continuous polar angle of a nonzero linear transverse displacement through successive turns. Its lifted turns per toroidal turn give the on-axis transform. Require an elliptic map and a certified interval separated from zero, with no integer relabelling. The sign must be consistent. This frozen diagnostic gives no dynamic confinement theorem.

On **every** complete plasma meridian $S_\phi$ and at **every** time screen
$$
 \left|\int_{S_\phi}j_p\cdot n_\phi\,dA\right|\le 100{,}000\ {\rm A}.
$$
Include open-field-line plasma and all charged species. The project requires positive clearance from the limit after errors for design acceptance. Separately report the unsigned integral, internal enclosed profiles, local peaks, metal and displacement currents. The screen places no automatic bound on each interior loop.

## The two routes

- **Q, 20 continuous seconds.** Actual D–T with $\inf_t(P_{\rm fus}-P_{\rm in})>0$ on the whole interval. Include neutron release. Use p. 6.
- **R, 120 continuous seconds.** Require $P_{\rm loss}=P_{\rm src}-\dot W>0$ and $b_c W\ge L P_{\rm loss}$ at every time. Use pp. 6–7. Here $L=2\max(1.53\times10^{21},\Pi_{\rm best})$ in $\mathrm{keV\,s\,m^{-3}}$. The minimum possible threshold is $3.06\times10^{21}$.

# State and field equations

**Units and scope.** Use SI with energy temperature, $j_{\rm keV}=1.602176634\times10^{-16}$ J/keV. Use CODATA 2022 values with errors, nuclear masses in a consistent ionization convention and the exact SI values of $c$ and $e$. Use one inertial laboratory frame. The domain includes the gas through the real sheaths and open field lines, the vessel, ducts to declared ports, all structures, supplies, fields and the exterior. Use a fixed vessel control volume with indicator of its gas part $G(t)$. Material deformation changes its interfaces.

**Kinetics.** Use mechanical momentum $p$, number $f_s\,d^3x\,d^3p$, $\gamma_s=(1+|p|^2/m_s^2c^2)^{1/2}$, $v_s=p/(m_s\gamma_s)$ and $K_s=(\gamma_s-1)m_sc^2$. For massive species,
$$
 \partial_t f_s+v_s\cdot\nabla_x f_s+
 \nabla_p\cdot\{[q_s(E+v_s\times B)+F_s^{\rm other}]f_s\}
 =\sum_b C_{sb}+\sum_\nu S_{s\nu}.
$$
Take $q_s=0$ for neutrals. Other forces include gravity and physical non-monopole forces with their reactions. No free forcing. Include electrons, H, D, T as present, successive helium charge states through ash, products, molecules, impurities and their ionization states. Keep fast populations until actual removal. Distributions and incoming traces are nonnegative. No velocity truncation occurs in the physics.

**Fields.** The same plasma current and stress drive the solution and the tests.
$$
\begin{aligned}
 (\rho_p,j_p)&=\sum_s q_s\!\int(1,v_s) f_s\,d^3p,&
 \Pi_p&=\sum_{s\,\rm charged}\!\int p\otimes v_s f_s\,d^3p,\\
 \partial_t B&=-\nabla\times E,&
 \epsilon_0\partial_t E&=\mu_0^{-1}\nabla\times B-j_{\rm tot},\\
 \nabla\cdot B&=0,&\epsilon_0\nabla\cdot E&=\rho_{\rm tot}.
\end{aligned}
$$
Include the separate charge and currents of coils, leads, walls, ground, polarization and magnetization in total sources. Enforce $\partial_t\rho_{\rm tot}+\nabla\cdot j_{\rm tot}=0$ distributionally including interfaces. Initialize both constraints and fluxes. Preserve them at switches. Bound any incoming field, including stored incident waves, or prove a radiating exterior. The **total** fields determine orbits, stresses, heat and current.

**State at launch.** Include all phase distributions, fields, populations in flight, solid displacement, velocity, temperatures, charge, trapped gas, inventories, currents, circuit states, coolant and delayed diagnostics. A favorable hot initial condition alone establishes no reachable state.

# Collision and reaction laws

**Coulomb reference.** Use the relativistic Beliaev–Budker operator in physical momentum [K]. Put $u=p/(m_ac)$, $w=p'/(m_bc)$, $r=\gamma_a\gamma_b'-u\cdot w$ and $h=r^2-1$. A prime denotes the second momentum. Freeze the leading logarithm at 15 in the *reference operator*.
$$
\begin{aligned}
 C_{ab}^{0}&=\nabla_p\cdot\int\Gamma_{ab}\,A
 ( f_b'\nabla_p f_a-f_a\nabla_{p'}f_b')\,d^3p',\\
 \Gamma_{ab}&=2\pi\left(\frac{q_a q_b}{4\pi\epsilon_0}\right)^2 15,\\
 A&=\frac{r^2}{c\gamma_a\gamma_b'h^{3/2}}
 \left[hI-u\otimes u-w\otimes w+r(u\otimes w+w\otimes u)\right].
\end{aligned}
$$
Use the locally integrable singular kernel with controlled tails. $A(v_a-v_b')=0$. The paired operator conserves each count, total momentum and total kinetic energy. Check positivity and entropy sign. The physical operator is $C^0$ **plus the mandatory physical discrepancy** from screening, magnetic effects, large angles, quantum limits, nonideal regions and correlations. Fix that discrepancy by the data rule on p. 5. The value 15 supplies no physical error guarantee. It cannot be varied to get a favorable answer.

**Binary events.** Use incoming pair density $F^{(2)}_{ab}$ with the appropriate identical-pair factor. For reactions with two massive incident particles the differential event measure per volume and time is
$$
 d\Gamma_\nu=\frac{F^{(2)}_{ab}}{1+\delta_{ab}}\,
 \frac{c\sqrt{r^2-1}}{\gamma_a\gamma_b'}\,
 d^3p\,d^3p'\, d\sigma_\nu(E_{\rm cm},\Omega_*).
$$
Here $E_{\rm cm}=c^2(\sqrt{m_a^2+m_b^2+2m_am_br}-m_a-m_b)$ is the relative kinetic energy. Use the Lorentz flux even for unlike temperatures and beams. Match pair density and cross section at the scattering entrance. Include screening and tunneling exactly once. Independence $F^{(2)}=f_a f_b'$ needs verification or an error debit. Integrate the sum of outgoing minus incoming phase point masses against this same measure for each $S_{s\nu}$. Use physical product spectra, recoil, rest and internal energies. Enforce total four-momentum, charge and nucleon balances.

**Channels.** Include D–T, both D–D branches and secondary burns where present, tritium decay, neutron transport and activation, ionization, recombination, excitation, dissociation, charge exchange, collisions with neutrals, radiation and products. The corresponding decay and multiparticle kernels obey the same event balances. Omission of even a weak channel needs an error bound.

# Transfer, materials and data

**One partition.** Maxwell carries launched coherent RF, fields and collective plasma fluctuations. Incoherent propagating radiation carries the remaining photon component. Split by physical process before solution. Retain the covariance of unresolved fields and currents. No spectral gap, duplicated mode or unpriced scattering. A change of numerical resolution must reproduce both the exchange and the score. Use angle and energy resolved transport for photons and neutrons. For neutrons $N_n=f_n$, $k=p$, with one equation and one birth term. In phase variables $(x,k)$,
$$
 \partial_t N+\nabla_x\cdot(\dot xN)+\nabla_k\cdot(\dot kN)=\mathcal J+\mathcal C[N]-\mathcal A[N].
$$
Use the physical characteristics with dispersion, polarization, absorption, scattering, stimulated and spontaneous emission, continuum, cyclotron and line processes as applicable. Bound ray errors, interference and mode conversion. Match all four-force exchanges with matter and fields, including wall recoil. Retain flight times. A resolved wave supplies energy through $j\cdot E$ exactly once.

**Wall and sheath.** At a face moving with normal speed $V_n$, normal from gas to solid, incident and incoming flux measures have weights $(v\cdot n-V_n)_+$ and $(V_n-v\cdot n)_+$. Resolve the sheath, including grazing particles. A reduced trace operator must enclose that solution. Couple incoming flux to the causal conditional material response to actual incident species, time, energy, direction and location, plus identified reservoirs and external entries. Track secondary electrons, sputtering, reflected neutrals, implantation, pumping, release and heat. Use material charge continuity and real wiring. Count all hits for loads, first hits for tags, final exhaust for removal. No prescribed passive return fraction.

**Fixed empirical rule.** Nuclear reference data use the bare D–T evaluation [N], and FENDL-3.2b for neutron transport [F]. Use AMJUEL January 2020 microscopic atomic data, OPEN-ADAS resolved charge and radiation data and EIRENE 1.0.0/TRIM as reference where applicable [A]. For each species, reaction, surface or component use a nonempty, jointly consistent enclosure from applicable differential measurements, physical identities and qualification at the installed state. Preserve provenance, version, units, tables, interpolation and covariance. Fix interpolation, norms, validity and constants for the history. A fit, Maxwellian average or credible interval supplies no hard envelope by itself. A total cross section does not specify product angles.

Freeze these records **before** comparing candidates. A reference provides a central prediction only in its documented domain. Bound model discrepancies, absent differential information, shielding, tails and extrapolations independently. Disagreement requires covering the alternatives until resolved. Absent or inconsistent data, inadequate coverage or an unbounded residual leave the claim unresolved. An uncertainty is never optimized for success. New observations can tighten evidence under this same rule only with an audit and a rerun of affected comparisons.

# Two power meters, one ledger

Use instantaneous macroscopic rates on the same realized history. Use the same conditional average over microscopic randomness and carrier phase for every inventory, flux, product, event and rate. Retain correlations. Require commutation with time differentiation or bound and include the correction. No smoothing in pulse time, averaging over trips, or pooling different shots. Bound the conversion to a measured rate including finite counts, clock and bandwidth. A train of event delta functions is not a continuous power measurement.

## Q · Gross external input

For actual D–T count the nuclear mass defect, including the neutron share,
$$
 P_{\rm fus}=\left\langle\int_G\sum_{\nu\in{\rm DT}} Q_\nu\int d\Gamma_\nu\,d^3x\right\rangle,\qquad
 Q_{n\alpha}=(m_D+m_T-m_n-m_\alpha)c^2\simeq17.59\ {\rm MeV}.
$$
Use joules per event. No incoming kinetic energy, secondary multiplication, blanket heating or other reaction credit. Report all other channels separately.

At the vessel-side launcher mouths count all new **forward launched** power, including diagnostic beams. At wall and inlet control surfaces add the external kinetic, thermal and excitation energy carried by fresh fuel, seed gas, pellets, light and other supplies. Reference ground-state unexcited species consistently. Add positive external work on the plasma from each independent non-launch electrical, mechanical or other channel, including externally prepared stores. Use a causal provenance ledger with stored field, wall and line energy. Charge reacceleration only for the new supply. No reflection rebate, cross-port netting, repeat charge of an internal return, or second charge for absorption. Bound ambiguous provenance against gain. Count prior external energy in flight if it enters uncharged during scoring. Plasma-origin returns retain their provenance. Report the minimum margin and both integrals, absorption, fuel, ash, stored draw, replacement, preparation, shutdown and facility electricity. No net-electricity inference.

## R · Charged inventory

$W=\langle\int_G\sum_{\rm charged}\int K_s f_s\,d^3p\,d^3x\rangle$ includes lab flow, thermal and all fast energy. Exclude rest energy, light, fields, neutral gas, structures and apparatus stores. Use separate relative kinetic powers $F_{\rm in},F_{\rm out}$ at the actual vessel faces and ports. Let $J_0=\langle\int_G j_p\cdot E\rangle$ and $J_l$ the same integrated work of each other physical force family on p. 12. Form products before phase averaging. Put $z_\pm=\max(\pm z,0)$. With $\Delta K$ the **net** charged kinetic change per physical event inside $G$,
$$
\begin{aligned}
 P_{\rm src}&=F_{\rm in}+\sum_l(J_l)_++\int(\Delta K)_+\,d\Gamma,\\
 P_{\rm loss}&=F_{\rm out}+\sum_l(J_l)_-+\int(\Delta K)_-\,d\Gamma
              =P_{\rm src}-\dot W.
\end{aligned}
$$
Here $l$ includes zero. Average event contributions after splitting signs and integrate over space. Require finite absolute transfers. Coulomb sharing within the inventory cancels. No rectification by cell or species. Every internal crossing cancels in the global inventory.

# Central pressure and time

**Sample.** Fix the nominal coil-only axis $(R_a(\phi),Z_a(\phi))$ at operating commands before perturbations. Let $R_0$ be its mean cylindrical radius. Use at each angle the laboratory disk $(R-R_a)^2+(Z-Z_a)^2\le d^2$ with $d=\sqrt{V_c/(2\pi^2 R_0)}$. Require $R_a>d$ and the entire tube inside the vessel gas space in the reference geometry. Integration with $R\,dR\,dZ\,d\phi$ gives exactly $V_c=0.50\ {\rm m^3}$. Keep this tube fixed. Missing plasma contributes zero. No tuning to a peak or assumption of an exact flux surface.

**Thermal main ions.** Preselect fuel isotopes. Remove nonthermal particles and all ions with laboratory $K_s>120$ keV from the central moment only. Use physical origin tags, slowing and measured spectra including lower-energy beams, anisotropy and secondary products. No ion gets credited merely for falling below the cutoff. Use every thermal split compatible with the same predeclared kinetic and spectroscopic evidence, including uncertainty. Unidentified components can contribute zero to the guaranteed thermal pressure. No unconstrained fit to a hot tail.

With $p^\mu=(\gamma_s m_sc,p)$ and retained phase density $f_{s,h}$, form
$$
 T_{s,h}^{\mu\nu}=c\int p^\mu p^\nu f_{s,h}\frac{d^3p}{p^0},\qquad
 b_c=\frac{\langle\int_{V_c}\sum_{s\,\rm fuel}\mathrm{tr}\,T_{s,h}^{ij}({\rm rest})\,d^3x\rangle}
 {3j_{\rm keV}V_c}.
$$
Use the spatial trace in each species' local zero-energy-flux frame, zero in vacuum. Remove flow before averaging over position or phase. This is the mean of the **local** $n_iT_i$ in $\mathrm{keV\,m^{-3}}$. Minimize the guarantee over jointly admissible histories. Report fast counts, charge, stress and energy separately. Never substitute electron density or a diamagnetic proxy without conversion.

**Comparator.** Recheck the best verified comparable value before a claim, including short peaks. Reconstruct the same pressure convention, inventory, signed derivative, losses, species, time and errors. Keep incompatible conventions and unverified peaks in a separate table. A higher confirmed comparator automatically raises $L$. Resolve material ambiguity or use a defensible upper enclosure. The current floor suffices for rejection tests alone.

**Continuous time.** Require finite rates, absolutely continuous $W$ and controlled one-sided limits. Test both sides of every switch. Resolve any physical pulse of finite width. A surrogate jump must enclose the true intervening path. Between endpoint samples spaced by $h$ deduct $D h/2$ for a verified Lipschitz bound $D$ on each margin, plus measurement and modeling error. If no such bound exists, supply a continuous enclosure. No interpolation by assumption.

# Fixed equipment and structure

**Search envelope [W, M].** A terrestrial, five-field-period nominal stellarator with external, mechanically supported superconducting main windings, external trims, fixed divertor control coils behind targets and a water-cooled island divertor. No internal free bodies, levitation, plasma-facing cryostats, power-free constraints or auxiliary force applied directly to the gas. Cold surfaces belong behind thermal protection. The full perturbed solution has no imposed rotational or reflection symmetry.

Bound the average cylindrical radius of the nominal axis over one turn by **5.5 m**. The machine core including cryostat, all coils, trims and supports, inboard protection and shielding inside the magnet must fit a coaxial cylinder **16 m diameter and 5 m high**. Only service connections and declared ancillary systems may extend outside. Check penetrations. Report the separate complete footprint of the shielding, maintenance access, power plant and controls. These are fixed compactness choices. A geometry may be smaller if it passes the same tests.

## Magnetic construction

- Fifty nonplanar coils in five series families of ten, 108 turns each, $|I|\le13.47$ kA. Twenty planar in two series families of ten, 36 turns each, $|I|\le5$ kA. Per main supply $|V|\le30$ V during normal operation. Hold all coil current setpoints constant throughout the scored interval. Certify directions, compatibility, ripple and actual current limits.
- Five trim coils, four of 48 turns and one of 72, at most 1.10 kA magnitude each. Ten eight-turn water-cooled copper control coils at most 2.00 kA magnitude each, DC. The vacuum field on the axis is at most 2.62 T. Actual local main winding field is at most 6 T.
- NbTi cable in 16 mm square jackets with forced helium cooling. Allow at least $144\times192$ mm and $96\times96$ mm jacket stacks, respectively, before insulation, case and supports. Require bend, twist, clearance, joints, leads, access, alignment and support qualification. Temperature margin to local current sharing at least 1 K. Maximum protected quench hot spot 130 K.

## Coupled response

Solve Maxwell and charge continuity through actual conductors, using measured current–voltage and quench laws. Circuit reduction must recover $V_k=\dot\lambda_k+V_{k,\rm diss}$ with total linked flux including motion, mutual induction, eddy currents and plasma. Include capacitive branches as needed. Dump and insulation ratings are separate. Use the material balances on p. 9. Compute stress, contacts, preload, strain, buckling, fatigue, fracture and displacement through all load cases. Apply qualified, factored allowables. Recompute geometry and field in the deformed installation.

# Heat, exhaust and nuclear safety

**Material balances [H].** In each solid, with mass density $\rho_m$, velocity $u_m$, internal energy per mass $e_m$, mechanical Cauchy stress $\sigma$ and heat flux $q$,
$$
\begin{aligned}
 D_t\rho_m&=-\rho_m\nabla\cdot u_m,\\
 \rho_mD_t u_m&=\nabla\cdot\sigma+f_{\rm em}+\rho_m g+f_{\rm ex},\\
 \rho_mD_t e_m&=\sigma:\nabla u_m-\nabla\cdot q+Q_{\rm diss}+Q_{\rm ex}.
\end{aligned}
$$
Use mass exchange at faces or corresponding conservative source terms. Here $D_t$ follows the material, $f_{\rm ex}$ and $Q_{\rm ex}$ are matched momentum and internal-energy exchange densities. Include elastic storage in $e_m$ and polarization energy in the material account. Remove mechanical work and recoverable field storage before assigning $Q_{\rm diss}$. No second credit for dissipation in $\sigma:\nabla u_m$. Use characterized thermoelastic and inelastic response, contact laws, conduction $q=-k\nabla T$ where valid and cooling at actual interfaces. Couple mass, momentum and total energy conservation of helium and water with pump curves, friction, equation of state, thermal storage, interlocks and ultimate sink. No imposed isothermal bath.

**Surface screens.** Use qualified CFC on CuCrZr high heat flux targets, graphite-armored baffles and shields, cooled vessel panels. Require the following upper limits on the combined local incident heat load, including strikes, radiation, sheath and stray RF, throughout normal operation. Check deposition and conduction separately. Units are MW per square metre.

| Target centre | End top | End side | Baffle | Shield | Panel |
|---:|---:|---:|---:|---:|---:|
| 3.50 | 2.00 | 1.00 | 0.20 | 0.12 | 0.08 |

At most 100 kW per high heat flux target element. Use independent ratings for exposed gaps, leading edges, ports, dumps and windows. Solve volumetric deposition including neutrons, thermal stress, erosion, boiling margin and local excursions. Design water inlet references are 30 °C and 2.8 MPa for targets, 35 °C and 2.0 MPa elsewhere. Design velocities are 8–10 m/s in targets, 6 in baffles and shields, 2 in panels. Require branch rise at most 40 K and pressure drop at most 1.2 MPa for targets or 0.8 MPa elsewhere. Enclose actual variations.

**Nuclear gate [J].** All neutron-producing cases need shielding transport, exposure, heating, damage, activation, decay heat and safe access. Every tritium-bearing case, including D–D production, needs appropriate licensed double containment, independent tritium accountancy, permeation, coolant isolation, remote handling, recovery, retention, cleanup and credible release limits. Adopt project ceilings of 10 g T at all times in torus plus pumping panels and 80 bar L of all hydrogen isotopes through processing per rolling 24 h at 300 K as molecular equivalent. Count every passage through processing including recovery, previous stock and pellets. At 300 K the processing cap is about $1.93\times10^{24}$ molecular equivalents. Track all facility stocks. Lower site limits control. No transfer of a license.

# Permitted actuators and sensors

Use only the equipment below and protection systems. Preparation uses the same plant. No transformer, hidden heating, arbitrary particle source, instant feedback, real-time plasma reshaping by ideal coils or automatic perfect replacement of lost particles.

## Power and particles [W, C, G]

- Up to nine preinstalled 140 GHz gyrotrons. Each first-mirror output at most 1 MW. Summed output **command** at most 4.9 MW. Total first-mirror energy at most 1.8 GJ from preparation through shutdown per pulse. Bound overshoot and actual launch independently. Use calibrated voltage, current, minimum operating point, mode, ramp, transport, reflection, cooling, reserve and trip response. No RF power banking across meters.
- Use X2 or O2 heating with physical launchers, polarization and steering. Electron cyclotron current drive uses this same power. Verify access, absorption, current distribution, stray loading and response of active and lost units. The cold-plasma cutoffs near $1.2$ and $2.4\times10^{20}$ electrons per cubic metre are diagnostics, never guarantees. Exclude neutral beams, other auxiliary drive and speculative actuators from this search.
- Fuel gas H, D or D–T by powered, calibrated valves. Neon is the controlled impurity. At most 11 metered gas channels combined. Cap fresh gas at $10^{21}$ fuel molecules/s summed and $10^{19}$ neon atoms/s summed. Gas valve backing pressure at most 1.5 bar absolute. Check actual throughput as a function of isotope, pressure and command. Track all wall sources separately. Require measured effective pumping, capacity and regeneration.
- Optional programmed H or D pellets only. One injector, cylinders of diameter and length each 2–3 mm, 400–600 m/s launch, spacing at least 250 ms. Require joint qualification, measured pellet mass, transit delay, scatter, losses, cooling, stock, ablation, deposition and helium propellant with its own circuit rating, leakage and pumping. No tritium pellet or density-triggered pellet credit. A lost pellet remains a disturbance.

## Feedback

Use the delivered first-mirror power, line interferometer, bolometer views and divertor gauges for feedback. Include calibrated safety and machine diagnostics for protection. Score diagnostics may be offline. For each actuator use only delivered history $y_k$ and controller state $z_k$,
$$
 (z_{k+1},r_k)=\pi_k(z_k,y_{\le k}),\qquad
 \dot a=F_{\rm installed}(a,r_{\rm delivered},x_{\rm plant}).
$$
Enforce the measured delay, slew, saturation, state dependence, coupling and failed states. An unmeasured transfer function gives no control credit. Power loop commands at most 1 kHz. Gas commands at most 100 Hz. Use slower rates where necessary. No cold substitution in less than 5 s. Add adverse sampling phase to sensing, processing, transport and plant response. Count each delay once. Protection remains independent.

# Stability and proof obligations

**Design quantifier.** Choose design, installation, preparation, time window, fuel, route and causal policy first. For every physically compatible realization in the joint normal uncertainty set, require continuation, P, the chosen operating test and all normal limits on that same trajectory. Require protection and safe shutdown under the fault set. Test the joint set for nonemptiness before any universal estimate. A real discharge claim still needs its physical history. These extra design tests do not redefine the December impossibility question.

**Normal set.** Cover both the minimum tests and the qualified uncertainties. Include every physically compatible simultaneous combination, including one gyrotron trip. These are project tests, independent of a statistical claim about any machine. Preserve calibration biases as well as time variation. Do not discard unfavorable modes by symmetry.

- Include feasible smooth coil contour errors through 5 mm, each rigid installation within 1.5 mm at each of at least three noncollinear survey pins, and survey uncertainty. Separately propagate cooldown, contact, load deformation and vibration. Include main current errors of both signs through 0.1% of channel ceiling, with induced currents and ripple.
- Include correlated and asymmetric hot-state variations through 1% in thermal densities and temperatures with constraints restored physically, all phases of resolved modes, actual currents and documented flow, abundance and tail uncertainty. Include all phase-space errors allowed by preparation diagnostics and their unresolved remainder. Replacing them by fitted moments is insufficient.
- Include full-scale-normalized sensor bias and noise through 1% of calibrated operating span combined, 5% relative delivery error on nonzero fuel and heat commands, actual offsets, and one missed scheduled pellet if used. Exercise 10 ms valve-to-flow delay for divertor fuel, 25 ms compact radiation response and 100 ms for each of main gas response and heating restoration. Include adverse sample phase and calibrate every valve individually. These are stress scenarios, never guaranteed recovery times. Include measured worse response.
- Test loss of any one operating gyrotron at any time through the remaining performance interval with no restart credit. Additional trips up to loss of all heating, loss of coolant, magnet quench, sensor or valve failure, electrical faults and loss of site power require qualified safe termination. Include common causes from the hazard analysis. Abort cannot complete an unfinished interval.

**Certificate.** Bound nonaxisymmetric kinetic, ideal and nonideal magnetic, turbulent, fast-product, edge, structural and control perturbations together. Control field and current concentration, boundary traces, nonlinear transient growth, unresolved scales and all resets. Use validated evolution or a posteriori comparison with a continuation argument. A stable axis, converged equilibrium, empirical confinement time or favorable eigenvalues cannot certify this. Record numerical, physical and measurement errors on each continuous margin. Never offset one failed constraint by another's surplus.

# How to audit a candidate

## Close every balance

Sum over species and the actual gas volume before taking signs for continuous work. In addition to the single Lorentz work $J_0$, use one channel for gravity and one for physical multipole forces, including induced dipoles. Any further resolved exchange belongs to its original physical parent. A collisional correction with nonzero charged kinetic moment must appear in an exchange with its partner. For incoherent radiation count each physical emission, absorption or scattering event. Group all simultaneous charged reactants and products of one elementary event before taking its sign. No joining different events, dividing one into fictitious stages or changing the work families. Require finite positive and negative moments. A reduction must recover these same gross moments.

Check conservation of energy, momentum, nuclei and charge over the whole device and over subregions. In particular, for resolved microscopic fields or the corresponding averaged products,
$$
 \partial_t\left(\frac{\epsilon_0|E|^2}2+\frac{|B|^2}{2\mu_0}\right)
 +\nabla\cdot\frac{E\times B}{\mu_0}=-j_{\rm tot}\cdot E .
$$
Match the work with matter, including any unresolved correlations. Retain field momentum $\epsilon_0 E\times B$, full Maxwell stress, mechanical work, mass enthalpy, internal and binding energy, recoil, kinetic and photon traces, coolant and exterior flux. Check reaction rest mass changes against the release. Each internal transfer cancels once across the paired ledgers. A closed energy sum still needs the separate Q and R meters.

## Control the estimates

For example, let $z$ bound the error of a computed trajectory in a norm that controls all requested observables and traces. Between events a sufficient comparison is
$$
 D^+z\le a(t)z+b(t)z^2+d(t),\qquad z(t_k^+)\le c_k z(t_k^-)+e_k.
$$
Use validated coefficients, $b,d,c_k,e_k\ge0$, and the upper solution from enclosed initial data. Keep it inside the proven domain with no continuation gap. Include algebraic constraint error, projection and unresolved modes, data error, delays and switch-time uncertainty. A bounded transient may be acceptable. No growth estimate uniform over a larger, unphysical class is required.

## Mathematical freedom

Shape derivatives, marked torus periods, geodesic focusing, energy multipliers, optimal transport, hypocoercivity, tensor methods and validated global search are admissible. A metric flow may propose shapes only with a realizable embedding and rechecked physical laws. No mathematical analogy supplies a constitutive response or actuator. Keep separate proofs for magnetic-surface existence, stability, power and control on the same state.

## Record the decision

Register the version, equipment, realization set, interval, kernels, control, evidence and bounds together. For each test, report lower and upper margins, worst time and place, active uncertainty and proof or data reference. Use **excluded** for a proved contradiction within its scope, **unresolved** for a missing proof, and **verified** only with every required check. A numerical screen alone cannot issue that last decision.

# Checks that can reject a design

These examples exercise the fixed rules. Their numbers are test inputs. None is an operating point, a new limit or a measurement of an entire discharge.

## Protection, metering and timing

- **Cooling.** A high heat flux target patch at the project centre limit of 3.5 MW/m² over 0.030 square metres receives 105 kW. One such element already fails the 100 kW test. Measuring peak flux alone misses this overload.
- **Power.** A 7 MW D–T release with 8 MW forward launch and 75% absorption fails Q by at least 1 MW. The 6 MW absorbed figure cannot be substituted. At 4.9 MW total command, equal sharing over nine units requires about 544 kW each. After one outage the other eight would need 612.5 kW each. This is a capacity calculation only. It supplies neither response time nor plasma stability.
- **Current.** Two opposing contributions of 180 and 100 kA give 80 kA net and 280 kA unsigned. Test the former on every complete cut. The second figure matters for local stress and instability.
- **Timing.** Samples each showing a 4 kW gain margin 10 ms apart fail to certify a continuous positive margin if the only slope bound is 1 MW/s. The possible 5 kW intermediate decrease exceeds the sample margin. The trajectory itself remains undecided.

## A necessary R condition independent of the controller

The species-rest spatial stress trace is at most the laboratory trace. Indeed the stress tensor's Lorentz trace is invariant, and its rest energy density is minimized in the zero-flux frame. In that frame every boost adds energy for nonnegative particle distributions. Since $p\cdot v=K(1+1/\gamma)\le2K$, we have
$$
 3j_{\rm keV}V_c b_c\le2W,\qquad
 0<P_{\rm loss}\le \frac{2W^2}{3j_{\rm keV}V_c L}.
$$
At the floor, in MJ and MW, this gives $P_{\rm loss}\le W^2/0.367699537503$. If $W\le1$ MJ throughout 120 s, the mean source cannot exceed $1/0.367699537503+1/120<2.729$ MW, even allowing full storage from zero. A confirmed 4 MW mean source would exclude that history. This uses neither a pressure-profile cap nor a heating setpoint. A higher comparable reference tightens the inequality.

**Capacity for errors.** Even a central derivative estimated with perfect timing has a cost. With $W$ error at most 0.010 MJ at each endpoint and $|\ddot W|\le50$ MW/s, the two-point central derivative bound at half-spacing $h$ seconds is $0.010/h+25h$ MW. Its best value is 1 MW at 20 ms. Include instrument response separately. A smooth plotted trace cannot remove this debit.

# What operating devices establish

**[W] Wendelstein 7-X.** [Bozhenkov et al., §2 and p. 10](https://publikationen.bibliothek.kit.edu/1000193389/195749309) describe the magnetic configuration, operating field, wave access and pellet system. [Grulke et al., §§2–4](https://publikationen.bibliothek.kit.edu/1000198039/192668538) report 363 s, about 1.8 GJ, X2 heating, counter-current drive and actively controlled detached exhaust. Equipment cooling and beamline arcing mattered. Their separate pressure profiles cannot be transplanted into the long pulse. The project adopts a compact core envelope and tightens some engineering screens deliberately. These are no claim of W7-X capability in D–T.

**[C] Control.** [Krier et al., §§2–4 and Fig. 5](https://publikationen.bibliothek.kit.edu/1000196926/189375710) identify program 20250520.011, first-mirror measurement, nine gyrotrons, 4.9 MW output demand, 4.5 MW radiation target, 1 ms updates and recovery within 100 ms after one trip. Other outages depleted reserve. [Wegner et al., §§3–4 and Table 1](https://publikationen.bibliothek.kit.edu/1000198485/194221049) distinguish diagnostic delay, gas response and injection spacing. The radiation signal is inferred from limited views. Neither programmed number measures deposited heating or a global loss.

**[G] Gas.** [Schlisio et al., Table 1, reproduced in IPP 2021-09](https://pure.mpg.de/rest/items/item_3292007_2/component/file_3292009/content) report a typical one-valve maximum of $1.7\times10^{21}$ hydrogen molecules/s and up to 30% individual variation. This informs a smaller project total. It does not characterize every fuel or neon valve. The isotope, pressure, seed cap, delivery errors and speed of the reconfigured plant require separate tests.

**[L] Large Helical Device.** [Yoshimura et al., Figs. 6–7](https://nifs-repository.repo.nii.ac.jp/record/10753/files/Nucl.Fusion_56_046005.pdf) describe feedback on the line density in discharge 131059 and observed sparks near termination at 2351 s. Duration, wall condition and diagnostic availability matter. No heating efficiency or confinement value is transferred.

**[J] Joint European Torus.** [Maggi et al., pp. 8 and 15](https://doi.org/10.1088/1741-4326/ad3e16) describe D–T handling, panel regeneration, neutron calibration and operation. The JET safety case allowed 11 g on the torus and cryopanels and 90 bar L per day processing. Our tighter choices are research ceilings. Neutron calibration on one machine does not supply an instantaneous uncertainty certificate here.

# Engineering and physics references

**[M] Installed windings.** [Rummel et al., commissioning](https://pure.mpg.de/rest/items/item_3169108/component/file_3173533/content), [operating challenges, §§II–III](https://pure.mpg.de/rest/items/item_2591377/component/file_2598948/content), [Jaksic et al., Table 1](https://pure.mpg.de/rest/items/item_2140225/component/file_2140224/content) and [Bykov et al., §§III–V](https://pure.mpg.de/rest/items/item_3220104/component/file_3239816/content) give equipment dimensions, separate current tests, quench, field and load evidence. [Wanner et al.](https://pure.mpg.de/rest/items/item_2136954/component/file_2136953/content) distinguish fabrication and position. [Füllenbach et al.](https://pure.mpg.de/rest/items/item_3252653/component/file_3252791/content) cover the control coils. Real displacements under load can exceed assembly errors.

**[H] Heat.** Boscary et al. give [target zones](https://pure.mpg.de/rest/items/item_2146197/component/file_2146196/content), [element power](https://pure.mpg.de/rest/items/item_2142977/component/file_2142976/content) and [cooling, Table 2](https://pure.mpg.de/rest/items/item_2139631/component/file_2139630/content). [Smirnow et al., Table 1](https://pure.mpg.de/rest/items/item_2145557/component/file_2145556/content) document separate design inputs. The published observation below 3.5 MW/m² concerns convection. Our combined-load ceiling applies more conservatively.

**[K] Kinetics.** [Braams and Karney, Eqs. 1–4](https://arxiv.org/abs/physics/0501067) use momentum per mass. Conversion gives the coefficients on p. 4. [Strain and Tasković, Lemma 7](https://arxiv.org/abs/1806.08720) analyze the relativistic kernel. A small-data continuation theorem with [reflecting walls and topological flux restrictions](https://arxiv.org/abs/2401.00554) supplies no direct proof for an open stellarator.

**[N, F] Nuclear.** [De Souza et al., §§III–VII](https://arxiv.org/abs/1901.04857v1) give a two-channel D–T evaluation with statistical uncertainties. Propagate fitted parameter dependencies. Verify independent yields and angular spectra. [FENDL, §II](https://arxiv.org/abs/2311.10063v2) documents evaluated nuclear data and limitations. Use the matching isotope, energy and reaction channels. No thermal rate substitution for a general distribution.

**[A] Atomic and surface processes.** [EIRENE manual §§1.3–1.5](https://www.eirene.de/Documentation/eirene.pdf), [AMJUEL II.3](https://www.eirene.de/Documentation/amjuel.pdf) and [OPEN-ADAS](https://open.adas.ac.uk/) distinguish differential inputs from rate coefficients. A material table needs its own surface state and irradiation history.

**Original criteria and audits.** The private 21 December brief and project papers B04, B05 and C02 are the criteria and convention trail. [JT-60U proceedings](https://www.qst.go.jp/uploaded/attachment/10155.pdf) and [CICLOP Annex 2](https://www.osti.gov/servlets/purl/2281797) illustrate incompatible precisions and time definitions. The separate audit notes in the package record checks and limitations. No verified operating history or universal exclusion accompanies this standard.

