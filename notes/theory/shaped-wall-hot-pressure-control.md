# A changed hot fuel ratio tracks the entire nominal pressure history

| Field | Value |
| --- | --- |
| ID | N-435 |
| Kind | Positive full-pulse hot kinetic branch with singular initial pressure control |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 shaped guide, N-256 accepted D–T reaction, N-258 radial kinetics, N-275 conservative matched BGK, N-279 fixed-wall ideal energy, N-285 operating specification, N-404 finite-gate burn and thermal bounds, N-414 true startup bill, N-426 analytic homogeneous kinetics, N-429 nominal triton incidence, N-432 initial hot pressure response |
| Requires | The adopted nonradiating model with isotropic conditional CM emission, the nominal unit-rate 15 keV core, physical homogeneous radial populations, and the freedom to choose one time-dependent positive common BGK frequency. |
| Produces | A one-parameter hot kinetic family with distinct active fuel inventories and the same full pressure history. Its whole-vessel realization exceeds the gross material power ceiling throughout, and each changed loading misses the exact launch electron floor. |
| Status | Kinetic realization, analytic ignition construction and continuation are manuscript proofs. Lean checks thermal production, pressure-response sign, reciprocal loading, singular-clock identities, resolvent coefficients, pressure-error propagation, wall continuity and fluence, two native pulse exclusions and the whole-gas gain arithmetic. |
| Last updated | 11 December 2026 |

**For every fuel ratio in some open interval about the nominal 1:1 ratio, a positive hot reacting gas tracks the original pressure \(h(t)\) exactly from ignition to 1.5 s.** Its only control after preparation is a common BGK rate, which may be kept between \(1/2\) and \(3/2\ {\rm s^{-1}}\) by shrinking the interval. The construction changes the numbers of actual deuterons and tritons in the accepted reaction region. Collisions conserve the actual charged energy throughout. Since every momentum law is radial and spatially homogeneous, the kinetic current and charge density vanish and \(E=0,\ B=H\) solves Maxwell on the prescribed shaped harmonic guide. This is a hot interior solution. A homogeneous continuation all the way to the material already has 15 keV D and T thermometers at ignition, well above the 100 eV edge limit. [Nominal finite burn](shaped-wall-full-buffer-tracking.md) · [Conservative kinetic model](shaped-wall-causal-burn.md)

## The nominal pressure response stays strictly negative

Normalize particle counts by \(n_0=5\times10^{19}\ {\rm m^{-3}}\) and pressure and charged energy by \(n_0\) times one keV in joules. Use seconds for time. Write \(b\) for true births per original pair and \(A\) for the mean net charged kinetic energy per event at that time in keV. The nominal counts are \(1-b,1-b,2,b\) for D, T, electrons and ash, with \(N=4-b\). At shared temperature \(\theta\) let \(u_i(\theta)\) be each target's mean kinetic energy, \(g=u_D+u_T-u_\alpha\), and \(\bar c=N^{-1}\sum_i N_i u_i'\). Matching energy gives \(N\bar c\,\theta'=(A+g)b'\), so the thermal target pressure \(P_M=N\theta\) satisfies
\[
   P_M'/b'=(A+g)/\bar c-\theta .
\]
The N-404 estimates give \(15\le\theta<44\), \(A\ge3020\), and \(b'>0.0059\ {\rm s^{-1}}\) throughout the gate. For D and T the thermal energy bound \(u_i/\theta\le1.5+75y/16+105y^2/32,\ y=\theta/(m_ic^2)<44/(1.8\times10^6)\), gives \(u_i/\theta<1.5002\); \(u_\alpha/\theta\ge1.5\). Hence \(g\le1.51\theta\). As in N-404, \(u_i/\theta\) is nondecreasing and \(u_i'\ge u_i/\theta\). At 15 keV the electron ratio exceeds 1.531 by the N-432 convex mass-shell defect estimate. The two electrons form at least half of \(N\); all other capacities are at least 1.5. Consequently \(\bar c>1.515\) throughout. [Thermal moments](shaped-wall-variable-target-refill.md) · [Ignition capacity comparison](shaped-wall-controlled-pressure-transition.md)

The true scalar reaction source \(R\) satisfies \(R/b'\ge(2/3)(A-6.1)\), since the mean alpha defect is below 6.1 keV and both removed parent defects are nonnegative. Subtracting the preceding thermal slope gives
\[
             R-P_M' >15.8b'.
\]
For example, the term \(\theta-g/\bar c\) is positive, and \((2/3-1/1.515)3020-(2/3)6.1>15.8\). At nominal rate one, the pressure response \(D_h=P_M-h\) obeys \(D_h'+D_h=P_M'-R<-15.8b'\), \(D_h(0)=0\). Integration with \(e^t\) therefore proves for every \(0<t\le1.5\)
\[
          D_h(t)<-15.8(0.0059)(1-e^{-t})\quad
          \text{or in SI}\qquad D_h(t)<-740(1-e^{-t})\ {\rm Pa}.
\]
The initial zero is simple by the same inequality at ignition. Keeping the time dependence of the matched temperature and the changing charged particle count is essential here. [Checked full-gate differential inequality](../../PlasmaLean/Design/HotPressureControl.lean)

## Prepare an active reciprocal fuel perturbation at the singular point

Choose \(a>0\) close to one. The initial parent laws per reference pair are \(f_D=aM_{D,15}\) and \(f_T=a^{-1}M_{T,15}\), with unit-count thermal prototypes. Their product distribution is exactly unchanged. In particular the true initial reaction pressure \(R(f_0)=h'(0)\), including both parents and the charged daughter under the given law. The initial electron count is \(N_e=a+a^{-1}\), with no ash. Put
\[
          \theta_*=\frac{h(0)}{2(a+a^{-1})},\qquad
          U_*=\sum_i N_i u_i(\theta_*).
\]
Use the electron raw pressure \(h(0)-15(a+a^{-1})\) and electron energy equal to \(U_*\) minus the actual parent energies. Starting from the nominal electron law, three signed compact smooth radial packets set its count, \(K\)-moment and pressure moment to exactly these values. The functions \(1,K,w\) are independent on any open positive energy interval because \(3w=E-m^2/E,\ E=m+K\). Three distinct packet centers and sufficiently small fixed widths give an invertible moment matrix. All right-hand sides depend real analytically on \(a\) and the corrections vanish at \(a=1\). On the fixed compact supports the 15 keV electron density has a positive lower margin and is strictly below its spin ceiling. Decreasing \(|a-1|\) preserves both, and leaves the exterior of the supports unchanged. Thus \(p(f_0)=P_M(f_0)=h(0)\) exactly. The D-minus-T count \(a-a^{-1}\) is conserved under every subsequent birth and common BGK evolution, so these states remain physically distinct. [Electron spin margin and packet calibration](shaped-wall-controlled-pressure-transition.md)

## Resolve the initial zero without dividing the physical rate by zero

Let \(X\) be the radial subspace of the direct sum of charged-species \(L^1((1+|p|)\,d^3p)\) spaces. Let \(Q(f)\) be the full charge-species reaction gain and loss, \(G(f)=M(f)-f\), and \(R(f)=p(Q(f))\). The true dynamics have \(f'=Q(f)+\nu G(f)\). The accepted microscopic cutoff gives a bounded bilinear reaction operator in \(X\); the accepted daughter pushforward is absolutely continuous by the incoming/outgoing CM change of variables. Thus \(Q\) is analytic in the state even for a microscopic energy cutoff that is only smooth in momentum. Near the compact nominal orbit the radial common target is analytic in the counts and charged energy. Its temperature derivative in the matching equation is the strictly positive total heat capacity, and the exponential target and its parameter derivatives are dominated by an integrable radial tail on a smaller complex parameter neighborhood. Vanishing initial ash is allowed because each species enters as its count times a normalized thermal law. The unit-rate nominal ODE consequently has a time-analytic solution on a neighborhood of each gate time, including a signed analytic extension through ignition. These local complexifications serve the proof only; the physical evolution uses forward real time. [Analytic homogeneous kinetics](shaped-wall-pressure-clock-rigidity.md) · [Accepted reaction regularity](shaped-wall-causal-burn.md)

Introduce \(z=P_M(f)-h(t)\) as a local time coordinate. Since \(G\) conserves all moments defining \(M\), \(dP_M[G]=0\). Write
\[
 C(t,f)=dP_M(f)[Q(f)]-h'(t),\qquad
 H(t,f)=\frac{h''(t)-dR(f)[Q(f)]}{C(t,f)},\qquad
 \beta(t,f)=1+\frac{dR(f)[G(f)]}{C(t,f)} .
\]
At the nominal initial state \(C=D'_h(0)<0,\ G=0,\ \beta=1\). These are regular analytic functions near all sufficiently small reciprocal perturbations. The equations in \(z\) are
\[
 t_z=C^{-1},\qquad f_z=(Q+\nu G)/C,\qquad
 z\nu_z+\beta(t,f)\nu=H(t,f).                         \tag{1}
\]
Prescribe \(t(0)=0,\ f(0)=f_0(a)\) and
\[
 \nu(0)=\nu_*=\frac{H(0,f_0)}{\beta(0,f_0)}
        =\frac{h''(0)-dR[Q]}{C+dR[G]} .
\]
This initial rate is one at \(a=1\): differentiating the nominal pressure law once gives \(h''=D'_h+dR[Q]\) there. It remains positive near one.

For completeness a direct contraction yields an analytic solution of (1) in the infinite-dimensional state, uniformly for \(a\) near one. Write \(Y=(t,f-f_0)\), \(\beta_0=\beta(0,f_0)\), \(H_0=H(0,f_0)\). On a complex disk \(|z|\le r\) integrate the first two equations from zero. For the last use the update
\[
 \nu_{\rm new}(z)=\nu_*+\int_0^1 u^{\beta_0-1}
   \{H(Y(uz))-H_0-[\beta(Y(uz))-\beta_0]\nu(uz)\}\,du ,
\]
where the fixed \(f_0\) is restored when evaluating \(H,\beta\). The integral inverts \(z\partial_z+\beta_0\): on the analytic monomial \(z^n\) its multiplier is \(1/(\beta_0+n)\). Choose the parameter disk so \(\Re\beta_0>1/2\). The integrable bound \(u^{-1/2}\) gives an operator norm at most two. In the sup norm \(\|Y\|/\sqrt r+\|\nu-\nu_*\|\) on bounded holomorphic functions continuous up to the disk boundary, the integrated regular equations change by at most \(O(\sqrt r)\) times the input difference. The rate update has the same bound because its dependence on \(Y\) costs \(O(\sqrt r)\) in this norm and its direct coefficient on \(\nu\) is \(O(\|Y\|)\). On a fixed ball the update at its center is \(O(\sqrt r)\). Uniform analytic coefficient bounds make this a contraction into the ball for sufficiently small \(r\). Picard iteration proves uniqueness there and analytic dependence on \(a\). Conjugation gives a real solution for real \(a,z\). This is a direct scalar singular integration acting alongside a Banach-valued regular system. [Classical Briot–Bouquet systems](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/systems-of-briotbouquet-equations-with-analytic-solutions/3FC3F1A9A7921AF3E96E2B47DA402CFF)

Two identities check the physical meaning of the construction without presuming pressure tracking. First, differentiating \(P_M(f)-h(t)-z\) using the first two equations of (1) gives zero. Second,
\[
 \partial_z[h'(t)-R(f)-z\nu]
   =(h''-dR[Q]-\nu dR[G])/C-\nu-z\nu_z=0 .
\]
Both residuals vanish at ignition by the actual prepared moments and parent product. Since \(t_z=1/C<0\) nearby, inversion gives a common positive initial physical interval (negative \(z\)) for all sufficiently close real \(a\). There \(p(f)-h\) obeys \((p-h)'=-\nu(p-h)\) and starts from zero. Hence the physical pressure is exactly \(h\). [Constraint identities and integrating factor](../../PlasmaLean/Design/HotPressureControl.lean)

## Continue to the end of the actual gate

Choose a fixed \(\delta>0\) in that initial interval. From \(\delta\) onward use ordinary physical time and \(\nu=(h'-R)/(P_M-p)\). On the nominal compact orbit through \(T=1.5\), its denominator has a uniform negative bound by the first section and the rate is exactly one. The nonautonomous kinetic vector field with this feedback is locally Lipschitz on a common tube there. Ordinary continuous dependence on the initial state at \(\delta\) keeps the perturbed real solution inside the tube until \(T\) for all sufficiently small \(|a-1|\), with \(\nu\) uniformly close to one. The local and continued solutions agree at the switch since \(p=h\) there, and \(p'=h'\) throughout the continuation. In SI units the quotient \([P_M(f_a(t))-h(t)]/(1-e^{-t})\) extends jointly continuously across \(t=0\) by the analytic initial branch. Applying compactness to the nominal bound and shrinking the fuel-ratio interval gives the uniform strict perturbed margin \(P_M(f_a(t))-h(t)<-370(1-e^{-t})\) Pa for every \(0<t\le1.5\). No monotonicity of the auxiliary coordinate near the end is needed.

For these positive fitted rates, holding \(\nu(t)\) fixed gives the usual positive kinetic gain/loss evolution, unique near the same physical data. Its initial states obey the physical occupancies, and the thermal electron target stays strictly below the spin bound by the uniform nominal density and temperature margins. The electron mild formula then preserves the spin bound. Radiality is preserved by the rotation-covariant collisions and the actual reaction; radial laws annihilate magnetic rotation even when \(H(x)\) is curved. Initial charge neutrality persists because each event removes D and T and introduces a doubly charged alpha. There is no signed charge current. Thus the controlled homogeneous plasma and static guide are one self-consistent evolving kinetic-Maxwell state throughout the requested gate. The permissible fuel-ratio interval is established by openness, with no numerical width supplied. The construction neither connects this hot population to a tritium-free buffer nor removes the opposite signs of pressure response that a continuous spatial connection must cross. [Spatial transition condition](shaped-wall-controlled-pressure-transition.md)

## Same-state verdict when the hot gas fills the shaped vessel

Fill the fixed N-220 gas volume \(\Omega\) up to its actual specular material wall with the preceding homogeneous distributions. Reflection preserves all radial laws. At any point of the material, with either choice of orientation for the unit normal, incoming tritons alone carry the one-way kinetic power
\[
              Q_{T,a}(t)=\tfrac14\int_{\mathbb R^3}K_T(p)|v_T(p)|f_{T,a}(t,p)\,d^3p .
\]
The factor \(1/4\) is the normalized positive cosine integral over a hemisphere. For two radial laws the absolute difference of these readouts is at most \(c\int K_T|f_{T,a}-f_{T,1}|\,d^3p/4\). Since \(K_T\le c|p|\), joint continuity in the kinetic space proved above controls this difference uniformly on the closed time interval. The nominal population satisfies \(Q_{T,1}>5.93\times10^{10}\ {\rm W/m^2}\) on that entire interval by the positive triton gain/loss estimate of N-429. Shrink the open fuel-ratio interval so the uniform error is at most \(3\times10^8\ {\rm W/m^2}\). Then **every wall point at every gate time receives more than \(5.90\times10^{10}\ {\rm W/m^2}\) from tritons alone**. The whole-wall mean fluence over 1.5 s is at least \(8.85\times10^{10}\ {\rm J/m^2}\), against \(900\ {\rm J/m^2}\) even if the 600 W/m² gross cap were imposed only as a space-time mean. The signed kinetic-energy flux vanishes pointwise because the reflected half has the opposite sign and the same energy. No conversion from gross incidence into deposited material heat is used. [Nominal triton transmission](shaped-wall-core-tritium-transmission.md) · [Native material readout](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

There is a separate launch test even at a protected inner cut. Put \(S=a+a^{-1}\). Both parent thermometers equal 15 keV, so the exact electron thermometer at launch is \((60-15S)/S\) keV. For \(a\ne1\), \(S-2=(a-1)^2/a>0\), and this reading is strictly below the predeclared 15 keV core electron floor. This remains decisive if the same hot launch occupies a core cut and the wall preparation is changed. At the material of the homogeneous gas the two 15 keV parent thermometers independently exceed the 0.1 keV edge ceilings, including at \(a=1\). [N-285 operating thresholds](shaped-wall-protected-pulse-performance.md) · [Native pulse exclusions](../../PlasmaLean/Design/HotPressureControl.lean)

The actual nuclear-release component can also be evaluated. Let \(b_a(T)\) count true births per reference pair at \(T=1.5\) and \(U_a(0)\) denote *all* startup charged kinetic energy per reference pair in keV. N-285 gives \(b_1(T)>0.0121\); the nominal startup is strictly below 91.7 keV. The accepted event rate is a bounded bilinear functional of the parent densities, so its time integral and the initial energy moment are continuous along this branch. Both strict bounds persist after further shrinking the interval. The whole-vessel numerator is \(n_0|\Omega|E_f b_a(T)\), with \(E_f\ge17500\) keV per event. Billing \(n_0|\Omega|U_a(0)\) and zero subsequent absorbed auxiliary energy gives released nuclear energy divided by absorbed startup energy **above 2.30**, including the entire gas volume. The fitted BGK term conserves energy internally. If an external actuator is billed for maintaining its rate, its absorbed energy must enter the denominator. This calculation counts gross fusion release, including neutrons. Net electricity and wall temperature require collection, deposition and material data. [Burn count and absorbed-gain convention](shaped-wall-protected-pulse-performance.md) · [Charged startup below 91.7 keV](shaped-wall-exterior-burn-budget.md)

| Criterion | Verdict for this same material-filled history |
| --- | --- |
| C1, marked transform with zero current | The unchanged N-220 harmonic guide retains its two marked rotating magnetic surfaces, with transforms \(\sqrt2/8\) and \(\sqrt2/2\). The true charge current vanishes everywhere. The geometric surface identifications use the existing weak-shape construction. [Marked surfaces](shaped-wall-vacuum-return.md) |
| C2, thermal transport | Each species has zero signed particle and kinetic-energy flux through every fixed cut, by radiality at each time. The orbit-excursion and bounce-drift criteria would require independent bounds on the specified orbit populations. The finite-pulse operating test fails at the material. [Transport and operating predicates](../../PlasmaLean/Theory/Contract/FinitePulse.lean) |
| C3, frozen ideal energy | At every time the true \(h(t)>0\) is spatially constant and \(H\) is current-free. For admissible fixed-wall ideal displacements \(\xi\), twice the frozen potential energy is \(\int_\Omega (\lvert\nabla\times(\xi\times H)\rvert^2/\mu_0+\gamma h(t)\lvert\nabla\cdot\xi\rvert^2)\,dx\ge0\), with fixed \(\gamma>1\). This allows neutral displacements. Stability of the time-dependent kinetic evolution is a separate assertion. [Rigid-wall energy calculation](shaped-wall-isobaric-causal-burn.md) |
| C4, static force balance and marked barriers | At each time the full kinetic stress is \(h(t)I\). Both \(\nabla h(t)\) and \((\nabla\times H)\times H\) vanish, the rigid material bears the boundary traction, and the marked magnetic surfaces persist on this same state. [Harmonic guide and force balance](shaped-wall-isobaric-causal-burn.md) |
| C5, finite thermal performance | The absorbed-gain inequality at 1.69 passes under the specified whole-load bill. The native operating conjunction fails through wall power and edge thermometers; the changed reciprocal law also misses the exact launch core-electron floor. Gross material power is excluded throughout the finite gate. [Pulse contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean) |
