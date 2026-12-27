# A ten-second spatial performance theorem with measured transport

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-468` |
| Title | A ten-second spatial performance theorem with measured transport |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `G-10`, `Q-26`, `Q-27`, `Q-28`, `Q-43` |
| Depends on | [N-462](circular-isobaric-burn.md), [N-465](circular-buffered-core.md), [N-466](circular-planar-continuation.md), [N-467](circular-reacting-coil.md) |
| Dependency requirement | Prescribed finite winding and pressure sheets, full electrostatic solution of N-466, N-465 control law, declared observations, startup cost and a safe plant |
| Produces | One spatial history satisfying all the balances, local input bounds, profile and inventory floors, prefix alpha limit and absorbed gain in the specified finite-pulse test |
| Difficulty | Research. Measure-valued traces, resolved kinetic heat, sharp cuts at all radii and nearly empty layers |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [FinitePulsePerformance](../../PlasmaLean/Theory/Contract/FinitePulse.lean) and [Operating.spec](../../PlasmaLean/Design/CircularMovingGraphBurnContract.lean) are checked definitions. The [conditional transfer](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialTransfer.lean) checks the final implication. The [checked coil example](../../PlasmaLean/Design/CircularMovingGraphBurnCoil.lean) uses homogeneous cells. Construction of the spatial history below is informal. |
| Audit evidence | An independent review of the transfer checked the spatial signs and constants and identified the need for a uniform parallel collar, an additive heat observation and a single profile rule. It also supplied the exact electron bound in §5. |
| Last updated | 2026-12-27 |

## Purpose

We evaluate the operating inequalities on a solution that allows particles to cross both pressure sheets. The proof has to work for an arbitrarily small innermost cut and an arbitrarily short time prefix. A bound on the final energy of the whole vessel would miss both tests.

## 1. Claim and observations chosen in advance

**Theorem.** Choose the finite winding and radial control sets of [N-467](circular-reacting-coil.md) and the activated reacting law of [N-465, §2](circular-buffered-core.md), with the calibrated parameters, two cooling schedules and prescribed preparation of N-462. Use the frequency hypothesis of [N-466](circular-planar-continuation.md) and duration $S=10$ seconds. For every sufficiently large dilation $L$ take the geometry and measurements specified below. For any supplied plant meeting the two material limits there is a spatial kinetic history $h_L$ with
$$
 \mathrm{FinitePulsePerformance}\,(\mathrm{Operating.spec}\ g_L)\,h_L .
$$
In particular the fusion release is at least thirteen times the absorbed input including startup. The same kinetic solution supplies the full electric field, all particle and power histories and the scalar electric observations. The exact pressure match is at launch. The kinetic proof uses prescribed magnetic geometry, pitch-angle scattering and supplied local control and exhaust, with no assertion of magnetic feedback or of net electric power.

**Control volumes.** Set $V_p=|O_L|$, $V_c=|A_L|$ and
$$
 V=V_p(1+L^{-1/3}),\quad \theta=V_c/V,\quad r_p=V_p/V,\quad
 g_L=(V,\theta).
$$
Let $U_r$ be the nested volume-$rV$ domains for $0<r\le1$, and $U_0$ empty. Thus $U_\theta=A_L$ and $U_{r_p}=O_L$. Beyond $O_L$ use **parallel** surfaces. Increasing the outer distance by $d=o(L)$ adds $|\partial O_L|d+O(Ld^2)$ in volume by the normal Jacobian. The chosen excess $V_pL^{-1/3}$ therefore gives uniform physical thickness comparable to $L^{2/3}$. Eventually this exceeds $10Q_*$, including the neutron speed in $Q_*$. All particles, births, collisions and control terms stay within $U_1$ by the speed cap and locality, with no gains in vacuum. The wall remains farther out. The electrostatic field extends throughout $D_L$.

In the targets put
$$
 C(r)=n_*V\{\min(r,\theta)+0.9(r-\theta)_+\},\qquad n_*=10^{20}\ {\rm m}^{-3}.
$$
Here $C(r)$ is the design count. It includes the initially empty extension at the nominal shell density. The true initial electron count $C_0=C(1)-0.9n_*(V-V_p)$ satisfies $C_0/C(1)\to1$. This distinction precludes identifying the history with the exact homogeneous one.

**Profiles.** Choose one measurement rule at every label, including axis and edge. Take $\delta_L=L^{-1/4}$ and the annulus
$$
 A(r)=U_{\min(1,r+\delta_L)}\setminus U_{\max(0,r-\delta_L)} .
$$
With physical number measure $d\mu_i=n_* f_i(t,x,v)\,dx\,dv$, use the particle count in $A(r)$ divided by its full volume, and temperature in keV
$$
 \frac{m_i}{3J_0}\frac{\int_{A(r)} |v-\bar v_i|^2\,d\mu_i}{\int_{A(r)}d\mu_i},
 \qquad \bar v_i=\frac{\int_{A(r)}v\,d\mu_i}{\int_{A(r)}d\mu_i}.
$$
Spatial integration includes all velocities. Use zero if absent. The observation at 1 includes an occupied shell layer of physical thickness of order $L^{3/4}$ and an initially empty fraction at most $L^{-1/3}/\delta_L$. Only the relative resolution tends to zero. The observation at $r_p$ is also tested. These are finite-resolution edge temperatures. We give additional pointwise interior estimates in §2.

**Inventories.** Keep every cut sharp, with particle count $\int_{U_r}d\mu_i$. Partition space in advance into fixed physical unit cubes $B$. In each full cube take the species mean velocity $u_{s,B}$ or zero at vacuum. The stored thermal energy is
$$
 W_r=\sum_{s,B}\int_{B\cap U_r}\tfrac12 m_s |v-u_{s,B}|^2\,d\mu_s,
 \qquad s\in\{D,T,e,\text{slow helium}\}.
$$
It is additive in the measured region, includes unresolved velocity variance within a cube and excludes the directed energy of the whole cube. Fast helium, neutrons and the field have separate ledgers. At fixed $L$ there are only finitely many contributing cubes. The vacuum margin allows all of them to be taken interior to the vessel.

## 2. Uniform measurements and the small cuts

Use a single solution supplied by N-467. Select all-time densities from the narrowly continuous phase measures, for instance by differentiation of shrinking balls with value zero at failed differentiation points. The result is measurable and represents each time slice almost everywhere. The phase box and uniform norm estimates pass to every time by weak lower semicontinuity against the continuous reference. Take all unsigned inputs from these same slices.

Let $F$ be the stepped comparison, zero beyond $O_L$. On any measurable spatial region $A$ the absolute integrated error of each bounded speed moment is at most
$$
 C L |A|^{1/2}
$$
by Cauchy–Schwarz and the $O(L^2)$ squared discrepancy on the common speed ball. This holds uniformly in time, also for the local Lipschitz reaction and energy entries. The collar missing from the two-cell design contributes at most an additional constant times $|A\setminus O_L|$ for each such quantity.

Each annulus has volume at least $\delta_L V$. After division by this volume the two errors are $O(L^{-3/8})$ and $O(L^{-1/12})$. In $n_*$ units the design densities exceed $0.9(0.43225)=0.389025$ for each fuel and $0.9(0.8645)=0.77805$ for electrons. The respective lower temperatures exceed 11.4 and 10.4 keV, and the upper bounds are $15/0.8645$ by fuel depletion and $64/3$ by the electron estimate. Design momenta vanish, so a mixture has the count-weighted temperature of its parts. On these positive counts per volume the centered temperature is a uniformly continuous function of the three moments per volume. Thus the temperatures are in $[10,22]$ and the stated density floors hold for all the measurements, including the edge. In particular $r\le\theta/2$ samples only the core eventually, and at 1 the comparison is with the outer layer alone.

The core cuts up to $\theta/2$ and the geometric center have a common surrounding region with essential pointwise density and temperature bounds at every time by N-465. If point values are wanted, at each point take a common cluster of the finite vector of moments averaged over shrinking balls. A measurable choice follows by subselection approaching the successive component liminfs. This recovers the actual moments almost everywhere and inherits the bounds everywhere in the region.

An additional **occupied** edge estimate holds on the shell side at physical setback $d_L=L^{2/3}$. Indeed (P9) and (P9b) of N-465 give local squared errors $O((1+d_L)^{2-p})$ with $2<p<3$ at distance at least $d_L/2$. In the nested comparison take $\lfloor d_L/(2D_0)\rfloor-1$ steps of fixed width $D_0$. All neighborhoods remain at least $d_L/2$ from the sheets and the factorial remainder tends to zero. Thus essential temperatures there converge uniformly to the shell value. We claim no classical occupied trace at the pressure jump.

For the sharp cuts with $r\ge\theta/2$ the design count is at least $cL^3$. Errors from transport and the empty collar are $O(L^{5/2})+O(L^{8/3})$ in all the integrated moments. For $0<r\le\theta/2$ use instead the buffered $o(1)|U_r|$ estimate, uniform even as $r$ tends to zero. The infinitesimal central energy obeys the same comparisons by the Lipschitz estimate at the end of N-467, §4. The resolved energy exceeds or equals that central energy. Indeed the difference is
$$
 \sum_{s,B}\int_{B\cap U_r}\tfrac12 m_s n_s(x)|u_s(x)-u_{s,B}|^2\,dx,
$$
where $u_s(x)$ is the local mean. On the whole device this is $O(L^{5/2})$ by comparison with zero velocity in the box minimization and the bound on integrated drift energy against zero reference momentum. Unresolved motion is thus explicitly included. Even discarding it leaves the required floors.

The nominal numbers are greater than $0.43225$ per fuel and $0.8645$ for electrons per initial electron, and the nominal thermal energy is at least
$$
 45-3900(0.006775)/4=38.394375\ \text{keV}.
$$
Here the subtraction is the entire fast inventory and the factor $0.9$ for the shell already enters $C(r)$. Thus the actual numbers are at least $0.43 C(r)$ and $0.86 C(r)$ respectively, and $W_r\ge38 J_0 C(r)$ throughout.

## 3. Exact rates through every cut

Use physical densities, inserting $n_*$ in moments of the normalized solution. For tests $1,m_sv,m_s|v|^2/2$ the spatial flux is the integral of velocity times the tested density. The volume terms are the actual tested source, force and angular terms. Kinetic force power is $E\cdot J_s$ for species charged current $J_s$. Magnetic and angular work vanish. For momentum the angular term is $-2n_*m_s\int\nu_s v f_s\,dv$, locally bounded since $r\nu_s=O(r^{-2})$ is velocity-integrable. These are bounded functions at fixed cap. The velocity tests may be compactified beyond support.

For each fixed cut, contributing full cube or clipped piece $U$, take smooth compactly supported spatial mollifications $\chi_\ell$ of its indicator inside the vessel. Define the signed surface rate of the tested flux $j$ by the weak-star limit in $L^\infty(0,S)$ of
$$
 -\int j(t,x)\cdot\nabla\chi_\ell(x)\,dx .
$$
It exists for **every** cut individually. The uniform bound is $\|j\|_\infty {\rm Per}(U)$ since mollification decreases variation. Time integration against smooth tests gives a unique distributional limit by the local PDE. Boundedness gives convergence on $L^1$ time tests, including every prefix indicator. The resulting cut inventories are Lipschitz in time. Narrow continuity with the phase bound identifies values at every endpoint. No common a.e. time set over uncountably many radii is needed. Select representatives by time differentiation of the integrated flux and zero where differentiation fails. Signed rates unconstrained at isolated times enter by integration. If the initial test class excludes speed zero, use a radial inner cutoff at speed $\eta$. Its angular derivative vanishes and the force cost is $O(\eta^2)$ by boundedness of field and phase density.

Write $P_B,N_B$ for physical momentum and count of one species, $u_B=P_B/(mN_B)$ for $N_B>0$ and zero otherwise. The correction subtracted from lab energy for an intersection is $u_B\cdot P_{B\cap U}-m_s|u_B|^2 N_{B\cap U}/2$ for $m=m_s$. This is Lipschitz in the two pairs of moments on the convex physical cone $0\le N_{B\cap U}\le N_B$, with both momenta bounded by mass times count times $Q_*$. Indeed derivatives in full-box moments involve only the bounded factor $N_{B\cap U}/N_B$ in addition to bounded velocities. Extend through vacuum. Thus the summed correction $\mathcal D_r$ is absolutely continuous and its rate is calculated by the chain rule on measured number and momentum histories, zero a.e. on their vacuum sets. The correction can have either sign for an intersection. This establishes the time balance at the specified spatial resolution. A time derivative for the integral of infinitesimally local directed energy would require more regularity.

## 4. One transport and power account

Use the actual signed cut particle flux in `otherParticles`, and all thermal kinetic fluxes in `otherLoss`. Set separately decomposed `neoParticles`, `neoHeat` and `turbulentHeat` to zero under a combined transport convention. No vanishing microscopic drift is inferred. Any physical partition keeping the sums fixed has the same residual budget consequence. Use the surface average of the computed $E\cdot n$ as `radialElectricField` for positive radii, equivalently $\int_{U_r}\rho_c\,dx/(\epsilon|\partial U_r|)$ by Gauss' law. The full field generates the transport. For the field and flux relations in `PulseKinetics.Matches` define the kinetic relation by joint solutions of the prescribed full Poisson kinetic problem with this fixed launch and diagnostics. Its scalar electric output is the surface average and the fluxes are projections of that same kinetic solution set with that output, using the fixed trace convention. More precisely, fix the projection $P$ onto the whole measured history before solving. For an input $h$ allow the scalar field and flux outputs only from solutions $z$ with $P(z)=h$. One member then supplies every cut, time and species. The scalar observation by itself need not determine these fluxes. Exact local ambipolarity is not assumed.

Write $[a]_r=n_*J_0\int_{U_r}\Lambda a\,dx$ in watts for energy rates, with $\Lambda$ applied exactly once. Use
$$
 \begin{aligned}
 \mathrm{fusion}&=[17589R]_r,\qquad \mathrm{aux}=[H]_r,\\
 \mathrm{alphaDep}&=[D_{\rm dep}+22.5J_{\rm tr}]_r,\qquad \mathrm{radiation}=[B_{\rm rad}]_r,\\
 \mathrm{otherLoss}&=[L_f+C_{\rm ctrl}+Z]_r+
     \Phi_{{\rm th},r}-\int_{U_r}E\cdot J_{\rm th}\,dx+\dot{\mathcal D}_r .
 \end{aligned}
$$
Here $\Phi_{{\rm th},r}$ is the sum of the four signed lab kinetic-energy cut rates and $J_{\rm th}$ their charged current. Take no external fueling, no other source for fuels, and electron `otherSource` $-2n_*\int_{U_r}\Lambda X\,dx$. The two marginals remove exactly one D and T per event. `Fusion.fusionEnergy` is exactly $17589J_0$ in the checked kernel. Thus the number equations give the contract's burned count. Electron relaxation conserves number, exhaust removes two electrons per ash, slow ash gains $22.5J_{\rm tr}$ and loses its actual exhausted lab energy, and the fuel sink removes $L_f$. The lab heat equation minus the differentiated drift correction is exactly `energyBalance`. All rates are interval integrable. With the floors above, rearranging the equalities proves both residual budgets at all control radii and on every prefix.

The fast lab energy derivative is
$$
 [Y-P_{\rm tr}]_r+\int_{U_r} E\cdot J_F\,dx-\Phi_{F,r},
 \qquad P_{\rm tr}=D_{\rm dep}+22.5J_{\rm tr}+G .
$$
The neutron birth term is $[17589R+L_f-Y]_r$. Adding thermal **lab** energy (restore $\mathcal D_r$), fast energy, neutron energy and full-vessel electric energy at the whole-device level cancels electric work by (P5). The resulting rate is $[17589R+H-B_{\rm rad}-C_{\rm ctrl}-Z-G]_1$. Neither neutron power nor $G$ is immediate wall heat. Interior cuts keep the explicit work terms above or, in a total field ledger, N-463’s field flux $\phi(J+\epsilon E_t)$. A bounded instantaneous normal trace of this latter flux is not required for the thermal contract.

## 5. Every prefix, the gain and the plant

Nonnegative volume densities for auxiliary input, deposition, radiation and yield on the same nested sets give the local input comparisons at every time, including the endpoints. There is no external fueling. Even though electrons may enter an interior cut, the whole-device electron count $N_e$ decreases only by paired exhaust. The exact law $H=e/2$ gives
$$
 0\le [H]_1\le\tfrac12 J_0 N_e(t)\le\tfrac12 J_0 C_0
        <0.51J_0 C(1).
$$
Let $\mathcal R(t)$ and $\mathcal J(t)$ be the actual cumulative event and transfer counts, using the same activation. The fast number at $t$ is $\mathcal R(t)-\mathcal J(t)\ge0$ since the initial reservoir is empty and no particles cross $\partial U_1$. The fast loss window gives $0\le D_{\rm dep}\le3400J_{\rm tr}$. Consequently the cumulative heat credited to alpha deposition is at most
$$
 3422.5 J_0\mathcal J(t)\le3500J_0\mathcal R(t).
$$
This is the specified availability convention, with the actual fluctuating birth energies already in the lab ledger. It works even at $t=0$.

Charge $50J_0 C_0$ at startup, as in N-462. The absorbed total is positive and at most $55J_0 C_0$. In the same units per initial electron the lower bound for fusion release is
$$
 17589(0.04091)-o(1)=719.56599-o(1)>13\cdot55=715
$$
eventually, by the measured rate comparison and the homogeneous burn at ten seconds. The limiting certified allowance for further absorbed costs is only about $0.35$ keV per initial electron at this gain target. No electrical credit is taken. Use the supplied nonnegative full-cycle draw, including preparation, disposal, storage restoration and dwell, and zero gross electrical output.

Take the plant's measured peak material temperature in $[0,1000]$ K and peak heat flux in $[0,10^7]$ W/m² as an independent hypothesis. An ideal sufficient wall model is an initially uniform 300 K insulated source-free material with no electromagnetic dissipation, no prompt transport of the extracted powers to the wall, and no residual irradiation. Charge removed ash and electrons, $G$ and control cooling to **distributed external stores** thermally isolated from the wall over the interval. Their capacities can be prescribed in advance by duration times uniform bounds on active rates at the common speed cap, including the bound on ash mean kinetic energy. Free–free photons emitted during the pulse propagate at most at light speed with no incoming photon field. Eventually the initial buffer exceeds $(Q_*+c)S$, hence even photons cannot reach the wall. There is no charged or neutral incidence. The ideal heat equation gives 300 K and zero material flux, within limits. Energy in flight and in stores remains accounted for after the pulse. Later disposal and realizability are outside the claim. Instantaneous routing of order-volume extracted power to an order-area wall violates any fixed ceiling eventually. The external stores are ideal reservoirs outside the material model. Charging their capacity does not bound any heat load on physical extraction hardware. Zero kinetic wall incidence alone is insufficient.

## 6. Scope of the Lean reduction

The [spatial transfer theorem](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialTransfer.lean) accepts the two nominal layers and a new measured history. It isolates the following [one-sided comparisons](../../PlasmaLean/Design/CircularMovingGraphBurnSpatial.lean).

| Observable against the nominal two layers | Tolerated shortfall, or excess for an upper limit |
| --- | --- |
| Thermal inventory | $0.3J_0 C(r)$ |
| Each particle inventory | $0.001 C(r)$ |
| Core density | $5\cdot10^{17}$ m⁻³ |
| Core and edge temperatures | $0.2$ keV |
| Whole auxiliary power | $0.01J_0 C(1)$ per second |
| Integrated nuclear yield | $3J_0 C(1)$ |

Section 2 gives the first four simultaneously for all sufficiently large $L$. For the last two, the absolute integrated spatial discrepancy from the design at each time is $O(L^{5/2}+L^{8/3})=o(C(1))$ by the same bound for the reaction and control functions. This comparison to nominal auxiliary power is distinct from the direct ceiling in §5. Choose the nominal layers with the same calibrated law as in N-467. The [prefix lemmas](../../PlasmaLean/Design/CircularMovingGraphBurnSpatialLedger.lean) give the algebra for §§3–5 once the actual measured balances are supplied. All rates can be extended by zero outside the interval.

The spatial solution, its analytical estimates, its observation map and their identification with the inputs to this reduction remain informal. A robust design still needs the remaining equilibrium, stability, common realization and component predicates of the [design interface](../../PlasmaLean/Theory/Contract/FinitePulse.lean).
