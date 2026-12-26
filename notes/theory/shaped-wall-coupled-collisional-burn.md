# A closed collision model for the reacting fuel, electrons and alpha ash

| Field | Value |
|---|---|
| ID | N-258 |
| Kind | Homogeneous kinetic construction and finite-burn pressure test |
| Addresses | G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-242, N-253, N-256 |
| Dependency requirement | The selected 200 keV D–T reaction, a common laboratory-frame BGK collision rate and actual energy matching among all four charged populations |
| Produces | A four-species kinetic realization with no external collision heat, actual fuel and electron temperature floors, and a charged pressure requirement at four-percent burn |
| Status | Manuscript homogeneous existence and moment derivation. Lean checks the energy cancellation, moment comparisons, temperatures, CM mean and pressure arithmetic. |
| Last updated | 10 December 2026 |

The 15 keV D–T preparation can exchange energy between the surviving deuterons, tritons, electrons and every born alpha in a closed collision model. **Four percent of each fuel burns before 6.2 seconds.** Up to that crossing each actual fuel population remains above 10 keV in pressure temperature and the electrons remain at or above 15 keV. At the crossing the total charged pressure exceeds **523 kPa**, including thermalized ash, for the directionwise birth bounds. With the original isotropic center-of-momentum emission it exceeds **1.04 MPa**. These are pressures of the kinetic state in its zero-mean-velocity frame. The collision operator represents a chosen common-rate relaxation law. A Coulomb burn or an exact whole-device equilibrium has separate requirements. [Earlier fixed bath and thermal cross section](shaped-wall-collisional-thermal-burn.md) · [Lean moment estimates](../../PlasmaLean/Design/CoupledCollisionalBurn.lean)

## Closed homogeneous evolution

Normalize densities by \(n_0=5\times10^{19}\,\mathrm m^{-3}\). In keV with \(c=1\), set \(E_s=\sqrt{m_s^2+|p|^2}\), \(K_s=E_s-m_s\), \(v=p/E_s\), and \(q_s=p\cdot v/2\). Let \(M_{s,\theta}\) be the normalized Maxwell–Jüttner density proportional to \(e^{-K_s/\theta}\,d^3p\), and \(u_s(\theta)=\int K_s M_{s,\theta}\). Initially there is one D, one T and two electrons per pair, all isotropic at 15 keV, and no alphas. Use the N-256 smooth microscopic acceptance: each incident \(E_{0,s}=|p|^2/(2m_s)\) is below 200 keV for a selected event, with unit acceptance through 199 keV, and the CM acceptance equals one on 9–81 keV and vanishes outside 8–90 keV. This selection is part of the model.

Write \(b\) for reactions per initial pair. Charged populations are \(N_D=N_T=1-b\), \(N_e=2\) and \(N_\alpha=b\). For a common nonnegative time-dependent frequency \(\nu\), use

\[
 \partial_t f_s=\nu(t)\,[N_s M_{s,\theta(t)}-f_s]+S_s,
 \qquad \sum_s N_s u_s(\theta(t))=U(t):=\sum_s\int K_s f_s.
\]

The reaction terms remove the incident D and T, create the alpha with the binary relativistic kinematics, and leave electrons alone. The companion neutron population carries its birth energy and momentum outside the four-species collision operator. Allow finite locally integrable \(\nu\), including zero; ordinary continuous finite rates give classical moment derivatives. The same frequency multiplies all four species, so the contributions of collisions to \(U'\) cancel exactly. The distributions carry no bulk velocity, net charge or total current. Rotational covariance of the reaction kernel and collision operator preserves isotropy. Consequently the original static vacuum guide \(H(x)\), \(E=0\), and these spatially uniform distributions solve the homogeneous magnetic kinetic equations. The Lorentz term annihilates a radial density at every point. This common-rate, laboratory-frame surrogate is specified only on this isotropic branch. Relativistic multi-species collision operators in other frames may require different frequency weights and temperature matching. [Hwang, Lee and Yun, *Relativistic BGK model for gas mixtures*](https://arxiv.org/abs/2306.05349)

For each species \(u_s'(\theta)=\operatorname{Var}_{M_{s,\theta}}(K_s)/\theta^2>0\). The equilibrium energy is continuous, strictly increasing from zero to infinity, so the temperature is unique. More explicitly \(\int q_s M_{s,\theta}=3\theta/2\) by integration by parts against the three momentum coordinates, and \(q_s\le K_s\le2q_s\), giving \(1.5\theta\le u_s(\theta)\le3\theta\). The electron count alone keeps the derivative of the total matching function away from zero on a compact positive temperature interval. In the space of four finite measures with norm \(\sum_s\int(1+K_s)|df_s|\), the temperature and normalized Jüttner targets are locally Lipschitz near such states. The binary source is bilinear and bounded there: the selection bounds incoming momenta, rates and outgoing kinetic energies; a measure-valued angular law acts by a bounded positive pushforward. The reaction loss is multiplication by a bounded nonnegative function for each fuel. The positive gain terms and integrating factors then preserve nonnegativity, by iteration of the gain-and-loss equations. The usual time integral equation gives local existence and uniqueness in this norm; the stated temperature bounds, mass bounds and total energy prevent blowup before four-percent burn. Let \(U_{n,\mathrm{em}}\) count the kinetic energy of all emitted neutrons, including those that have crossed the wall. Binary conservation gives \(U+U_{n,\mathrm{em}}=U_0+Qb\) per initially loaded pair. Including rest energies gives conservation of total energy. The drawn external heat for the prescribed collision operation is zero in this model.

## Target temperature and actual survivor temperatures

The accepted CM energy implies \(160<p_*<165\) MeV, \(E_\alpha^*<3750\) MeV, \(3727<m_\alpha<3728\) MeV and \(\beta_{\rm CM}<0.015\). These follow from binary conservation as in N-245/N-256: the CM energy acceptance caps \(Q+E_{\rm CM}\) below the already treated \(17.711\) MeV. The lab boost gives \(103.675<p_{\alpha,\rm lab}<1.00012(165)+0.01502(3750)<222\) MeV and \(E_{\alpha,\rm lab}<3750\) MeV. Hence \(1.4<K_{\alpha,\rm lab}<6.7\) MeV for every direction. The two fuel losses together cost at most 0.4 MeV. For isotropic CM emission, or any zero conditional dipole at each incident pair, the conditional mean lab kinetic energy is \(K_\alpha^*+(\gamma_{\rm CM}-1)E_\alpha^*\). The first term lies between \(160^2/7478\) and \(165^2/7454\) MeV; the second is nonnegative and below 0.45 MeV. Thus the mean lies strictly between 3.42 and 4.11 MeV. A pooled lab isotropy assumption alone would not justify the conditional bound. [Two-body kinematics and nuclear masses](shaped-wall-burn-pressure.md) · [Thermal-channel CM bounds](shaped-wall-collisional-thermal-burn.md)

In keV per initially loaded pair, \(U_0+1000b\le U\le U_0+6700b\). With the zero-dipole condition these coefficients improve to 3020 and 4110. At 15 keV, a thermal alpha costs at most 45 keV while the two thermal fuel ions cost at least 45 keV together; replacing two ions by one alpha decreases or preserves the matched energy at the initial temperature. It follows that \(\theta(t)\ge15\). The next section shows \(90\le U_0<94\). The lower thermal energy \(1.5(4-b)\theta\) and \(b\le0.04\) then give \(\theta\le62\) keV for all directions and \(\theta\le44\) keV for zero conditional dipole.

For an actual fuel species put \(Q_s=\int q_s f_s\). At any time its BGK gain targets at least \(22.5(1-b)\), and the half-trace removed in a reaction costs at most the incident kinetic energy, hence at most \(200b'\) per unit time per fuel species. Thus \(F_s=Q_s-22.5+200b\) obeys \(F_s'+\nu F_s\ge177.5\nu b\ge0\), with zero initial value. The integrating factor \(\exp(\int\nu)\) proves \(Q_s\ge22.5-200b\). Accordingly the **survivors'** pressure temperature \(2Q_s/[3(1-b)]\) exceeds 10 keV for \(0\le b\le0.04\); at the endpoint the lower bound is 10.069 keV. The electron half-trace has no sink, starts at 45 and relaxes toward at least 45, giving pressure temperature at least 15 keV per electron. Neither assertion requires the reacting distributions themselves to be Jüttner.

## A finite clock with a changing collision temperature

Put \(\Lambda(t)=\int_0^t\nu(s)\,ds\). For either fuel form the **probability** envelope

\[
 g_s(t)=e^{-\Lambda(t)}M_{s,15}
     +\int_0^t e^{-(\Lambda(t)-\Lambda(v))}\nu(v)M_{s,\theta(v)}\,dv.
\]

The weights sum to one by integration of the attenuation factor. In the fuel Duhamel formula the target term carries an additional factor \(1-b(v)\), and transported reaction losses are subtracted. Thus \(0\le f_s(t)\le g_s(t)\) and \(g_s-f_s\) has mass precisely \(b(t)\). Each envelope is a mixture of thermal probability laws at temperatures in 15–62 keV. The two draws in the incoming product use independent mixture indices, so bounding only the diagonal of equal temperatures would be insufficient.

For each independent pair of temperatures in this entire square, the exact rational checker gives a lower expectation of **1.749303** for the accepted microscopic response in units of \(10^{-22}\,\mathrm{m^3/s}\), clipped at 10. It partitions the two parent momentum energies into 1 keV intervals up to 199 keV. For each one-keV temperature tile it uses the smaller endpoint lower bound on the Gaussian panel mass and the Jüttner partition correction. For independent isotropic momenta at fixed parent energies the classical relative energy is uniform between the squared difference and the squared sum of the two mass-weighted speed coordinates. The calculation retains only complete relative-energy panels guaranteed to lie in that interval for every input in the parent cell. Positivity permits dropping all other inputs; relativistic energy and Møller speed corrections enter the panel response. Integration of the uniform lower bound against the two independent mixture indices preserves it. [Rational two-temperature certificate](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/coupled_collisional_burn.py) · [Microscopic response enclosures](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/collisional_thermal_burn.py)

In moving from \(g_D\otimes g_T\) to the surviving product, at most \(10[1-(1-b)^2]\) of this clipped response is lost. The common number density contributes \(n_0\,10^{-22}=0.005\,\mathrm{s^{-1}}\). Up to the gate one therefore has

\[
 b'\ge0.005(1.749-20b),\qquad b(t)\ge0.08745(1-e^{-0.1t}).
\]

If the gate had not been reached by 6.2 s, the last expression would exceed 0.04 there, already by the cubic Taylor lower bound on \(e^{0.62}\). Continuity places the first crossing strictly before 6.2 s. The 5 s upper time and the intact-neutron cycle ceiling in N-256 used its fixed 15 keV bath. The upper rate and geometric inputs for that cycle would need to be checked anew for the changing-temperature mixture.

## A pressure floor that survives thermalization of the ash

Define the kinetic correction \(d_s=K_s-q_s=K_s^2/[2(K_s+m_s)]=q_s K_s/(K_s+2m_s)\). The Jüttner identity \(\int q_s K_s M_{s,\theta}=(3\theta/2)[u_s(\theta)+\theta]\) follows by integrating the momentum divergence of \(p K_s M_{s,\theta}\). Hence, for \(8m_s>6\theta\),

\[
 \int d_s M_{s,\theta}=u_s(\theta)-1.5\theta
 \le \frac{15\theta^2}{8m_s-6\theta}.
\]

At 15 keV all four initial particles have \(m_s>510\) keV, so each correction is below one keV and \(90\le U_0<94\). At 62 keV or below, each electron's thermal correction is below 15.6 keV, and each fuel or alpha thermal correction is below 0.005 keV (all ion masses exceed \(1.8\times10^6\) keV). At 44 keV or below the electron correction is below 7.62 keV. Every newborn alpha, in any direction, has correction below \(6700^2/(2\cdot3727000)<6.1\) keV.

These estimates bound the **actual** total correction. In the Duhamel formula at fixed species, the initial and thermal-gain weights sum to one before multiplication by their species counts. Bound each count by \(1,1,2,0.04\), respectively. The negative D/T reaction terms can only lower the correction and the surviving unrelaxed alpha source contributes at most \(6.1b\). This bounds \(\sum_s\int d_s f_s<32\) keV for \(\theta\le62\), and below 16 keV for \(\theta\le44\). At the gate \(U\ge130\) keV, increasing to 210.8 keV under zero conditional dipole. The actual scalar pressure is \(p=n_0(2/3)[U-\sum_s\int d_s f_s]\), with the keV-to-joule conversion understood. This yields 523 kPa and 1.04 MPa as the respective strict lower bounds. A static pressure-bearing interpretation would require equilibrium and stress support for that pressure on the actual specified volume. A transient can also exchange momentum with fields and boundaries.

These bounds concern the homogeneous subsystem. A shaped finite vessel further requires an extension of the collision law and reacting solutions through the edge, regularity and finite-propagation uniqueness there, a pressure allowance and a neutron and thermal-exhaust ledger. In particular, the four charged species do not include neutron-decay protons or nuclear recoil from neutron collisions in the fuel. Adding either process changes the particle and energy balances. [Time scale of physical neutron reactions](shaped-wall-neutron-daughter-pulse.md)

## Field required with the original whole-vessel flux

If a static equilibrium must support this gate and at least 21% of the **whole vessel** carries 1.04 MPa of excess over the exterior pressure, its mean excess is at least 218.4 kPa when the rest has nonnegative excess. Take the weakly bent original vessel, a magnetic outer boundary, no extra mechanical support inside the control volume, normalized whole-vessel cut flux at least 4.999 T, and the bending bound \(\delta\le0.001\). The transverse stress identity then requires a peak **above 5.05 T**. Indeed the lower side of the squared-field test is at least \(4.999^2+1.25\times10^{-6}(1.999)(218400)>25.535\ {\rm T}^2\), while the ceiling would allow at most \(1.001(5.05)^2<25.529\ {\rm T}^2\). This conclusion uses the stronger conditional CM angular result and the actual whole-vessel flux. It permits nonzero enclosed current, free pressure sheets and arbitrary intermediate pressure profiles. A fast evolving edge or an impressed support force introduces momentum terms outside the static test. [Weak transverse stress and boundary hypotheses](shaped-wall-transverse-virial.md) · [Compiled gate-field inequality](../../PlasmaLean/Design/CoupledCollisionalBurn.lean)
