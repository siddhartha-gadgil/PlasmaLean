# Free-neutron lifetime and a remote shaped-wall collector

| Field | Value |
| --- | --- |
| ID | N-245 |
| Kind | Finite-flight obstruction and cycle budget |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-242 |
| Dependency requirement | The 16 s design horizon, the sufficient curved-layer clearances, the narrow fuel spectrum, and an exterior passive collector crediting incident neutron kinetic energy. |
| Produces | A deep-birth recovery ceiling and a conditional exclusion of positive cycle export. |
| Status | The scalar kinematic bounds, clearance implication, exponential estimate, and cycle arithmetic are checked in Lean. The physical lifetime, birth and collection model, and geometric inputs are stated below. |
| Last updated | 10 December 2026 |

**A free neutron born in the protected hot core of the 16 s construction has less than a \(5/8\) chance of reaching the liner intact.** This caps expected incident neutron kinetic energy at 9.75 MeV per deep birth, below the 11.4 MeV of useful heat credited in the narrow-shell example. The estimate grants unlimited collection time and perfect absorption of surviving neutrons. It applies to N-242's specified large-buffer realization when free-neutron beta decay is included. [N-242 construction and cycle budget](shaped-wall-reacting-core.md) · [Lean bounds](../../PlasmaLean/Design/ShapedWallNeutronDecay.lean)

### Momentum and decay length

Take D and T lab kinetic energies below 60 keV and the binary channel \(D+T\to\alpha+n\). In this paragraph use \(c=1\) and energies in MeV. Each fuel momentum has magnitude \(\sqrt{K(K+2m)}\), giving \(p_D<15.01\), \(p_T<18.37\). Hence \(\beta_{\rm CM}<33.38/4684.53<0.00713\) and \(\gamma_{\rm CM}<1.00003\). The invariant mass \(M\) lies between \(m_D+m_T\) and \(m_D+m_T+0.12\). Write \(Q=M-m_\alpha-m_n\). The mass values give \(0<Q<17.711\), \(m_\alpha<3727.38\), \(939<m_n<940\). The neutron CM kinetic energy \(Q(2m_\alpha+Q)/(2M)\) is below 14.15. Therefore \(p_*<\sqrt{14.15(1880+14.15)}<164\) and \(E_*<955\). Boosting parallel to the CM velocity maximizes lab energy and hence lab momentum at fixed \(M\). In SI notation this gives
\[
 p_n c < 1.00003(164+0.00713\cdot955)\ {\rm MeV}<171\ {\rm MeV},
 \qquad K_n=\frac{(p_nc)^2}{E_n+m_nc^2}<15.6\ {\rm MeV}.
\]
These bounds hold for every emission direction. [CODATA nuclear masses](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) · [N-242 binary kinematics](../reasoning/2026-12-10-shaped-wall-equilibrium/dilute-reacting-pulse.md)

The PDG 2025 neutron properties table gives a rest-frame mean life of \(878.4\pm0.5\) s. Adopt the conservative physical input \(0<\tau_n\le900\) s. Under exponential decay, a free flight of length \(L\) has survival probability \(\exp(-L/\ell_n)\), where \(\ell_n=\gamma_n\beta_n c\tau_n\). The boost bound gives \(\ell_n/c<(171/939)900\ {\rm s}<165\ {\rm s}\). This is the decay length of a D–T neutron with the stated parents. Using \(c\tau_n\) as its lab decay length would overestimate survival. [PDG neutron properties](https://pdg.lbl.gov/2025/AtomicNuclearProperties/neutron.html)

### Distance to first interception

Fix the design horizon \(T_d=16\) s before choosing the dilation. The curved-layer construction chooses a local comparison radius \(R>2cT_d+2\ell_{\rm ref}\), transition width \(w>0\), and minimum Euclidean separation \(Dd_1>2w+2R\) from the undeformed interface to the enclosing liner. A deep birth is at distance greater than \(w+cT_d\) inside that interface. Every ray to the enclosing liner first crosses the interface. The path up to that crossing has length greater than \(w+cT_d\), and the subsequent path has length at least \(Dd_1\), including any returns across the interface. Thus
\[
 L>w+cT_d+Dd_1>5cT_d=80\,c\,{\rm s},
 \qquad
 P_{\rm surv}<e^{-16/33}<5/8.
\]
For the last inequality, \(e^{1/33}\ge34/33\) and \((34/33)^{16}>8/5\) by rational arithmetic. The 3% homogeneous burn stops at its first crossing \(0<t_\star<16\) s. This earlier stopping time leaves the chosen liner in place. The coefficient five comes from sufficient clearance conditions used in this particular existence proof. A different proof using a smaller causal neighborhood, a closer collector, or a different predeclared horizon would require its own distance estimate. N-242's upper bound on the flight time of undecayed rays remains compatible with this lower bound on distance. [Curved-layer clearances](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md) · [First-passage stopping rule](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md) · [Geometric collection bound](../reasoning/2026-12-10-shaped-wall-equilibrium/finite-neutron-collection.md)

For any distribution of deep births, weighting the pointwise survival probability by the nonnegative birth kinetic energy bounds both the intact count fraction and the intact kinetic-energy fraction by \(5/8\). Even if every survivor deposits all its kinetic energy, N-242's expected useful heat ceiling is \((5/8)15.6=9.75\) MeV per deep birth. Its sufficient recovery assumption calls for \(0.95(12)=11.4\) MeV. The same estimate applies to the continuum transport equation with a neutron decay sink. For a finite sample it is an expectation bound.

### Sizing the liner to the first 3% burn

The selected fuel shells take **more than 9.12 seconds** to reach 3% burn under the specified Bosch–Hale microscopic law at the stated density. The earlier production bound gives a first crossing before 16 seconds. These bounds apply together when the smooth reaction cutoff equals one on 10–31 keV and is supported in 5–35 keV. The angle-averaged rate ceiling is \(6.780\times10^{-23}\,{\rm m^3/s}\). If \(f\) is the surviving fraction and the rate coefficient never exceeds \(k\), then \((1/f)'\le n_0 k\). Integrating to \(f=0.97\) yields the lower time bound. A calculation over the wider fuel speed intervals, even allowing the supplied upper cross section to increase by 5%, gives a clock above 8.07 seconds. The 5% allowance is a tested sensitivity assumption about the microscopic fit.

On those wider speed intervals the neutron kinetic energy is below 14.65 MeV and its maximum decay length divided by \(c\) is below 160 seconds for every emission angle. Consequently a liner chosen with the same sufficient geometry at **any horizon covering the first crossing**, including the crossing itself, receives expected intact-neutron kinetic energy per deep birth below \(14.65\exp[-5(8.07)/160]<11.4\) MeV. The 9.75 MeV ceiling above uses the original 16-second design. The minimum-time result rules out restoring the specified collection credit by shortening that design horizon to match the actual burn. [Microscopic angular integral and clock](../reasoning/2026-12-10-shaped-wall-equilibrium/narrow-burn-clock.md) · [Exact rational rate check](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/narrow_burn_clock.py) · [Lean reciprocal clock and loss of collection credit](../../PlasmaLean/Design/ShapedWallNeutronDecay.lean)

### A conditional cycle exclusion

Normalize all counts by the initially loaded number of D–T pairs \(N_0\) (one D, one T, two electrons). Assume all four constituents have initial pressure temperature at least 10 keV in this normalization. The kinetic-energy identity \(K\ge \boldsymbol p\cdot\boldsymbol v/2\) gives \(U_0/N_0\ge60\) keV. Charge the full thermal startup \(U_0/\eta_h\). Let \(\eta_e\) denote electrical conversion efficiency, and suppose the **actual** product \(\eta_h\eta_e\le0.20\). The efficiencies 50% and 40% give this value. Lower efficiency guarantees alone allow a higher actual product. Up to \(t_\star\) there are at most \(0.03N_0\) deep births, since exactly 3% of the original fuel pairs in the deep region react. Grant every nondeep birth its entire 15.6 MeV upper bound. If these births number at most \(\delta N_0\), the optimistic converted neutron energy multiplied by \(\eta_h\), in keV per loaded pair, is at most
\[
  1000(0.20)\big(0.03\cdot9.75+15.6\delta\big)=58.5+3120\delta.
\]
At \(\delta\le1/2500\) this is at most **59.748 keV**, below the 60 keV cost even with zero auxiliary draw. This excludes positive expected net export from the stated neutron credit. A 95% deep volume fraction alone gives no such edge-event bound. In the fixed-template scaling, the bounded edge event rate and \(O_T(D^2(w+cT_d))\) edge volume give \(\delta=O_T((w+cT_d)/D)\to0\). The 60 keV parent-energy assumption at the edge can be retained for sufficiently large \(D\) for the narrow preparation. The initial compact fuel bands have strict margin, and the local estimate \(\|E\|_\infty=O_T(1/w+1/D)\) bounds the kinetic-energy change by \(|q|cT_d\|E\|_\infty\). Existence of an allowed dilation satisfying all current and engineering caps is a separate input. [Pulse support, edge volume and current restrictions](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md) · [Narrow-shell startup and inventory](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md)

At fixed template and fixed production horizon, all birth points are separated from the liner by at least \(L_{\min}=Dd_1-2w-cT_d\). The initially occupied support gives the \(2w\) term and no parent travels faster than \(c\). Since \(w/D\to0\), even the largest possible survival probability is bounded by \(\exp[-L_{\min}/(165\,c\,{\rm s})]\to0\). With closed fuel inventory, at most one birth per initial pair, uniformly bounded birth energy and a positive startup cost per pair, arbitrarily large dilations eventually fail a neutron-only net-export test at every physical efficiency. A usable finite dilation, if present for a different budget, must satisfy both lower bounds from pulse construction and an upper bound from collection.

### What is collected

The collector here is the passive liner enclosing the stated clearance. It credits kinetic energy carried there by intact free neutrons. Free beta decay produces a proton, an electron and an electron antineutrino. A proton can carry much of the lab kinetic energy of a fast decaying neutron. Recovering that energy requires a distinct charged-particle transport and capture budget. Additional blanket reaction energy, interceptors inside the stated clearance, and incident energy from charged fusion products also change the ledger. The calculation conditions on the stated birth bounds. Adding the beta daughters as self-consistent charge and current sources to the full shaped-device charged evolution would require a fresh evolution argument. [PDG neutron particle listing](https://pdglive.lbl.gov/Particle.action?node=S017)

[N-247](shaped-wall-neutron-escape-area.md) proves a stronger exclusion from the protected fuel volume itself, even with an ideal collector at its boundary.
