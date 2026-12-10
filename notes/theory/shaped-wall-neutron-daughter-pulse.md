# Where the neutron energy goes by the first three-percent burn

| Field | Value |
|---|---|
| ID | N-255 |
| Kind | Finite-burn pressure test and delivery deadline |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-242, N-244, N-245, N-247 |
| Dependency requirement | The narrow homogeneous loss-only fuel, its first-passage clock, physical free-neutron lifetime, charged-energy ledger and specified deadline |
| Produces | A decay-daughter pressure floor and a whole-startup exclusion for a within-burn energy-delivery variant with an explicit edge-event allowance |
| Status | Kinematics, age-weighted gate bound, pressure and electrical inequalities checked in Lean. The plateau evolution and physical transport assumptions are given below. |
| Last updated | 10 December 2026 |

**A fast neutron that beta-decays in the N-242 pulse transfers at least 11.84 MeV to its proton and electron. By the first three-percent burn, at least 0.495% of the homogeneous population of fusion neutrons has decayed, but even the oldest batch has lost less than 1.9% by decay.** These numbers describe the original homogeneous loss-only D–T fuel with free neutrons, after adding the measured decay law. They sharpen the charged-energy exhaust requirement and distinguish delivery by the burn deadline from collection during the rest of the cycle. Neutron collisions in physical fuel require a separate transport model. [First-passage spectrum and burn](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md) · [Duration bounds and microscopic cross section](../reasoning/2026-12-10-shaped-wall-equilibrium/narrow-burn-clock.md) · [Lean results](../../PlasmaLean/Design/NeutronDaughterPulse.lean)

## Kinematics and the self-consistent homogeneous source

Use MeV, \(c=1\), for the collision kinematics. Let \(K_n,p_n,m_n\) denote neutron kinetic energy, momentum magnitude and rest energy. N-242/N-245 give \(12\le K_n<15.6\), \(p_n<171\), \(m_n>939\) for all narrow-shell emissions. For continuum beta decay \(n\to p+e^-+\bar\nu_e\), \(Q_\beta=m_n-m_p-m_e\in(0.782,0.783)\). In the neutron rest frame the antineutrino energy is at most \(Q_\beta\). Lorentz transformation of its energy gives

\[
 E_{\bar\nu}^{\rm lab}\le \frac{m_n+K_n+p_n}{m_n}Q_\beta<1.20(0.783)<0.94,\qquad
 11.84<K_p+K_e=K_n+Q_\beta-E_{\bar\nu}^{\rm lab}<16.383.
\]

The same bounds on charged kinetic energy hold if the uncollected radiation includes beta bremsstrahlung: the total rest-frame radiation energy is at most \(Q_\beta\), and its net momentum has magnitude at most that energy. The neutron rest mass already paid for by nuclear mass balance cannot be credited as heat. These statements concern free charged daughters; neutral bound-state branches require separate counting if included. The PDG gives the measured neutron mean life as \(878.4\pm0.5\) s; adopt explicit conservative input \(850\le\tau_n\le900\) s. Lab lifetime satisfies \(850\le L=\tau_n(1+K_n/m_n)<916\) s. [PDG neutron properties](https://pdg.lbl.gov/2025/AtomicNuclearProperties/neutron.html) · [NIST/CODATA particle masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf) · [Neutron energy and momentum bounds](shaped-wall-neutron-decay.md)

There is an exact kinetic interpretation of adding these sources on the homogeneous plateau. Start with the N-242 isotropic D/T distributions. Remove each fusing pair, create the alpha and neutron with a rotationally covariant joint emission law, remove each neutron at rate \(L^{-1}\), and inject the correlated proton and electron using an unpolarized rotationally covariant decay kernel. All spatially homogeneous one-particle momentum laws stay radial, even when individual emissions are correlated. Both reactions conserve local electric charge. Every species has zero mean vector current. A radial law is annihilated by the magnetic Lorentz transport for any static \(H(x)\) since momentum is parallel to velocity. With the original vacuum \(H\) and \(E=0\), these distributions therefore solve the homogeneous kinetic subsystem and supply the correct Maxwell sources. In a finite vessel the inference on a causally shielded plateau applies to a regular extension with the same finite-propagation uniqueness property for the augmented system. The original wall theorem established local well-posedness for its specified source model. Smoothness and estimates for a new curved transition with the physical three-body kernel, long-time confinement of the daughters, and changes in net charge or current outside the plateau require their own checks. [Original curved evolution and protected region](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md)

## The age of the neutrons at the gate

Let \(T\) be the first three-percent burn of the homogeneous fuel. The verified fuel-clock inputs give \(9.12<T<16\) s. Write \(R(s)\) for its number of fusion events per unit volume and time. In this model each fuel momentum population is nonincreasing because its only reaction term is a sink. Integrating the product of the two populations against the fixed nonnegative reaction kernel shows that \(R\) is nonincreasing. The neutron energy and its lifetime may be correlated with birth time. The probability lower bound uses the same upper lifetime for every neutron and permits this correlation.

Put \(x=(T-s)/T\), the age in units of the pulse length. Its birth weight \(r(x)=T R(T(1-x))\) is nondecreasing. The product \((x-1/2)(r(x)-r(1/2))\) is nonnegative on \([0,1]\), so \(\int x r\ge(1/2)\int r\). For \(z=(9.12/916)x\), the estimate \(e^z\ge1+z+z^2/2\) gives \(1-e^{-xT/L}\ge0.0099x\) on this interval. Integrating against the birth weights yields a decayed fraction \(d\ge0.00495\) of the homogeneous births by the gate. The upper bound for any batch uses \(1-e^{-t/L}\le t/L\le16/850<0.019\). These are continuum fractions or expectation bounds; they make no deterministic promise about individual decays in a finite sample.

## The charged pressure and startup ledgers

Apply the N-244 pressure-cap hypotheses to this augmented state with a homogeneous plateau of at least 95% of the *geometrical* marked volume, a one-percent radial liner gap and narrow initial pressure \(P\le 40.3\) keV per nominal pair. Assume the charged inventory and exhaust ledger counts the plateau source and any other gains or losses with their actual signs. Keeping the final mean charged pressure at its initial ceiling requires, in keV per nominal pair,

\[
A\ \ge\ 0.95[1.5P+0.03(q_\alpha+11840d)]-3(1.011/0.999)^2P.
\]

The added beta contribution exceeds 1.670 keV per nominal pair. For the angle-independent alpha addition \(q_\alpha\ge2330\), this gives **\(A>1.68\) keV/pair**. With zero conditional CM emission dipole for each incident pair, \(q_\alpha\ge3390\) gives **\(A>31.87\) keV/pair**. Heat transferred internally between charged species remains in this ledger. A collector may count exported heat for useful output only with its own collection efficiency and timing. [Original charged trace and volume bound](shaped-wall-burn-pressure.md)

Consider a distinct delivery target which charges the entire thermal startup and must pay for it **by this first crossing**. The N-245 deep-to-liner distance exceeds \(5cT_d\) for the predeclared \(T_d=16\) s. Even light from a deep birth cannot reach that liner by the gate. Grant perfect immediate access to the kinetic energy of every alpha and every already created beta daughter in the protected population. Absolute alpha energy satisfies \(K_\alpha\le17.590+0.120-12=5.710\) MeV. Thus gross promptly available credited energy is less than \(5.710+0.019(16.383)<6.03\) MeV per deep event, even with this optimistic access. Internal capture or recoil of *undecayed* neutrons, startup-energy recovery, other external power and separately funded nuclear reactions would change the ledger.

Normalize the **whole-cycle** test by the actual initially loaded pairs \(N_0\). Require full startup \(U_0/N_0\ge60\) keV, heater efficiency times electrical conversion efficiency at most 0.20, deep births at most \(0.03N_0\), and additional edge births at most \(0.0064N_0\). Grant every edge event \(18.50\) MeV, exceeding the entire D–T and beta mass release plus 0.120 MeV of incoming kinetic energy. Even with zero auxiliary costs the heater-adjusted gross income obeys

\[
 1000(0.20)[0.03(6.03)+0.0064(18.50)] =59.86\ \mathrm{keV/pair}<60.
\]

This rejects positive net export by the gate under those inputs. The deep 3% stopping condition alone gives no count bound for the edge, and a 95% geometric plateau is used only in the pressure test. The whole-cycle startup floor requires the corresponding full inventory or a measured cost, including its edge preparation. In the absence of edge events, a new prompt channel would need to deliver more than \(10-6.03=3.97\) additional MeV per deep birth even with the same optimistic credit for alphas and daughters. The original collection target allows energy delivered after the gate. Later beta decays can convert most of the neutron kinetic energy to charged energy. Recovering it requires a charged-transport, storage, degradation and conversion balance over that later interval. [Original collection and cycle accounting](shaped-wall-neutron-decay.md) · [Surface escape and possible collector locations](shaped-wall-neutron-escape-area.md)

## Physical interactions in the fuel

At 14 MeV JENDL-5 lists D and T neutron total cross sections of 0.8023 and 0.9913 barn. The corresponding elastic cross sections are 0.6247 and 0.9403 barn, and the \((n,2n)\) cross sections are 0.1772 and 0.0500 barn. D radiative capture has just 9.512 microbarn at this tabulated energy. With \(5\times10^{19}\,\mathrm{m}^{-3}\) of each isotope, a \(5.1\times10^7\,\mathrm{m/s}\) neutron and stationary targets, these totals give an initial first-interaction rate about \(0.46\,\mathrm{s}^{-1}\). That monoenergetic sample illustrates the importance of collisions on this particular macroscopic pulse scale. It does not supply a certified rate across the moving-ion spectrum, energy deposition per collision, or a thermal recovery fraction. Elastic recoil can heat the charged bulk, breakup depletes fuel and supplies secondary neutrons, and radiative capture changes the nucleus and can export energy as photons. Quantitative internal recovery must transport all products, update the fuel clock and pressure ledger, and identify the energy actually collected by the deadline. The free-flight exclusions leave this possible physical channel open. [JAEA JENDL-5 deuterium](https://wwwndc.jaea.go.jp/jendl/j5/elm/Table/z001/T2.html) · [JAEA JENDL-5 tritium](https://wwwndc.jaea.go.jp/jendl/j5/elm/Table/z001/T3.html)
