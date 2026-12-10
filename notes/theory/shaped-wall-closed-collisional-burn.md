# Four-percent fuel burn with energy-conserving velocity relaxation

| Field | Value |
| --- | --- |
| ID | N-257 |
| Kind | Finite-pulse kinetic construction, fuel-energy balance and collection obstruction |
| Addresses | G-2, G-7, G-8, G-10, Q-39 |
| Depends on | N-256 accepted D–T kernel, N-242 daughter kinematics, N-247 deep-volume collector bound |
| Produces | A bath-free fuel model, a 2.49–10.87 s crossing interval, a surviving pressure-temperature floor, and a conditional intact-neutron cycle exclusion |
| Status | The homogeneous solution and moment reductions are proved below; rational quadrature certifies the physical fit integrals. Lean checks the energy, depletion and first-passage implications. |
| Last updated | 2026-12-10 |

**A homogeneous D–T fuel at \(5\times10^{19}\,\mathrm{m^{-3}}\) per species, initially at 15 keV, reaches 4% burn between 2.49 and 10.87 seconds under a species-energy-conserving collision model.** The actual surviving pressure temperature of each species exceeds 10.06 keV until this gate. The collision rates may be chosen independently and can vary with time. No external heat is supplied to the fuel during the pulse.

## Model and energy

For each species \(s\in\{D,T\}\) normalize the initial population to one, use momentum measure \(d^3p\), and let \(K=\sqrt{m_s^2c^4+c^2|p|^2}-m_sc^2\) in keV. Write \(M_{s,\theta}\propto e^{-K/\theta}\) for the normalized Maxwell–Jüttner law, \(N_s=\int f_s=1-b\), and \(W_s=\int K f_s\). With \(E=0\) and an isotropic population in the rest frame, prescribe the local collision and binary loss by

\[
 \partial_t f_s=\nu_s(t)(N_sM_{s,\theta_s}-f_s)-R_s,\qquad
 \int K M_{s,\theta_s}=W_s/N_s .
\]

Here \(R_s(p)=n_0 f_s(p)\int k_{\rm phys}(p,q)f_{s'}(q)dq\), \(n_0=5\times10^{19}\,\mathrm{m^{-3}}\). The physical kernel is the smoothly accepted Bosch–Hale cross section times Møller speed from N-256. Acceptance is one for CM energies 9–81 keV and incident reference energies \(E_{0,s}=|p|^2/(2m_s)\le199\) keV, and vanishes outside CM energies 8–90 keV or if either incident \(E_{0,s}\ge200\) keV. These two restrictions are part of the model. The clipping used below is solely a lower estimate on that accepted channel. [N-256 kernel and units](shaped-wall-collisional-thermal-burn.md) · [Bosch and Hale microscopic fit](https://doi.org/10.1088/0029-5515/32/4/I07)

The BGK term has exactly zero number and kinetic-energy moments by construction and zero momentum moment by isotropy. Each species relaxes only toward its own energy-matched law. There is no D–T–electron temperature equilibration or return of alpha energy to the fuels in this example. This is a rest-frame relaxation model. A multispecies Coulomb or covariant collision operator requires a new comparison. [Bhatnagar, Gross and Krook, original collision model](https://doi.org/10.1103/PhysRev.94.511)

The matched temperature is unique. The thermal mean energy rises from zero to infinity, with derivative \(\operatorname{Var}_{M_\theta}(K)/\theta^2>0\). The source is locally Lipschitz in \(L^1((1+K)d^3p)\) away from zero mass and zero mean energy. Choose continuous nonnegative, locally bounded rates \(\nu_s\); their sizes do not enter the clock. Boundedness of the accepted kernel gives a bounded loss frequency \(L\). The integrating factor of the loss equation preserves positivity, \(N_s\ge e^{-Lt}\), and \(W_s\ge W_s(0)e^{-Lt}\). The upper bounds \(N_s\le1,\ W_s\le W_s(0)\) and the positive lower bounds extend the local solution throughout each finite pulse. The two loss masses agree at every time. Thus \(b\) is differentiable and nondecreasing.

Let \(m=m_sc^2\) in keV. Thermal integration by parts gives \(\mathbb E(p\cdot v)=3\theta\), \(\mathbb E(Kp\cdot v)=3\theta(\mathbb E K+\theta)\). Since \(K\le p\cdot v=2K-K^2/(m+K)\), this implies \(\mathbb E K^2\le12\theta^2\) and

\[
 1.5\theta\le\mathbb E K\le1.5\theta+6\theta^2/m .
\]

Each accepted event removes at most 200 keV from each fuel species because \(K\le E_0\). For \(m\ge1.8\times10^6\) keV,
\[
 22.5-200b\ \le W_s\le22.501,\qquad
 10\le\theta_s\le16\quad(0\le b\le0.04).
\]
The upper temperature follows from the lower thermal mean; using it in the upper thermal mean costs under 0.001 keV. Substituting \(b=0.01,0.02,0.03,0.04\) gives the four lower temperatures in the table below, valid at every earlier time as well.

## The velocity distribution through the gate

Set \(L_s(t)=\int_0^t\nu_s\). Integrating the linear attenuation \(-\nu_s f_s\) along the actual solution gives \(0\le f_s\le A_s\), where

\[
 A_s(t)=e^{-L_s(t)} M_{s,15}+
 \int_0^t e^{-(L_s(t)-L_s(u))}\nu_s(u)N_s(u)M_{s,\theta_s(u)}du .
\]

The difference \(A_s-f_s\) is the reaction sink integrated with the same nonnegative attenuation. This formula allows the target temperatures to depend on the entire evolving distributions. The envelope has mass \(a_s\in[1-b,1]\). It is a positive mixture of the temperature-indexed laws, including its initial atom. Each temperature is at most 16 keV up to the gate, so \(\int K^2 f_s\le3072\ {\rm keV}^2\). The true half pressure trace \(Q_s=\int (p\cdot v/2) f_s\) therefore satisfies \(0\le W_s-Q_s\le3072/(2m)<0.001\) keV per initial ion. In particular the kinetic pressure temperature \(2Q_s/[3(1-b)]>10.06\) keV; this is measured on the survivors, which need not be Maxwellian.

Take a clipped kernel of cap \(h\) in units of \(10^{-22}\,\mathrm{m^3/s}\). If its integral is at least \(C\) for every pair of temperatures in the admissible range, its integral against \(A_D\otimes A_T\) is at least \(C a_D a_T\). The difference of the envelope and survivor pair measures is positive of mass \(a_Da_T-(1-b)^2\). Since \(C\le h\) and \(a_Da_T\le1\), the actual burn rate obeys

\[
 b'\ge0.005\left[C a_Da_T-h(a_Da_T-(1-b)^2)\right]
     \ge0.005[C-h(2b-b^2)]\quad\mathrm{s}^{-1}.
\]

For different Gaussian momentum temperatures \(\theta_D,\theta_T\), the relative-energy gamma density uses \(\Theta=(m_T\theta_D+m_D\theta_T)/(m_D+m_T)\). Over \(\theta_{\rm lo}\le\Theta\le16\), its minimum at fixed energy occurs at one of the two endpoints, since \(\Theta^{-3/2}e^{-E/\Theta}\) has a single maximum. The checker panelizes the CM-corrected relative-energy interval, bounds the individual 199 keV tails at 16 keV, and uses each Jüttner partition-function correction. It applies this Gaussian comparison to each thermal pair in the mixture. For the upper bound it uses the density at the maximum, which occurs at \(2E/3\) clamped to the temperature interval, and bounds the entire accepted kernel. [Reproducible rational checker](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/closed_collisional_burn.py)

| First burn level | Lower temperature (keV) | Cap \(h\) | Thermal pair mean \(C\) exceeds | Survivor pair rate coefficient exceeds | Increment (s), upper |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1% | 13.7 | 10 | 1.8254 | 1.6264 | 1.23 |
| 2% | 12.5 | 10 | 1.5535 | 1.1575 | 1.73 |
| 3% | 11.3 | 7 | 1.1298 | 0.7161 | 2.80 |
| 4% | 10.0 | 4 | 0.7051 | 0.3915 | 5.11 |

Each time bound divides 0.01 by the corresponding derivative floor. The intermediate and mean value theorems applied successively ensure that the four gates occur before 1.23, 2.96, 5.76 and 10.87 seconds. No stage assumes a derivative estimate after its own gate. The upper normalized pair response is below 3.21 across all the mixed temperatures, hence \(b'\le0.005(3.21)\). The first 4% crossing must take at least \(8/3.21>2.49\) seconds.

## Physical realization and remaining energy claims

Use the actual time-independent N-220 harmonic field in the protected region. Spatially uniform isotropic distributions annihilate both streaming and the magnetic rotation in momentum. Isotropic CM daughter emission preserves isotropy of the charged alphas. Each event removes exactly \(2e\) of fuel charge and creates one alpha of charge \(2e\). A time-independent isotropic electron population maintains neutrality, and all charged currents vanish. This realizes the stated homogeneous kinetic equations and the vacuum Maxwell field. An entire vessel with ideal specular reflection of charged species is one compatible kinetic boundary condition; the wall must then carry the corresponding mechanical stress. For a protected plateau, restrict to its domain of dependence with the matching initial data. Neither construction supplies a realistic thermal plasma–wall interface. [N-256 spatial realization](shaped-wall-collisional-thermal-burn.md)

The pair collision relaxation requires no elastic fuel heat. In each actual reaction the daughters take the incoming energy and the nuclear rest-energy release. Escaping neutral energy must be booked at the physical exit. If alphas remain collisionless in the core and electrons remain at their initial 15 keV, the N-256 angular kinematics give at least 950 keV of scalar-pressure contribution per retained alpha. At the gate the sum per initial pair exceeds \(2(2/3)(14.5-0.001)+2(15)+0.04(950)\) keV, or 699 kPa at the stated density. This example does not establish static force balance for that charged pressure.

In the N-247 finite-plateau collection model let \(f\ge0.99\) be the initial deep fuel fraction and \(F\) the energy-weighted intact-neutron survival fraction with two-ended flight bound \(2T fF\le180(1-f)\), using seconds. Even with unlimited collection after the crossing, complete reaction of all other fuel, 18 MeV per neutron, and heating efficiency times conversion efficiency \(0.20\), the return per initial pair on the absorbed-startup basis is at most \(3600[0.04 fF+(1-f)]\) keV. Inserting \(T\ge8/3.21\) gives less than 88.1 keV, below the 90 keV startup floor. This applies to intact-neutron energy and the stated stand-off. Product energy deposited within the fuel, blanket multiplication, other conversion channels and startup recovery each need a separate ledger. [Deep-volume collector inequality](shaped-wall-neutron-escape-area.md) · [N-256 startup and daughter accounting](shaped-wall-collisional-thermal-burn.md)

Lean proves exact cancellation of the refresh energy, the thermal and surviving pressure implications, the clipped envelope and mixture bounds, and the four successive clock comparisons. The homogeneous nonlinear existence argument and relativistic reductions are manuscript proofs. The numerical means are certified under the specified microscopic fit and smooth acceptance. [Lean source](../../PlasmaLean/Design/ClosedCollisionalBurn.lean)
