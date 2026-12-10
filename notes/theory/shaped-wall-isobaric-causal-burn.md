# A pressure-matched kinetic launch and the loss of static balance during burn

| Field | Value |
|---|---|
| ID | N-279 |
| Kind | Common initial equilibrium and kinetic construction, followed by a whole-vessel static exclusion |
| Addresses | G-1, G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-220, N-233, N-258, N-265, N-269, N-275 |
| Dependency requirement | Accepted weak N-220 geometry and sufficiently large dilation, an initially fully ionized classical gas, nonradiating local conservative BGK and selected relativistic D–T kinetics, a rigid specular perfectly conducting wall |
| Produces | Finite-pressure stable ideal launch, two persistent marked field tori, whole-load absorbed gain above 3.249 and a signed volume-pressure obstruction at four-percent core burn |
| Status | Launch, energy accounts, integrated pressure obstruction, wall incidence and dilute-layer tests have Lean proofs from the physical inputs described below. Smooth kinetic evolution uses the manuscript continuation argument of N-275. |
| Last updated | 10 December 2026 |

A dense 0.1 keV deuteron/electron edge matches the hot D–T plasma at **480,652.9902 Pa**. The actual kinetic stress at every point of the initial vessel is therefore the stress of a single static ideal-MHD equilibrium on the original marked guide. Its rigid-wall ideal energy is nonnegative. On this launch the core subsequently burns 4% of its fuel before 6.2 seconds, with whole-load absorbed gain above **3.249**. At that crossing the measured fields and pressure **cannot** be a static scalar-pressure MHD equilibrium, even allowing arbitrary magnetic response in the transition. The cold edge receives **817–818 GW/m² of one-way charged kinetic power** throughout. A wall incident-power limit at the MW/m² scale excludes this version independently of its ideal specular reflection. [Compiled tests](../../PlasmaLean/Design/IsobaricCoreBurn.lean)

## One launch supports the pressure, transform and frozen ideal energy

Use the geometry, cutoff and kinetic equations of N-275. The hot preparation has deuterons and tritons at density \(n_0=5\times10^{19}\,\mathrm m^{-3}\) each, electrons at \(2n_0\), all at 15 keV. The cold preparation contains only deuterons and electrons at \(n_c=300n_0=1.5\times10^{22}\,\mathrm m^{-3}\) each and 0.1 keV. Write \(w\) for the smooth hot fraction, one through minor radius \(0.70\ell\), zero from \(0.75\ell\). At every point mix the two momentum densities as \(wF^h+(1-w)F^c\). They each have zero current and charge. Integration by parts in a Jüttner law gives \(\int p_iv_j f\,d^3p=n\theta\delta_{ij}\). The uncentered and thermal stresses coincide at launch. In units of \(n_0\,\mathrm{keV}\), both preparations have total scalar pressure 60 because \(4(15)=2(300)(0.1)\). Linearity gives \(P(x)=p_0\mathbf{1}\) throughout the transition as well. Charge, current and flow vanish. [Common-rate mixture and initial data](shaped-wall-causal-burn.md)

Set \(E=0\) and \(B=H\), the actual harmonic Neumann field of the shaped vessel. The interior satisfies \(\nabla p_0=0=(\nabla\times H)\times H/\mu_0\). The specified rigid wall bears the normal pressure in addition to magnetic traction. At a 5 T field scale \(2\mu_0p_0/(5\,\mathrm T)^2\simeq0.0483\). The density, composition and entropy vary in space. This does not affect the frozen fixed-wall potential energy: an adiabatic deformation with Jacobian \(J\) has internal-energy integrand \(p_0J^{1-\gamma}/(\gamma-1)\) in the initial volume for a fixed \(\gamma>1\). Magnetic flux is carried by that deformation. Consequently
\[
 2\delta W=\int_\Omega\left(\mu_0^{-1}|\nabla\times(\xi\times H)|^2+
                    \gamma p_0|\nabla\cdot\xi|^2\right)dx\ \ge0
\]
for ideal displacements tangent to the stationary wall. Variable positive inertial density changes the kinetic norm. This result includes neutral displacements and concerns the single-fluid ideal closure. The individual particle laws evolve immediately. [Rigid-wall Hessian derivation and compiled nonnegativity](shaped-wall-reactive-wall-stability.md) · [Static vacuum pressure theorem](../../PlasmaLean/Theory/Equilibrium/VacuumPressure.lean)

## A single pulse and its full fuel-preparation cost

Keep the local momentum- and energy-matched four-species BGK with rate \(1\,\mathrm s^{-1}\), the selected smooth two-body reaction with conditionally isotropic CM emission, and no radiation, neutron scattering or neutron decay. The high density of the cold endpoint changes the constants in N-275's finite-time weighted Sobolev continuation proof. All initial homogeneous mixtures still form a compact family with uniformly positive electron density and energy, bounded counts and finite energy. Their tritium density is at most \(n_0\). After fixing this new family and the accepted shape, choose \(\ell\ge4\times10^{10}\,\mathrm m\) **and** sufficiently large for that continuation. The first number enforces light-cone clearance. The second threshold remains unevaluated. The protected hot tube \(d\le0.65\ell\) and cold region \(d\ge0.80\ell\) then have the exact homogeneous laws and fields throughout. The core has zero signed outward kinetic heat and particle flux through every oriented surface element. At its four-percent crossing \(T_4<6.2\,\mathrm s\), each surviving fuel remains above 10 keV pressure temperature and electrons remain at or above 15 keV. No prompt neutron hits the wall in this interval. [Finite propagation and smooth transition](shaped-wall-causal-burn.md) · [Hot clock and pressure](shaped-wall-coupled-collisional-burn.md)

Let \(V_1=2\pi^2R\ell^2\) and \(L=V_1^{-1}\int_\Omega w\,dx\). Initial tritium is \(n_0 L V_1\) with \(L\le0.75^2\). At least \(0.04(0.65)^2n_0V_1\) events occur, more than 3% of all initially loaded tritons. To bound the total absorbed startup heat, use the thermal mean-energy estimate, with all energies in keV and \(M_s=m_sc^2\),
\[
 u_s(\theta)\le1.5\theta+\frac{15\theta^2}{8M_s-6\theta}.
\]
Taking \(M_e\ge510\), \(M_D,M_T\ge1.8\times10^6\), the hot endpoint costs less than 91.70 and the dense cold endpoint less than 90.012 in units of \(n_0\,\mathrm{keV}\). The volume is at most \(1.00034^2 V_1\), so the *complete* startup costs at most \(90.012(1.00034)^2+(91.70-90.012)(0.75)^2\) in units of \(n_0 V_1\,\mathrm{keV}\). There is no sustaining heat. Mass-difference release over the pulse exceeds \(17500(0.04)(0.65)^2\) in the same units. Their ratio exceeds 3.249. This account assumes the charged kinetic stock is the absorbed preparation input for already ionized species on a preinstalled guide. Loading, ionization, field installation, radiation, electrical conversion and collection are different physical accounts. [Jüttner defect and binary-energy bounds](shaped-wall-coupled-collisional-burn.md)

## What the cold material actually sees

For one isotropic Jüttner gas the gross incident kinetic power is \(Q=n\langle K|v|\rangle/4\). Put \(t=\theta/M_s\) and let \(X\) have a gamma distribution with shape \(3/2\) and scale one. In physical units the exact radial expression is
\[
 Q=n\theta c\sqrt{\frac{2t}{\pi}}\,
 \frac{1+3t/2}{Z(t)},\qquad
 Z(t)=\mathbb E[(1+tX)\sqrt{1+tX/2}].
\]
Here \(n\theta\) is in pascals. To check the flux and its normalization, substitute \(x=K/\theta\) in the momentum integral. One has \(|p|^2=(K^2+2M_s K)/c^2\) and \(|v|d|p|=dK\). The numerator is proportional to \(\int K(K^2+2M_sK)e^{-K/\theta}dK\). The denominator uses the radial Jacobian \(x^{1/2}(1+tx)\sqrt{1+tx/2}\,dx\). The hemisphere cosine integral supplies the factor \(1/4\).

Using \(1\le\sqrt{1+y}\le1+y/2\), \(\mathbb EX=3/2\), \(\mathbb EX^2=15/4\), one gets \(1+1.5t\le Z(t)\le1+1.875t+0.9375t^2\). Thus the ratio correcting the nonrelativistic flux is in \((0.9999,1]\) for both species. The cold electron and deuteron nonrelativistic powers lie in \((804,804.4)\) and \((13.27,13.3)\) GW/m², using the deliberately broad electron and deuteron rest-energy intervals [510.9,511.1] and [1,875,000,1,876,000] keV. Summing the corrected fluxes gives the stated 817–818 GW/m². Perfect specular reflection returns this power, yielding zero net charged heat but a nonzero normal mechanical load. Net deposition at a real surface requires a material response. [CODATA 2022, Table XXXIII](https://doi.org/10.1103/RevModPhys.97.025002) · [Half-space normalization for the Maxwellian limit](../../PlasmaLean/Theory/Kinetic/MaxwellianIncidence.lean)

There is an elementary tradeoff even if the common wall temperature is adjustable. At fixed \(p_0\) the density of each species is \(p_0/(2\theta)\). For \(0<\theta\le0.1\) keV the same relativistic bounds imply \(Q>817\sqrt{\theta/0.1}\) GW/m², since \(n\theta\) is fixed. A 10 MW/m² incident ceiling would require \(\theta<1.5\times10^{-11}\) keV and \(n>10^{32}\,\mathrm m^{-3}\) in this idealized classical family. The fully ionized, nondegenerate Jüttner model has no established validity there. Conversely, imposing a lower edge density at 0.1 keV leaves a pressure deficit.

## The gated fields fail the whole-vessel static test

The hot core pressure exceeds 1.04 MPa at \(T_4\) while the protected edge still has \(p_0\) and \(B=H\). For scalar-MHD testing take \(p\) to be the measured local charged thermal pressure, one third of the thermal-stress trace, which is nonnegative even in the transition. If this gate had static isotropic force balance with these pressures, the material-edge traction would equal the traction of its launch equilibrium. The PEC boundary keeps the magnetic cut flux fixed by Faraday's law. The pairing \(\int H\cdot(B-H)\) vanishes by writing \(H\) as a vacuum potential gradient on the cut-open solid torus: normal tangency kills the physical wall term and the remaining potential jump multiplies the zero cut-flux difference. Subtracting the two weak stress tests against \(x\) would give
\[
 3\int_\Omega(p-p_0)\,dx+\frac{1}{2\mu_0}\int_\Omega|B-H|^2\,dx=0 .
\]
The signed integral actually satisfies
\[
 \int_\Omega (p-p_0)\,dx\ \ge
 \left[1{,}040{,}000(0.65)^2-480{,}652.9902(0.80)^2\right]V_1
 >131{,}782\,\mathrm{Pa}\,V_1 .
\]
The calculation allows the entire transition to fall to zero pressure. It excludes any intermediate magnetic response compatible with the measured boundary trace and flux. It also explains the required mechanical difference in a genuinely time-dependent system, whose momentum storage and electric stress have their own balance. [Weak affine virial and cut-flux pairing](../../PlasmaLean/Theory/Equilibrium/WallVirial.lean) · [Time-dependent stress identity](shaped-wall-finite-pulse-virial.md)

The separation already begins at launch. The hot reaction rate is positive and its first-order pressure source is positive: the alpha half-trace \(p\cdot v/2\) exceeds half its kinetic energy, at least 700 keV, while the two accepted parents together lose at most 400 keV in that moment. The initial core BGK term is zero. The cold pressure derivative vanishes, and \(\partial_t B(0)=-\nabla\times E(0)=0\) throughout. If a smooth sequence of static balanced snapshots continued on an interval starting there, differentiating \(\nabla p=(\nabla\times B)\times B/\mu_0\) at launch would give spatially constant \(\partial_t p(0)\), contradicting these two open regions. A time-dependent fluid with inertia, anisotropic stresses or sources is a different test.

## Can a magnetic layer carry a dilute edge?

For the prescribed radial velocity mixtures every charged current vanishes at every starting point. Exact static Ampère matching then requires zero curl of \(B\) wherever these are the only carriers. Hence any progressive radial dilution at fixed 0.1 keV that changes \(p\) is incompatible with this same current-free static construction. Keeping the same wall magnetic trace and cut flux gives a second obstruction to an arbitrary interior magnetic layer when the core exceeds the reduced wall pressure and the plasma pressure elsewhere is at least its edge value. The signed virial above applied with the new edge pressure again requires nonpositive mean pressure excess.

A layer with additional currents and changed boundary traction can pass a straight-cylinder test. For \(B=B_z(r)e_z\) and a specified nonincreasing \(p(r)\), take \(B_z^2=B_i^2+2\mu_0(p_i-p(r))\), \(J_\theta=-B_z'/\mu_0\). This is exact radial force balance. Dropping from \(p_0\) to negligible pressure starting at 5 T raises the outer field to about 5.119 T and changes the flux if the same inner field is retained. The stated isotropic carriers cannot supply that current. More generally, along any arclength path crossing a smooth equilibrium layer, \(|\Delta p|\le B_{\max}\int|J|\,ds\). Neutral singly charged carriers of each sign at density \(n\) have \(|J|\le2ecn\), even with arbitrary counterstreaming. For \(B_{\max}\le5.2\) T and \(|\Delta p|\ge480652\) Pa, the required column satisfies \(\int n\,ds>9.62\times10^{14}\,\mathrm m^{-2}\). A layer entirely below \(10^{13}\,\mathrm m^{-3}\) needs path length above 96 m. This test permits denser current carriers upstream, material windings or changed outer magnetic traction as different inputs. Existing shaped smooth-layer tests have finite force residuals. Establishing exact equilibrium and its kinetic continuation on the shaped torus with those new inputs remains open. [Existing shaped collar and its residual](shaped-wall-magnetic-layer.md)

| Criterion on the same preparation | Scope |
|---|---|
| C1, transform and current | At launch and through the finite gate both protected marked tori see the actual guide and its original rotations. Their spanning cuts are current-free in the protected core. |
| C2, thermal transport | Zero signed net kinetic flux across surfaces in the protected core and the same finite-pulse fuel floors hold. An orbit-wide bounce-drift bound or thermal omnigeneity of the full field does not follow from local isotropy. |
| C3, finite-beta ideal stability | Nonnegative frozen fixed-wall ideal energy at launch for all admissible ideal displacements. Pulse-wide stability is open, and the equilibrium required by this frozen test already fails at the gate. |
| C4, equilibrium and barriers | The measured scalar launch and harmonic field solve static balance throughout. The two barriers persist as magnetic surfaces. The measured gate fails the full-vessel static test independently of field behavior inside the transition. |
| C5, thermal performance | The declared nonradiating model meets the core and cold-edge temperatures and the stated whole-load absorbed gain. A material incident-power limit below 817 GW/m² excludes this example, and the construction supplies no prompt collector energy or net-electric result. |

The theorem `no_pulse_of_cold_incidence` applies the two cold species' launch flux directly to the operating specification in W/m². An incident-power limit of 817 GW/m² or lower excludes `FinitePulsePerformance` for this launch, including when every incident particle reflects elastically. [Pulse exclusion and flux normalization](../../PlasmaLean/Design/IsobaricCoreBurn.lean)

The C1 statements concern the two marked surfaces on the accepted family. The common launch and finite-pulse calculations leave the full five-criterion claim on a single equilibrium unresolved. [Normative stellarator contract](../formalization/00-model-contracts.md)

The [launch derivative and weak force test](shaped-wall-ignition-force-balance.md) exclude smooth static continuation for this radial ignition, even allowing a smooth launch electric drive. The [finite thermal flux estimate](shaped-wall-slow-profile-transport.md) also applies in the evolving transition.
