# First material contact and net-electric failure from an integral Maxwell budget

| Field | Value |
| --- | --- |
| ID | N-272 |
| Kind | Finite-time characteristic estimate and all-duration closed-fuel exclusion |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-264, N-265, N-267, N-268 for the high-repeat shape, electromagnetic energy and closed-pulse ledger, N-271 for the independent inventory check |
| Produces | A first-contact count, inverse electromagnetic steering cost and rejection of the positive net-electric pulse goal at three minor scales |
| Status | The characteristic, Gaussian and hitting-measure reductions below are manuscript arguments. Lean checks the Gaussian tails, impulse cost, stock comparisons and pulse-goal rejection. |
| Last updated | 10 December 2026 |

On the high-repeat N-220 wall with reference minor length **at most 0.2 nm**, more than **99.51% of each 15 keV fuel species hits material or experiences a flight-interrupting event within 37 fs** if electric and excess magnetic energy stay below 100 keV per initial D–T pair. With a first-interrupt hazard at most \(10^9\,\mathrm{s}^{-1}\) and permanent sequestration of at least 99.5% of each first-arriving cohort, less than **0.9888%** of the initial fuel can ever fuse. Every positive net-electric target fails at the stated cycle efficiencies. The deficit survives even crediting all initially loaded tritium's beta-decay heat. This result extends to 0.5 nm with a smaller margin. It allows local peaks in both the electric field and the magnetic perturbation. [N-268 first-flight energy comparison](shaped-wall-maxwell-first-contact.md) · [Contract definition](../../PlasmaLean/Theory/Contract/PulseGain.lean)

## The smaller tube changes the stopping argument

Fix \(0<\epsilon\le2^{-41}\). The Euclidean vessel lies within transverse distance \(a\le1.00034\ell\) of its central circle, with \(R=N\ell\), \(N\ge2^{45}\). Prepare equal D and T densities \(n(x)\le n_0=5\times10^{19}\,\mathrm m^{-3}\) with total \(N_0=\int n>0\) of each species and initially \(2n(x)\) electrons. At every occupied point take a centered 15 keV isotropic Maxwell–Jüttner fuel distribution. The grid calculation additionally charges the full hot start, including electrons. Set \(\Theta=15j\) joules with \(j=1.602176634\times10^{-16}\) J/keV. The true harmonic guide \(H\) at the fixed toroidal cut flux has \(\|H\|_\infty\le5.2\) T. Through the relevant first-flight interval use the total **electric and excess magnetic** inventory in keV per loaded pair,

\[
 U=\sup_t {\epsilon_0\over2N_0 j}\int_D\big(|E|^2+c^2|B-H|^2\big)\,dx\le100.
\]

At fixed flux and tangent magnetic boundary the harmonic guide is orthogonal to \(B-H\), so its stored energy cancels in this difference. Net sources, material returns, released nuclear energy or accessible magnetic energy that can raise this inventory must enter this short-time premise. Only the guide has a pointwise strength input. [N-265 certified radius](shaped-wall-electrostatic-sheath.md) · [N-268 flux and conservation hypotheses](shaped-wall-maxwell-first-contact.md)

For either fuel let \(s=\sqrt{\Theta/m}\), \(y=p/(ms)\), \(\alpha=\Theta/(mc^2)<8.1\times10^{-6}\). Let \(y_\perp\) be transverse to the **initial** toroidal direction. Select \(|y|\le5\), \(|y_\perp|\ge0.08\). The Gaussian radial comparison of N-268 gives a Jüttner-to-Gaussian normalization ratio \(Z\le1+15\alpha/8+15\alpha^2/16<1.000016\). The unnormalized Jüttner density dominates the Gaussian pointwise. In Gaussian units the transverse pass probability is \(e^{-0.0032}\ge0.9968\), and radial integration by parts bounds the probability above five by \(\sqrt{2/\pi}(5+1/5)e^{-12.5}<0.000016\). Subtraction and division by \(Z\) give an actual cohort fraction \(C>0.996768\). The initial transverse speed exceeds \(0.08s/\sqrt{1+25\alpha}>0.07999s\). [Jüttner normalization and phase density](shaped-wall-maxwell-first-contact.md) · [CODATA ion masses and electromagnetic constants, Tables XXXII–XXXIII](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=44)

Write \(x=\ell/(2\times10^{-10}\,\mathrm m)\) and use \(0<x\le2.5\). Set \(L=128\ell\), \(\tau=L/s<37x\) fs using \(s>692000\) m/s. Stop each tagged characteristic at first material contact, first interruption, momentum displacement \(0.25ms\) from launch, or the deadline. Active tags then have \(|p|\le5.25ms\). Hamiltonian transport to stopping preserves phase volume, also for a surviving subpopulation with nonnegative killing. Its spatial density is at most

\[
 n_0{4\pi(5.25)^3\over3(2\pi)^{3/2}}<38.6n_0,
 \qquad 1+|v|^2/c^2\le1+(5.25)^2\alpha<1.001.
\]

The established N-268 bound \(24.3(5.25/4.5)^3=38.5875\) also suffices. Set \(G=B-H\), normalize time by \(u=t/\tau\) and let \(I=(|q|\tau/(ms))^2\int_0^1\mathbf1_{\rm active}|E+v\times G|^2du\), zero off the cohort. Fubini's theorem with the stopped density, the SI electromagnetic energy and \(ms^2/|q|=15000\) V gives a mean over the **entire original species**,

\[
 \mathbb E I\le 1.001(38.6)(L/15000)^2(2n_0j/\epsilon_0)U
 \le 2.038\times10^{-7} U x^2.
\]

This estimate uses a volume-preserving characteristic representation before first contact or genuinely path-changing interruption. Merely knowing a weak bulk solution or labeling an infinite-activity diffusion by a finite jump hazard does not provide it.

The guide's normalized impulse is \(g\le5.25|q|\tau\|H\|_\infty/m<0.00005x\le0.000125\). If the momentum-stopping threshold is reached, \(\sqrt I\ge0.25-g\). If an uninterrupted tag instead remains in the vessel until time \(\tau\), its transverse displacement along its initial transverse direction is at most \(2a\) plus the toroidal curvature correction. The path length is at most \(5.25L\). Dividing by \(L\), the upper bound is

\[
 W\le {2(1.00034)\over128}+{128(5.25)^2\over2[N-1.00034-128(5.25)]}<0.015631.
\]

In Cartesian coordinates, the deviation from initial straight motion divided by \(L\) is at most \(g/2+\sqrt{I/3}\) by the \(1/m\)-Lipschitz velocity map and weighted Cauchy–Schwarz with squared weight integral \(\int_0^1(1-u)^2du=1/3\). Both alternatives cost at least \(0.0124\) since \(3(0.07999-0.015631-0.000125/2)^2>0.0124\). For each initial species let \(h,d\) be disjoint fractions reaching its first wall contact before interruption, or experiencing its first interruption before material contact, by the deadline. Tracking these physical endpoints after an artificial momentum stop can only improve the union bound. For any permitted field and launch,

\[
 0.0124(0.996768-h-d)\le 2.038\times10^{-7}Ux^2. \tag{1}
\]

At \(x\le1\), holding \(h+d\le0.99\) requires **more than 411 keV per pair** in the electric and excess magnetic fields. This is an inverse inventory bound, independent of whether that inventory can later be recovered. At \(U=100\) the same fixed cohort works at twice and two-and-a-half times the requested minor length. No optimization over flight lengths, cohorts or cost thresholds enters.

## What can ever burn?

Let the first interruption before first contact, for each at-risk birth, have conditional intensity at most \(10^9\) s⁻¹, including reactions and everything that invalidates the unaltered Lorentz flight. Integrating the at-risk intensity gives \(d\le10^9\tau<0.000037x\) without independence from the fields, speed or eventual impact. In a probabilistic particle model these are population-law or expectation bounds. A realized finite sample needs its actual interruption/retention counts or separate confidence guarantees. Require at least 99.5% of each actual first-hitting cohort to remain permanently unavailable for fusion. Wall recycling, pumping followed by re-injection, reacceleration or fusion inside the material fall outside that retention hypothesis.

For any horizon past the deadline let \(b=Y/N_0\) count all primary D–T events using that original stock. A retained triton can contribute to zero primary events and any other original triton to at most one, so \(b+0.995h\le1\). A horizon ending **before** the flight deadline needs no continuation past shutdown. Every early burn either interrupts a virgin trajectory or consumes an ion which first hit material and remained available. Thus \(b\le d_{\rm early}+0.005h_{\rm early}\le0.0000925+0.005\) throughout the widest range. The conditional retention assumption applies to every first-arriving cohort encountered in the closed cycle. This argument also allows the first-flight field estimate to be imposed only until the earlier of the deadline or pulse end.

| Maximum \(\ell\) | Ion flight deadline | \(h+d\) exceeds | \(h\) exceeds with hazard | All-horizon upper bound for \(b\) |
| --- | ---: | ---: | ---: | ---: |
| 0.2 nm | 37 fs | 0.99512 | 0.99508 | 0.009888 |
| 0.4 nm | 74 fs | 0.99019 | 0.99011 | 0.014831 |
| 0.5 nm | 92.5 fs | 0.98649 | 0.98640 | 0.018529 |

The contact columns apply on a history running through the deadline. Only the burn column extends to shorter horizons. At the minimum repeat count the three length caps correspond to major radii about 7.04, 14.07 and 17.59 km. Smaller major radii also qualify at larger repeat counts. At \(\epsilon=2^{-41}\), \(N=2^{45}\), \(R=7000\) m, the actual radial graph is between \(0.99966\ell\) and \(1.00034\ell\). Comparing with the two enclosed-volume torus formulas \(2\pi^2Ra^2\) gives **between 273,000 and 274,000 nominal initial pairs** at full density. Thus the N-271 zero-integer-inventory argument does not decide this example. This volume comparison asserts neither a discrete Vlasov realization nor a certified KAM threshold at that explicit amplitude. [N-271 finite-inventory test](shaped-wall-quantum-launch.md)

## Close the whole-cycle energy account

Take a closed initially paid load. Let the startup thermal energy be \(U_0\ge90\) keV per original pair, the grid-to-hot efficiency at most 50% and thermal-to-electric conversion at most 40%. Grant full recovery of the initial heat, at most 18,400 keV nuclear heat per primary including neutron decay, and **another 18.7 keV per original triton even if all decay**. This last grant overcounts already burned tritium and the energy carried off by neutrinos. No independent fuel or blanket multiplication or net credit from discharging other stores is included. Restore stores or charge their unrecovered cost to the same complete cycle. For signed electric export per original pair \(S\) in keV-equivalent,

\[
 S\le0.4(U_0+18400b+18.7)-2U_0\le7360b-144+7.48.
\]

Without the extra tritium-decay credit, the 0.2 nm and 0.5 nm results give \(S<-71.22\) and \(S<-7.62\) respectively. With full decay credit, the respective bounds are **\(S<-63.74\)** and **\(S<-0.14\)**. At 0.4 nm the upper bound with decay credit is below −27.36. Multiplying by \(N_0j>0\) keeps net export negative in joules and rejects every positive `Contract.PulseGoal.netElectric` target, for either maintenance status. Independent nuclear reactions, external hot fuel or a different boundary law require their own energy and particle accounts. Ideal specular return provides a limiting example in which (1) still holds and the stipulated sequestration fails. [Closed-cycle energy ledger](shaped-wall-magnet-cycle-budget.md) · [Positive specular witness](shaped-wall-compact-fuel-gain.md)

The earlier N-267 larger-minor-scale test uses separately prescribed pointwise fields. Under its own conditional free-flight and retention assumptions \(b\le1-0.995(0.9973)e^{-0.011}\). The bound \(e^{-0.011}\ge(1-0.011/64)^{64}>0.989059\) gives \(7360b-144+7.48<-0.0405\) keV-equivalent per initial pair. Thus even the earlier branch can grant complete unused-tritium beta heat without claiming collection twice. Its field, survival and geometry inputs differ from (1). [N-267 first-contact count](shaped-wall-compact-fuel-gain.md)

Lean checks `gaussian_bounds`, `launch_cohort`, `ion_constants`, `transverse_width`, `missed_flight_price`, `mean_cost`, `contact_account`, `nominal_contact`, `early_fusions`, `later_fusions`, `no_net_goal`, `inventory_example` and `earlier_cap_cycle`. N-268 supplies the formal occupation and weighted impulse lemmas. The connection to physical trajectories, the measured retention and the two complete-cycle energy laws remain explicit hypotheses. [Lean source](../../PlasmaLean/Design/MaxwellFuelExclusion.lean)

[Passive self-field and early-burn closure](shaped-wall-passive-maxwell-burn.md) derives the available steering energy from the same closed pulse and bounds the effect of lower permanent capture.
