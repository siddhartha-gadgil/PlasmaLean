# The early fuel count bounds the energy available to steer the remaining ions

| Field | Value |
| --- | --- |
| ID | N-273 |
| Kind | Closed passive first-flight and whole-cycle operating exclusion |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-258, N-264, N-265, N-268, N-271, N-272 |
| Produces | A bound on the physical Maxwell energy on every prefix, a 0.35 nm exclusion independent of the tritium-decay rate and a 0.36 nm extension with a first-flight tritium-decay rate |
| Status | Lean checks the cut-face pairing, first-law and population counting reductions, time supremum, numerical bounds and rejection of the actual net-electric pulse goal. The transport, material and energy-system identifications are stated below. |
| Last updated | 10 December 2026 |

**A passive, initially flux-matched N-220 device with reference minor length at most 0.35 nm fails every positive net-electric target under the N-272 fuel-retention and interrupt assumptions.** This removes the previously specified 100 keV electromagnetic inventory cap. Before deflection is estimated, the number of primary events already bounds the nuclear energy that can have reached the electromagnetic fields. At 0.2 nm, more than **99.335%** of the initial tritons reach material by 37 fs and at least **98.839%** of all initial tritons become permanently unavailable. The all-duration net electricity deficit exceeds **51.29 keV per initial pair** even with full beta heat. A separate measured bound on beta decay during the first flight extends the exclusion to 0.36 nm. [Full-Maxwell first-flight estimate](shaped-wall-maxwell-fuel-exclusion.md) · [Flux-matched energy identity](shaped-wall-maxwell-first-contact.md)

The 0.2 nm case still fails if the permanent first-hit capture guarantee is lowered to **99%**. Its pulse deficit then exceeds **3.4 keV per pair** under the same passive energy and conversion bounds.

## Field energy on every prefix

Use the original high-repeat shape \(0<\epsilon\le2^{-41}\), \(R=N\ell\), \(N\ge2^{45}\), and the N-272 nominal 15 keV initially neutral, equal-fuel D–T–electron load. Each initial fuel species has \(N_0>0\) particles and density bounded by \(5\times10^{19}\,\mathrm m^{-3}\). Take the actual conducting vessel, fixed toroidal cut flux, \(E(0)=0\), \(B(0)=H\), where \(H\) is its tangent harmonic guide and \(\|H\|_\infty\le5.2\) T. The initial kinetic stock \(U_0\) obeys \(90\le U_0<94\) keV per initial pair. The rest-frame classical transport must preserve the initial phase-volume density up to each first interruption or contact, as in N-268. The end-of-cycle electricity accounting pays for this hot load. [Launch and stopping law](shaped-wall-maxwell-fuel-exclusion.md) · [Relativistic startup bounds](shaped-wall-coupled-collisional-burn.md)

Put \(x=\ell/(0.2\,\mathrm{nm})\). For a triton of thermal scale \(s=\sqrt{\Theta/m}\) the first-flight deadline is \(\tau=128\ell/s<37x\) fs. For **each** time \(t\le\min(\tau,T_{\rm pulse})\), let \(d(t)\) be the fraction of original tritons whose first trajectory-changing event preceded their first hit, and \(h(t)\) the disjoint fraction whose first event was a material contact. Count a fusion on virgin flight as an interruption. A first-interrupt conditional intensity at most \(10^9\,\mathrm s^{-1}\) yields \(d(t)\le10^9t\). Require at least 99.5% of each first-hitting cohort to become permanently unavailable for fusion, counting material fusion, recycling and reinjection consistently. Denote retained fraction by \(r(t)\), and all primary events per original pair by \(b(t)\). Then

\[
 b(t)\le d(t)+h(t)-r(t)\le d(t)+0.005.
\]

A triton which fuses either interrupted its initial flight or came from a first contact without permanent retention. This bound does not use any estimate of \(h(t)\), electromagnetic force, or wall heat. On all prefixes through 92.5 fs it gives \(b(t)\le0.0050925\), even for arbitrarily effective magnetic deflection. A deterministic kinetic model interprets these as population counts. For random finite samples conditional intensities bound expectations. A random, self-consistent field requires a suitable joint expectation/occupation argument or verified pathwise prefix counts before applying the deterministic field reduction.

Let \(e(t)\) be the actual interior electric plus nonharmonic magnetic energy in keV per initial pair, using the SI integral in N-268. Let \(w(t)\) be cumulative **additional energy made available** on this prefix, in the same units, including net field work, initially charged wall or circuit reserves, material reactions and externally supplied particles or heat where present. The passive case assumes no positive net such supply on each prefix. Energy already transferred from the paid stock to the wall may return if the signed boundary account charges it only once. Merely restoring external storage at the end of the cycle leaves open the possibility that it powered the transient. The first-flight theorem requires the prefix account as well as the complete-cycle account.

The fixed cut flux and magnetic tangency give \(\int H\cdot(B-H)=0\) by integration on the cut torus. Thus the guide's magnetic energy cancels exactly from the first law. The other kinetic, photon, daughter and escaped energy accounts can be retained as nonnegative terms or dropped from the upper bound. Define \(d_\beta(t)\) to be the number of decays of **original tritons** per initial pair. An original triton can fuse or beta decay only once, hence \(b(t)+d_\beta(t)\le1\). Per primary the D–T mass defect is below 17,590 keV and its neutron's later beta mass defect below 783 keV. Grant all of both, including neutrino energy. The original tritium decay mass defect is below 18.7 keV. These are mass-difference increments. Fuel and daughter kinetic energy cannot be charged again as a second release. With no other energy-producing reactions,

\[
\begin{aligned}
 e(t)&\le94+18373\,b(t)+18.7\,d_\beta(t)+w(t)\\
     &\le112.7+18354.3\,[0.005+d(t)]+w(t). \tag{1}
\end{aligned}
\]

Even the looser allowance \(94+18400(0.0050925)+18.7=206.402\) bounds every passive prefix and therefore its supremum by **less than 207 keV per initial pair**. No continuity assumption about when the largest field occurs is needed. The conserved-flux guide is the initial minimum-energy magnetic field in its flux class. Any initial electric or excess magnetic inventory or positive wall-to-plasma work beyond the prepared system must be added to (1). [Nuclear energetics and closed-cycle comparisons](shaped-wall-magnet-cycle-budget.md) · [Open-system field and particle accounting](shaped-wall-finite-pulse-virial.md)

## Apply the first-flight estimate after bounding its energy input

If the pulse runs to \(\tau\), set \(U=\sup_{0\le t\le\tau} e(t)\). The N-272 transport result gives

\[
 .0124(.996768-h(\tau)-d(\tau))\le2.038\times10^{-7} U x^2,
 \qquad b(T)+.995 h(\tau)\le1\quad(T\ge\tau).
\]

The first inequality allows an unrestricted peak electric field and magnetic perturbation. The second counts permanently removed nuclei at most once against the initial paid stock, with no refueling. On shorter pulses the early bound above directly controls \(b(T)\); no assumed continuation after shutdown is needed. For \(x\le1.7\), even the simple \(U<207\) satisfies \(Ux^2<625\), so the earlier N-272 complete-cycle rejection applies. Using mutual exclusivity in (1) gives the following sharper figures. Contact fractions apply to histories reaching \(\tau\); the burn and export columns apply to every horizon.

| Maximum reference minor length | First-flight \(U\) ceiling (keV/pair) | Minimum first-contact fraction | Maximum all-time primary events/pair | Net electricity per original pair below |
| --- | ---: | ---: | ---: | ---: |
| 0.20 nm | 205.151 | 0.99335 | 0.011608 | −51.29 keV |
| 0.34 nm | 205.626 | 0.98693 | 0.017997 | −4.39 keV |
| 0.35 nm | 205.660 | 0.98635 | 0.01858014 | −0.109 keV |
| 0.36 nm, with early beta clock | 187.10 | 0.98673 | 0.018196 | −2.59 keV |

At 0.35 nm, \(d(t)\le0.00006475\), (1) gives \(U\le205.659940925\), and \(Ux^2<629.834\). Use the disjoint nuclear accounting again on the **whole** cycle. With initial hot stock paid at grid-to-hot efficiency at most 50%, net recovered heat-to-electric efficiency at most 40%, nonnegative recovered heat, and any auxiliary draws included in signed cycle electricity, the net per original pair \(S\) satisfies

\[
 S\le.4(U_0+18373 b+18.7 d_\beta)-2U_0
 \le 7341.72 b-136.52 . \tag{2}
\]

Using \(b<0.01858014\) gives \(S<-0.109\) keV-equivalent. Granting full nuclear energy throughout is conservative. An omitted channel such as breeding or additional reactant feed must enter the event and energy balances. With full-vessel loading at \(R=7\) km, \(N=2^{45}\), the original example has 273,000–274,000 nominal initial pairs and lies in the 0.20 nm row. The integer-inventory exclusion is inactive there. The proof addresses this operating contract, with specified material retention and finite first-interrupt hazard; specular reflection or an unconstrained population of processed fuel need their own analysis. [N-272 volume and inventory example](shaped-wall-maxwell-fuel-exclusion.md) · [N-267 reflecting alternative](shaped-wall-compact-fuel-gain.md)

## A beta-rate measurement is needed only during the first flight for the last row

Assume the cumulative original-tritium beta-decay fraction through each early prefix is at most \(10^{-8}t\) with physical time in seconds, including tritons which have reached the material. Through 92.5 fs this is below \(10^{-21}\). For context Unterweger and colleagues' activity comparison for a tritiated-water standard over 38 years yielded a half-life of \(4504\pm9\) days, corresponding to a central decay rate about \(1.78\times10^{-9}\,\mathrm{s}^{-1}\). The proposed rate bound concerns the actual gas, material and inventory on the device. A neutral-water measurement alone cannot certify it for a different environment, nor does it bound the realized sample count pathwise. [Unterweger et al., primary measurement, 2000](https://pubmed.ncbi.nlm.nih.gov/10724401/)

Retain the first line of (1) and use \(x\le1.8\), \(d\le0.0000666\). This gives \(U\le94+18373(0.0050666)+18.7\times10^{-21}<187.1\). The flight cost and stock comparisons then yield \(b<0.018196\). Even the looser full-cycle account \(S\le7360b-144+7.48\), granting every original tritium decay separately at the final horizon, gives \(S<-2.59\) keV-equivalent. Both inputs can be debited separately. An extra \(w_*\) keV per pair available on each early prefix adds at most \(w_*x^2\) to the steering energy parameter. Any purchased work or heat and unrecovered storage draw also belongs in the complete cycle. Size thresholds here are sufficient ranges for these inequalities.

The Lean result `no_passive_net_goal` composes the actual early supremum, long/short horizon event bound, signed whole-cycle heat account and positive joule normalization to negate `Contract.PulseGoal.Met` on a positive net-electric goal. `prefix_burn`, `disjoint_field`, `timed_field`, `prefix_sup`, `passive_sup`, `passive_207`, `decay_clock`, `timed_sup`, `stock_at_horizon`, `compact_stock` and `clocked_stock` give the intermediate tests. [Lean source](../../PlasmaLean/Design/PassiveMaxwellBurn.lean)

## How the material return changes the bound

Let \(a\) be the guaranteed permanently retained fraction of first arrivals, \(d\) an upper bound on the fraction of initial tritons interrupted before first contact during the short flight window, and \(c\) the initial test-cohort fraction. Let \(b_0\) denote the largest burn fraction through that window. The first events alone imply \(b_0\le1-a+d\) for every prefix, independently of the deflecting field. This statement permits correlations of launch energy, first arrival and material response. For an initial triton measure of total mass one, the early-burn set is covered by interrupted nuclei and first arrivals outside the retained set. At every later time the burn set lies in the complement of the permanently retained set. `first_arrival_inventory` proves both inequalities for these sets.

Suppose the excess field energy is at most \(W+Q b_0\), where \(W\) counts startup and any separately permitted energy, and \(Q\) is the maximum credit per primary reaction. If each unit of field energy can account for at most \(k\) of the original inventory missing first contact, the eventual burn fraction obeys

\[
 b\le\max\left\{1-a+d,\ 1-a\left[c-d-k\{W+Q(1-a+d)\}\right]\right\}.
\]

The first alternative covers a pulse closed before the last flight. The second uses the permanent removal of at least \(a\) times the actual first-contact population. Initial energy is counted once when limiting the early field and once in the separate whole-cycle comparison. These are two upper bounds on the same history and their right sides are never added.

At \(\ell\le0.2\) nm take \(a=0.99\), \(d=0.000037\), \(c=0.996768\), \(k=2.038\times10^{-7}/0.0124\), \(W=94+18.7\) and \(Q=18400\), using keV per original D–T pair for field energy. The first-flight excess energy is below 298 keV per pair. The formal comparison gives \(b<0.01809\) and a net electrical **deficit exceeding 3.4 keV per pair**, even if every original triton receives its entire beta-decay credit. This weakens the required capture guarantee from 99.5% to 99% over the smaller size range. The finite-rate interruption model and the assumed material retention are still needed. [Captured and interrupted population measures and feedback bound](../../PlasmaLean/Design/PassiveMaxwellBurn.lean)

The compiled `magnetic_excess_from_cut` uses Green’s identity on the cut vessel, equality of cut flux and a constant potential jump across paired faces. The paired boundary integral equals the jump times the perturbation flux. The resulting zero pairing removes the harmonic energy from the passive first law. Identifying the physical field and traces with Green’s identity on the actual smooth torus is the analytic boundary step. [Harmonic minimization and the physical torus](../reasoning/2026-12-09-chern-hodge-complex/hodge.md)
