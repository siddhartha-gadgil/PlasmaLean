# How magnetic-well transitions enter a finite-pulse loss budget

| Field | Value |
|---|---|
| ID | N-319 |
| Kind | Literature assessment, finite-time confinement criterion and constructive optimization |
| Addresses | G-2, G-8, Q-22, Q-38, Q-39 |
| Depends on | N-217 for partial omnigeneity, N-220 for the magnetic wells of the shaped vessel, N-221 for marked actions and finite-pulse species budgets |
| Status | The action increments, optimized two-junction bound, construction from path costs, finite-trajectory bound and measure estimate are checked in Lean. Input action ranges, transition counts, transport discrepancies and birth measures require a physical orbit model. |
| Last updated | 11 December 2026 |

A trapped particle may have a nonzero bounce-averaged radial velocity and still stay inside a prescribed control surface for an entire burn. One sufficient test compares the range of its action at birth with the range at first contact. When it can switch wells, a fixed additive offset for each well can reduce the discrepancy charged at every switch. The test below gives an optimal choice of these offsets for a finite table of measured jumps. It places no zero-drift condition on individual labels. [Lean proofs](../../PlasmaLean/Theory/Kinetic/ActionSwitchTransport.lean) · [Finite-pulse criteria and supporting literature](../reasoning/2026-12-10-finite-thermal-transport/README.md)

## Which quantity survives a change of well?

Work in a stationary bounce-averaged model at given mass, charge \(q\ne0\), total energy \(E\) and moment \(\mu\). On a continued regular trapped branch write \(J_w(\psi,\alpha)\) for the bounce action and \(\tau_w=\partial_EJ_w>0\). With \(\mathbf B=\nabla\psi\times\nabla\alpha\), the two Hamilton equations read \(q\tau_w\dot\psi=\partial_\alpha J_w\) and \(q\tau_w\dot\alpha=-\partial_\psi J_w\). Their product rule gives \(dJ_w/dt=0\) on a regular segment. With additive equation residuals \(e_r,e_\alpha\) on these right sides, the rate is \((J_\psi e_r+J_\alpha e_\alpha)/(q\tau_w)\). Explicit time, energy and moment dependence contribute their own chain-rule terms. A stochastic process with large variations calls for an estimate of its stopped increments or a measured exceptional cohort. [d’Herbemont, Parra, Calvo and Velasco, §§4, 7 and Appendix E](https://arxiv.org/html/2202.01318)

At a compound well the limiting action is the sum of its component actions. For example, \(J_C=J_A+J_B\) allows an \(A\to C\) jump of \(J_B\). If the same labeled pair meets elsewhere, this jump can have a different value. The finite-orbit-width kinetic equations include transition probabilities and boundary layers. Guiding-centre simulations of energetic alphas have also found losses involving both changes of class and appreciable action variation within a class. The birth spectrum and averaging errors for alphas and for thermal reactants differ. [Velasco et al., piecewise omnigeneity](https://arxiv.org/abs/2405.07634) · [d’Herbemont et al., §§7.1.1–7.1.3](https://arxiv.org/html/2202.01318#S7) · [Paul et al., energetic-particle loss mechanisms](https://arxiv.org/abs/2208.02351)

## A finite itinerary and its best constant offsets

Choose a real number \(h_w\) once for each branch. It can depend on fixed species and invariants. Use the same values at birth, every junction and the boundary. Write \(K=J_w-h_w\). A regular segment lasting \(\Delta t_i\) with \(|\dot J_w|\le L_i\) contributes \(L_i\Delta t_i\). A subsequent switch \(u\to v\) with actual action jump \(j_i\) contributes \(|j_i-(h_v-h_u)|\). Telescoping and the triangle inequality give the prefix bound
\[
  |K(t)-K(0)|\le\sum_i L_i\Delta t_i+\sum_{u\to v}|j_i-(h_v-h_u)|.
\]
The final segment may end at an arbitrary stopping time. If \(g\) is a lower bound for the absolute difference of the corrected birth action and **every reachable value on the absorbing surface**, a prefix with right side less than \(g\) cannot reach that surface. The argument allows turning radial velocity, large tangential precession and exact zeros of the precession as long as the branch model and its error controls apply. Any unclassified resonance or loss of the bounce approximation enters the uncovered cohort.

For a finite transition table the smallest uniform charge \(\rho\) per switch has an elementary construction. Give a directed measured edge \(u\to v\) its action jump \(j\). Add the formal reverse inequality with value \(-j\), irrespective of whether the reverse physical transition occurs. The two constraints \(|j-(h_v-h_u)|\le\rho\) become upper bounds for differences of offsets. Give the forward and reverse arcs respective lengths \(j+\rho\) and \(-j+\rho\). Feasibility is equivalent to
\[
       \left|\sum_{e\in C} j_e\right|\le \rho\,|C|
       \qquad\text{on every cycle of the augmented graph}.
\]
For necessity sum around the cycle. For sufficiency add a source with zero-length arcs to all vertices. With no negative cycle, removing cycles produces a simple path of no greater length, so the costs of paths from this source to each vertex have finite lower bounds in a finite graph. Take \(h_v\) to be the shortest path cost to \(v\). Extending paths by one arc verifies both inequalities. It suffices to check simple cycles, so the optimal \(\rho\) is the largest absolute cycle mean, or zero if there are no edges. An interval of measured jumps is imposed by its two endpoints. A single junction with a large repeatable jump can cost zero in this test when offsets cancel it. Two junctions for the same ordered pair with jumps \(a,b\) cost at least \(|a-b|/2\) each in the minimax sense. Their midpoint achieves that common bound. A nonzero cycle sum diagnoses failure of an exact additive offset. It supplies no loss event by itself.

Minimizing \(\rho\) alone need not maximize the entrance-to-boundary gap. For a design search, form both quantities on the *same* corrected action and compare \(g-\sum_i L_i\Delta t_i-\rho n_{\rm switches}\) before combining candidates. Branch labels, reachable faces and switch counts must be compatible. If offsets vary with time or momentum along a path, their changes must also be charged.

## A solvable well with radial drift

At fixed energy and moment, a one-dimensional mirror profile
\(B(\psi,\alpha,l)=b_0-b_1\psi+b_2\cos(m\alpha)+\beta l^2\), \(\beta>0\), has the physical action
\[
  J=\pi\sqrt{2m_s/(\mu\beta)}
       [E-q\Phi-\mu(b_0-b_1\psi+b_2\cos(m\alpha))].
\]
Here \(m_s\) is the particle mass, \(\Phi\) is constant, and the bracket stays strictly positive throughout the chosen band. This follows by the semicircle integral between the two simple mirrors. On that band write \(J=J_0+k\psi+A\cos(m\alpha)\), choosing \(k>0\). A trajectory with \(|\Delta J|\le D\) has \(|\Delta\psi|\le(2|A|+D)/k\). In the exact reduced model \(D=0\). For \(mA\ne0\) the radial drift is nonzero at regular labels and can reach magnitude \(m|A|/(|q|\tau)\). When the band and observation time contain a half-period of the cosine along the orbit, initial phase can attain the radial width \(2|A|/k\). This is an auxiliary mirror model. Realizing its arclength profile on magnetic surfaces in a Euclidean device is a separate constraint.

## What this supplies for a thermal operating point

For each species, use its actual birth number measure or an energy-weighted measure \(\nu\). If \(C\) is the covered population, then
\[
   \nu(\text{first hit by }T)\le\nu(C^c)
        +\nu\{x\in C:\ g(x)\le\text{budget through }T\}.
\]
The budget must cover all admissible prefixes up to the first hit. For energy carried at impact use weights that bound the actual crossing energy, including any heating after birth. First-hit inventories convert directly to particle removal at a single absorbing boundary, with sources counted for each birth. Signed flux on an internal surface involves returns. Repeated material incidence after recycling also needs a separate ledger. Profile floors, reaction depletion, turbulence, ambipolar electric field and plant output enter the project's operational contract independently. [Finite-pulse history and common-equilibrium contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean) · [Stopped-trajectory and uncovered-cohort estimates](../../PlasmaLean/Theory/Kinetic/CollisionalBarrier.lean)

For the N-220 shaped wall the near-minimum comparison of two action values on a single regular well already excludes exact omnigeneity on a regular surface through that minimum. The two measured values alone give neither the gap to a physical boundary nor bounds on the sequence of accessible wells. The resulting particle and heat loss fractions over the prescribed burn remain unquantified by this test. In particular the known 3% fuel consumption in a different smooth preparation cannot be substituted for a loss fraction on the static pressure sheet. [N-220 Morse-well comparison](../reasoning/2026-12-09-shaped-wall/morse-action-obstruction.md) · [N-314 finite reacting pulse](shaped-wall-marked-pressure-scaling.md)
