# Applying the fixed specification

**Audit supplement · 27 December 2026 · Physical standard 1.0**

This supplement resolves implementation ambiguities in the 15-page standard. It leaves its equations, thresholds, equipment, comparison class and disturbances intact. Read pages 1–15 together with A1–A5. Use the corrected screen in the attached release. The original checker is retained for reproduction only.

## A1 · Which histories count

A design is chosen before the physical realization. Register the fabrication, possible initial states and preparation, data and uncertainty sets, commands, sensors, routes, clock, protection and the test interval. Register the allowed combinations by physical compatibility **independently of success**. Bad performance, actuator saturation, loss of detachment, excessive load or a failed continuation estimate cannot be grounds to remove a disturbance.

- Prove coverage separately for the normal case and every mandatory stress, including each applicable single gyrotron loss at any time, simultaneous normal errors and each possible missed scheduled pellet when used. A saturated arrangement can lose input. It cannot assume the missing power is made up by an uninstalled unit. With only one operating unit the single loss can remove all heating. The single-loss performance obligation still applies.
- Check all joint combinations that the physical hardware and causal law can encounter. Rule out an allegedly impossible combination by independent evidence. A nonempty master list alone does not prove coverage. Keep the identities of uncertainty parameters fixed through time and across the equations. Keep the actual command causal in each realization.
- For a robust design proof establish existence through the full interval for every required realization. Prove uniqueness in the admitted class or bound all admissible branches including continuation, switching times and possible failures. An argument about all surviving solutions would omit loss of continuation. The evidence for a realized discharge must identify the actual common history. A safe abort cannot fill a gap.

**Reference for R.** Use independent preceding discharges, including comparable short peaks. Record the reference search date and evidence cutoff and refresh the review before the claim. Never include the candidate discharge or any reprocessing of that discharge as its own predecessor. A new shot is a new comparison. A phase average, a mix of reported maxima, or a record converted with an incompatible thermal sample cannot establish the reference. Bound unresolved comparisons conservatively. Retain $2\max(1.53\times10^{21},\Pi_{\rm best})$ in keV s per cubic metre. No finding of this audit settles the best comparable short peak.

# Count each transfer once

## A2 · Microscopic events and the common clock

The phase convention applies to the actual pulse at the stated time. Compute work from the correlated product $j_p\cdot E$ before averaging and splitting signs. Remove species bulk motion before combining thermal populations. Keep the full charged inventory, including particles excluded from the central thermal moment.

Use an average that commutes with the stock derivative or correct the observation to that convention, bounding the correction. For time-dependent observation weights $w_i$, the derivative of $\sum_i w_i W_i$ contains $\sum_i\dot w_i W_i$. For instance, weighting constant 1 and 2 MJ stocks by $t$ and $1-t$ as the normalized time runs from zero to one in a second produces an apparent decline of 1 MW. No physical transfer occurred. Never put a change of observation weights into a source or debit. Where recovery of the physical derivative is uncertain, propagate the error and withhold the claim unless the inequalities hold over it.

**Reaction multiplicity.** In the page 4 flux use ordered incident pair density, excluding self-pairs. Sum once per unordered species pair and physical outcome channel. The displayed factor $1/(1+\delta_{ab})$ then counts D–T once and halves the ordered D–D pairs once. No second symmetry factor is applied to data already normalized for indistinguishable outgoing particles. Credit only the mass defect appropriate to actual D–T events. Resolve product kinematics and nonthermal components. Use isotope balances with their stoichiometric sources and sinks. “Nuclei” on page 12 calls for nuclear accounting, not invariance of the total number of nuclei. Conserve nucleon number across reactions. Include escaping neutrinos and recoil in energy and momentum.

**Q ports.** Before optimization identify physical independent supplies, their clocks, ground-state energy references and measurement surfaces by the installed plant. Carry launch tags through transmission, reflection, storage, conversion, return and removal. “Uncharged” on page 6 means not previously debited. Use disjoint energy paths. Prior externally supplied energy first crossing the specified surface during scoring is charged then. Material already on the plasma side at the start belongs in the declared stock, subject to the standard's separate rule for subsequent external work. A reflected wave does not cancel a launch.

Compute coherent cross terms at common ports. If several assignments remain admissible, enclose the greatest gross external input over joint assignments conserving the full energy and momentum. Never choose a decomposition because it gives better gain.

**R only.** Compute the positive and negative parts of transfers on the same clock. Individual parts may vanish. Require total $P_{\rm loss}>0$.

# Hardware and interval corrections

## A3 · Physical boundaries

Apply 100 kW to each complete high heat flux target element. Integrate over the entire physical element including all of its tiles. Apply local screens independently on each surface zone. Count all heat entering its budget including internal deposition where applicable, with separate local and volumetric thermal response. Predeclare the physical surfaces, channels, gauges, temperature and pressure references and the as-built connections. The pressure drop is across the flanges of the individual cooling circuit, including its serial components. Neither subdividing the mesh nor renaming a component can increase a budget. The interpretation follows Boscary et al., cited on p. 15, Table 2 and following text.

The normal 30 V source screen and 1 K current-sharing margin apply to normal operation. Check emergency discharge voltages and insulation separately under actual coupling. The protected quench hot spot remains capped at 130 K. Include the actual 48- and 72-turn trims. Five nominal field periods do not authorize exact symmetry of the complete plant. A frozen coil diagnostic uses the full closed through-current path with a verified projection and its error. Preserve the same nonzero lifted sign for the required realizations and times. Retain physical charging and displacement currents in Maxwell's equations.

Clock response is end to end. Determine which components are already included in any cited total such as the compact radiation response near 25 ms. Include the adverse sample phase, transport and processing once. The historic response gives no installed guarantee. Require protection for coupled failures including those initiated in other circuits. Apply normal performance to the single-unit outage and fault protection under the broader fault set on p. 11.

## Fit of the central tube

For R, let $a$ be the upper core radius, $h$ the upper half-height and $m$ the upper mean axis radius. For actual mean $r>0$, page 7 implies $d<r$, $d\le a-r$ and $d\le h$ by averaging the radial requirements and using the cylinder height. Therefore
$$
 \frac{V_c}{2\pi^2}\le
 \max_{0\le r\le\min(a,m)} r\,\min(r,a-r,h)^2.
$$
Before the decreasing branch the objective is $r\min(r,h)^2$. After the switch it is $r(a-r)^2$ with $r\ge a/2$. The maximum is attained at $\min(m,a-\min(a/2,h))$. The screen uses a strict rational upper for $\pi$ to reject only impossible fits. The actual three-dimensional tube and the hardware still have to fit, with clearance.

# Energy and the active checker

## A4 · Couple all restrictions before propagating a cell

The original screen tested the pressure lower bound against the inventory ceiling, then propagated energy using only the submitted inventory floor. This could produce incompatible endpoints. On each closed time cell use both bounds in joules,
$$
 W\in [A,B],\qquad A=\max\{W_{\min},3j_{\rm keV}V_c b_{c,\min}/2\},\qquad B=W_{\max}.
$$
Write $S,D,H$ for the submitted intervals for $P_{\rm src},\dot W,P_{\rm loss}$ in watts. Intersect $D$ with $S-H$ to obtain $[d_-,d_+]$. Intersect the carried starting enclosure with $[A,B]$ to get $[l,u]$. For duration $\Delta t$ in seconds carry forward
$$
 [A,B]\cap[l+d_-\Delta t,\ u+d_+\Delta t].
$$
For positive $b_{c,\min}$ the pressure floor is strict since $p\cdot v<2K$ wherever $K>0$. Carry open lower endpoints, including equality with any propagated strict floor. An empty intersection contradicts the submitted assumptions. At a shared endpoint use the pairwise intersections $S_*,D_*,H_*$ of adjacent closed-cell boxes. Require all three nonempty and $H_*\cap(S_*-D_*)$ nonempty. At a real switch the submitted endpoint enclosures must cover both limiting traces. No power jump is averaged away. The independent loss and derivative tests must each establish the inequalities or there must be a separately audited proof with sharper correlated bounds.

**Counterexample.** Assume $b_c\ge9.18\times10^{21}$, $W\in[1.000,1.120]$ MJ, exact source 2.999 MW and exact loss 3 MW. The apparent R margin at the provisional threshold is nonnegative, but the pressure requires at least 1.103098612509 MJ throughout. A 1 kW decline for 120 s leaves at most 1.000 MJ. This synthetic record is inconsistent regardless of the controller.

**Use the corrected screen.** Run the supplied screen and tests in the fixed48 folder. It requires a consistent sign, a single case label and linked evidence files with matching digests. It checks selected necessary conditions and conservative interval margins. A file digest establishes identity only. It cannot certify the data, a disturbance set, a continuous solution, a thermal interpretation, a threshold review or a physical machine. No verified discharge or universal exclusion is asserted. Calibration and continuation remain open evidence obligations.

# Limiting slopes and winding width

## A5 · Test both sides of a switch

Passing the forward inventory test on page A4 still allows impossible turning points. Compute closed outer bounds $X_i=[l_i,u_i]$ at the nodes of the full interval. Start with the adjacent inventory intersections. For each cell $i$ of duration $h_i$, use its projected derivative $[a_i,b_i]=D_i\cap(S_i-H_i)$. Intersect forward with $X_i+h_i[a_i,b_i]$ at node $i+1$, then backward with $X_{i+1}-h_i[a_i,b_i]$ at node $i$. Every feasible trajectory survives both sweeps. Keep the separate strict test on A4.

The cell mean derivative lies in
$$
 [a_i,b_i]\ \cap\
 \left[\frac{l_{i+1}-u_i}{h_i},\frac{u_{i+1}-l_i}{h_i}\right].
$$
If forced to an extreme $a_i$ or $b_i$, the derivative must equal that extreme almost everywhere on the cell. Both limits from within that cell are then fixed. If a node must lie at the lower cell boundary, its departing slope must be nonnegative or its arriving slope nonpositive, as applicable. Reverse those signs at the upper boundary. Apply both tests for a constant stock.

Intersect each one-sided constraint with the common projection $D_*\cap(S_*-H_*)$ from A4. Each trace must be possible. Different left and right traces are allowed. Do not constrain an unsaturated pointwise derivative to equal a cell average.

**Example.** With $W\in[2,2.12]$ MJ for 120 s and $\dot W\in[1,2]$ kW, the only possible derivative is 1 kW almost everywhere. Even if both source and loss boxes overlap at 60 s, a forced common difference of 2 kW there is impossible as a limiting trace. These tests use continuous inventory and the stipulated limiting traces. They give no dynamic stability guarantee.

## Winding cross sections

The diagonal of each bare rectangular jacket stack must fit inside the bounding cylinder's diagonal. Width supplies another independent test. Every section plane contains a horizontal direction. The chord through the stack centre in that direction is at least as long as the shorter side. A tall enclosure only 10 mm across therefore fails even for a tilted stack. Insulation, all other turns, casing, clearances, supports, errors and motion remain in the full engineering test.
