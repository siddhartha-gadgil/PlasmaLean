# A gate-mean incidence ceiling bounds the pressure of the two-beam collar

| Field | Value |
|---|---|
| ID | N-397 |
| Kind | Finite-gate pressure obstruction from a gross wall-energy measurement |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 prescribed harmonic guide, N-275 reactive kinetic evolution, N-379 two-beam exterior, N-380 reflected comparison, N-389 spatial variation and first-refresh count, N-392 hot-core pressure |
| Requires | The original two-beam exterior and counts, protected unit-rate reacting core, specular material, zero electric field, bounded cumulative rate and controlled spatial variation on each exterior causal region. |
| Produces | A pressure gap exceeding 78,095 Pa on the full gate mean, a strict gap on over 99.35% of its duration, and a gap exceeding 50 kPa over nearly one second. |
| Status | The kinetic comparison and particle labeling follow the cited manuscript arguments. Lean verifies the pressure accounting, averaging, monotone tail integral and operating windows. |
| Last updated | 11 December 2026 |

Suppose the gross one-way charged energy incidence on the entire wall, averaged over the declared 1.5 seconds, is at most 600 W/m². For the original two-beam preparation, this measurement alone puts the **mean gas-side exterior pressure below 481,655 Pa**. The protected reacting core exceeds 559,750 Pa on the same clock. Even if each wall thermometer is discarded, the original filled harmonic guide cannot have exact scalar force balance throughout this gate. The pressure comparison includes the energy of every charged species, including all helium. Gross incidence counts incoming kinetic energy at a specular reflection regardless of how much energy the material absorbs. [Reflected comparison and material diagnostic](shaped-wall-reacting-weak-wall-refill.md) · [Core gate mean](shaped-wall-gyrophase-density.md)

## The exterior and its pressure budget

Use the N-379 exterior plateau with initial pressure \(p_*=480652.9902\) Pa, electron count \(n_*=1.505\times10^{22}\) m⁻³, D and T counts \(n_*/2\) each and zero initial helium. Keep its original cold balls and its fast angular shells whose fuel particles lie above the reaction's incident-energy cutoff. Let \(T=1.5\) s. The positive plateau depth protects the entire causal neighborhood of the measured material and the adjacent 1–2 m gas strip as in N-389. The unit-rate core has the N-275 homogeneous history on its protected region. Use the static, tangent, harmonic magnetic field and zero electric field.

For the comparison fix the weak reference shape, its finite angular degree and the bounds \(A,K<\infty\). Take the same nonnegative scalar scattering rate for all charged species, measurable in time and spatially Lipschitz up to the material in this exterior, with \(\int_0^T\mathrm{Lip}_x(\nu_D)\,dt\le A/D\) and \(\int_0^T\sup_x\nu_D\,dt\le K\) at dilation \(D\). The local integrated-oscillation alternative of N-389 applies with the same finite exposure envelope. Choose the fast-shell momentum scale and dilation sufficiently large for the stated errors, uniformly for histories under these bounds. An individual rate profile can use its own finite envelope. For a retuned family with unbounded envelopes, a single common choice of scales does not follow from this argument. The result applies to any physical mild continuation under these hypotheses. [Spatial comparison and its quantifiers](shaped-wall-spatial-collar.md)

Freeze the rate at each N-389 patch center \(z\), set \(\Lambda_z(t)=\int_0^t\nu_D(s,z)\,ds\), and write \(F_z=1-e^{-\Lambda_z}\). Use the same patch partition throughout the gate. In the local reference the initial fast shell at time \(t\) contributes exactly \((1-F_z)U_f\) in kinetic energy and \((1-F_z)p_f\) in raw scalar pressure. Its fixed angular mean gives the same scalar moments at the wall and in the adjacent gas. This is an identity in the comparison distribution. Streaming errors of the physical shell are already included in N-389. Let \(U_c\) be all initial cold kinetic energy and \(U_r(t)\) the energy in every population outside that surviving shell. All energies here are densities in J/m³.

BGK matching conserves total charged kinetic energy. Each accepted reaction raises it by at most the alpha's maximum birth energy \(E_b=6.7\) MeV. The two parent energies subtracted at the event are nonnegative. No pair of unrefreshed parents can react under this loading. Every reaction consumes a fuel nucleus after its first refresh, hence the event count per unit volume is at most \(n_*F_z\), including at large optical depths. It follows that

\[
 U_r(t)+(1-F_z)U_f\le U_c+U_f+E_b n_*F_z.
\]

For each particle, \(K\le p\cdot v\le2K\), so \(U_c\le3p_c<1.38\) and \(U_f\le3p_f\le3p_*\). The cold-pressure input is the measured launch moment \(p_c<0.46\) Pa of N-380. The full reference pressure obeys

\[
 \begin{aligned}
 p_z(t)&\le(1-F_z)p_f+\tfrac23 U_r(t)\\
 &\le p_*+0.92+\tfrac23\big[3p_*+E_b n_*\big]F_z
 \le p_*+0.92+(1.08\times10^{10}\,\mathrm{Pa})F_z .
 \end{aligned}
\]

The coefficient before rounding is 10,771,326,699 Pa to the nearest pascal. The estimate allows repeated thermalizations, all of the ash and arbitrarily strongly scattered patches within the prescribed integrated envelope. The only shell pressure charged at launch is the pressure actually carried by the surviving distribution. [Initial shell moments](shaped-wall-reacting-weak-wall-refill.md) · [Permanent first-refresh labels](shaped-wall-spatial-collar.md)

## From a material energy measurement to a bulk pressure difference

Let \(f(t)\) be the normalized wall-area mean of \(F_z(t)\), with the reference of each assigned patch. Since the partition and area measure are fixed, \(f\ge0\) is nondecreasing. Use the uniform clock \(dt/T\). With wall-incidence error below 0.1 W/m², the original cold electron ball plus isotropic electron refresh gains imply the actual gross incidence is at least \(591.9+(7.8\times10^{11}-592)F_z\) W/m² in the N-389 comparison. This is a lower bound on total charged incidence by positivity. The temperature lower bound on the model's **matched source** follows from its energy and counts. It requires no measurement of material or plasma temperature. Thus the single gross-power ceiling gives

\[
 \frac1T\int_0^T f(s)\,ds<1.04\times10^{-11},\qquad
 (T-t)f(t)\le\int_t^T f(s)\,ds<1.56\times10^{-11}\ \mathrm{s}\quad (t<T).
\]

Let \(p_{\rm out}(t)\) be the actual gas-side scalar pressure averaged by drawing a wall point uniformly and then sampling the inward distance between 1 and 2 m uniformly. The normal-coordinate Jacobian is nonsingular, so this samples a positive-volume strip. Apply the full pressure-moment comparison there with error below 1,000 Pa. For almost every operating time,

\[
 p_{\rm out}(t)\le481654\ \mathrm{Pa}+(1.08\times10^{10}\ \mathrm{Pa})f(t).
\]

This uses a kinetic trace only for the gross incidence. It does not identify a weak boundary pressure with an equilibrium pressure. The integral bound gives \(\overline p_{\rm out}<481655\) Pa. The hot gate mean then exceeds it by **more than 78,095 Pa**. In particular a single spatially constant scalar pressure cannot fit both means over the gate. [Weak wall and interior sampling](shaped-wall-spatial-collar.md) · [Protected hot pressure](shaped-wall-gyrophase-density.md)

For time-resolved comparisons the core satisfies

\[
 p_h(t)\ge \tfrac23(5\times10^{19})(1.602176634\times10^{-16})
                 (90+19.35t+0.4t^2)\ \mathrm{Pa}.
\]

On any interval \([a,b]\subset[0,T)\), use the increasing hot polynomial at \(a\) and the exterior bound with \(f(t)\le1.56\times10^{-11}/(T-b)\). Applying this test on the three successive pieces split at 0.75 and 1.49 seconds gives \(p_h-p_{\rm out}>1\) Pa everywhere the pressure comparison holds in **[0.0097, 1.4999989] s**, over 99.35% of the gate. Splitting just at 1.49 s gives \(p_h-p_{\rm out}>50000\) Pa for almost every time in **[0.5, 1.499998] s**. In particular even a common scalar pressure fitted with 25 kPa uniform error on each of the two regions fails throughout that latter interval. These are pressure differences in pascals; a gradient or force norm requires the spatial test geometry.

For any tighter positive gas-side error, N-389 permits a fresh finite choice of momentum and dilation scales at the same fixed rate envelopes. At 1 Pa error the exterior baseline in the last display for \(p_{\rm out}\) falls to 480,655 Pa. The same three-interval test gives a positive discrepancy exceeding 0.3 Pa from **25 μs** through **1.4999989 s**. The mean-power diagnostic alone gives no pointwise ceiling at the final time. A different edge inventory, material boundary law, rate variation on the transport scale or dynamically supported magnetic pressure requires a new comparison. [Lean pressure and time-window estimates](../../PlasmaLean/Design/IntegratedIncidence.lean)
