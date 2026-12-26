# Finite pressure production required outside the protected core

| Field | Value |
| --- | --- |
| ID | N-427 |
| Kind | Finite-interval scalar-pressure source and interface-flux test |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-275 kinetic balance, N-387 specular whole-gas pressure moment, N-404 core source and nuclear energy bound, N-411 early and late windows, N-414 protected core cut, N-415 cold fuel bound, N-425 closed kinetic wall realization |
| Requires | Physical charged-particle phase density, a fixed stationary material, the actual source and incoming traces, and the project's raw scalar pressure. Exact C4 on the connected prescribed harmonic guide makes that pressure spatially uniform. Subtracting the protected cut without a flux term requires the actual nominal radial core up to the cut. |
| Produces | A required exterior pressure production on every subinterval, a 79,667.5 Pa lower bound on the pressure-fit error of a collisionless exterior, and bounds on rates, active volume and fuel yield that could supply the difference. |
| Status | The local moment law and the physical protected-core identifications are manuscript reductions to the kinetic equation. Lean verifies specular flow invariance from physical measure and radius preservation, ledger subtraction, finite-window errors, log-dose integration and reaction prices. |
| Last updated | 11 December 2026 |

The N-425 closed collisionless construction realizes the measured wall pressure \(h(t)\) on the finite burn. Its spatial mean pressure is constant, so it **cannot** realize the same rising pressure throughout the vessel. Keeping the nominal reacting core does not repair this deficiency: its own production pays for its own volume. Between the initial and terminal pressure windows a closed exterior must supply **more than \(159335\,V_o\) Pa·m³ of scalar-pressure production**, where \(V_o\) is its physical volume in m³. The constraint is on the actual exterior integral. Its production can be localized. [Closed material history](shaped-wall-kinetic-annular-extension.md) · [Whole-gas pressure moment](shaped-wall-global-ignition-balance.md)

## Subtract the protected core, including all boundary terms

For each massive charged species let \(w_s=\boldsymbol p\cdot\boldsymbol v_s/3\), \(p=\sum_s\int w_s f_s\,d^3p\), and \(\boldsymbol F=\sum_s\int w_s\boldsymbol v_s f_s\,d^3p\). Test the kinetic equation by \(w_s\). The magnetic part vanishes since \(w_s\) is radial. With a common BGK rate \(\nu\) and matched lab scalar pressure \(P_M\) this gives
\[
 \partial_t p+\operatorname{div}\boldsymbol F
   =\nu(P_M-p)+R_w+\boldsymbol E\cdot\boldsymbol J_w+S_w,\qquad
 \boldsymbol J_w=\sum_s q_s\int\nabla_{\boldsymbol p} w_s\,f_s\,d^3p .
\]
Here \(R_w\) includes the actual charged daughter and both removed parents at each reaction; \(S_w\) includes other specified kinetics, external loading or sinks. The electric term involves the derivative of \(w_s\), and generally differs from ordinary kinetic-energy work \(\boldsymbol E\cdot\boldsymbol j\). A stationary elastic specular wall contributes zero signed \(\boldsymbol F\)-flux because incident and reflected momenta have equal \(w_s\) and opposite normal velocity, even when gross incident power is large. Equivalently a closed collisionless magnetic billiard transports each radial moment by a measure- and radius-preserving flow. Neither argument uses flatness or isotropy of the wall spectrum. [Specular kinetic integration](shaped-wall-kinetic-trace-ignition.md) · [Checked flow identity](../../PlasmaLean/Design/ExteriorPressureProduction.lean)

Use actual Euclidean \(d^3x\) in the curved vessel \(\Omega\). Write \(V=|\Omega|\), \(V_c=|C|\) for a *fixed* cut within the protected nominal radial core, and \(V_o=V-V_c>0\). On such a cut all components of \(\boldsymbol F\) vanish by parity of the actual core distribution. The same holds for the signed kinetic-energy flux. No assumption on tractions or particle densities elsewhere gives this parity automatically. On any times \(a<b\), the core pressure source therefore integrates to \(V_c[h(b)-h(a)]\). On the prescribed curl-free harmonic guide the exact scalar static force equation is \(\nabla p=0\) in the connected gas. The protected core fixes its value \(h(t)\). Spatial uniformity at just the two tested endpoints also suffices for the subtraction. The full volume change is \(V[h(b)-h(a)]\), hence
\[
 \int_a^b\!\int_{\Omega\setminus C}
 [\nu(P_M-p)+R_w+\boldsymbol E\cdot\boldsymbol J_w+S_w]\,d^3x\,dt
 + I_\partial
 = V_o[h(b)-h(a)] .                                      \tag{1}
\]
Here \(I_\partial\) is any **net inward** pressure-moment flux through the boundary of the exterior; it is zero for the stated protected cut and the closed stationary specular material. An artificial inner boundary requires its own flux. An injected trace at such a cut can supply the balance. On a moving cut with boundary velocity \(\boldsymbol u_\partial\), Reynolds transport replaces the outward flux by \((\boldsymbol F-p\boldsymbol u_\partial)\cdot n\), and the two exterior endpoint volumes must be used separately. A moving cutoff inside a thermal plateau does not preserve its volume by definition. [Protected physical cut and energy accounting](shaped-wall-exterior-burn-budget.md)

N-404 gives \(h'(t)>12000\) Pa/s throughout the 1.5 s pulse. For every nontrivial subinterval, the signed left side of (1) exceeds \(12000(b-a)V_o\) Pa·m³. More sharply, any time in the initial 4 µs has \(h(a)<480665\) Pa and any time in the final 4 µs has \(h(b)>640000\) Pa. The exterior production per unit volume must exceed \(159335\) Pa between every such pair of times. With \(E=0\), no collision or reaction production, and both genuine boundaries closed to this moment, no choice of phase-space preload or angular wall law can meet (1). In particular the standalone N-425 gas has constant whole-vessel mean pressure. A collisionless exterior surrounding the protected nominal core similarly has constant exterior mean pressure. If that constant approximates both window means to absolute tolerance \(e\), then \(2e>159335\) Pa. If the initial pressure is exactly uniform and matched, the late mean deficit exceeds the full \(159335\) Pa. This is a finite-interval conclusion; the ignition calculation in N-387 compared first and second derivatives, and N-414 separately prices charged energy for the gain contract. [Core slope](shaped-wall-full-buffer-tracking.md) · [Nominal endpoint windows](shaped-wall-pressure-driven-refill.md)

## How much local BGK or nuclear production can supply

At each point the massive-particle inequalities \(1.5p\le U\le3p\) hold in the lab, even for angularly concentrated or drifting gas. The matched target has the same lab kinetic energy and satisfies \(1.5P_M\le U\). In a fuel-free, purely magnetic exterior with only BGK and the protected cut, (1) on every interval gives, almost everywhere in time,
\[
 h'(t)\le h(t)\,\overline{\nu}(t),\qquad
 \int_a^b\overline{\nu}(t)\,dt\ge\log[h(b)/h(a)]>0.286
\]
for the indicated window pair. The bar is a physical exterior volume mean; no spatial regularity or common rate across different gas points is needed. Thus a rate at most \(1\,{\rm s^{-1}}\) active on at most 19% of the full exterior time-volume cannot supply this rise (\(0.19(1.5)=0.285\)). An independent upper bound on other signed pressure production divided by \(V_o h(t)\) may be subtracted inside the time integral. The bound does not require that electrons alone provide the matched pressure.

For a finer test put \(k=(\Gamma-1)/(\Gamma+1)\), and let \(p_F\) be the *actual* part of the local scalar pressure carried at \(\gamma>\Gamma\). Since \(K/w=3\gamma/(1+\gamma)\),
\[
         P_M-h\ \le\ k h+(1-k)p_F .
\]
The volume-time integral of \(\nu[k+(1-k)p_F/h]\) per unit exterior volume must therefore exceed 0.286 if BGK is the sole source. A measured gas supported in \(\gamma\le1.0062\) would require mean dose greater than **92.5** by this test. In fact if that low-energy condition holds already throughout the exterior at startup and charged energy is conserved there, \(U_0\le1.5(1+k)h(0)\) and the later pressure \(h\le2\bar U_0/3\) cannot reach the terminal value at any rate. An ultra-relativistic pressure reservoir changes this latter premise. [Local thermal inequalities](shaped-wall-variable-target-refill.md) · [Finite-energy pressure deficit](shaped-wall-buffer-energy-defect.md)

For any exterior with BGK as its only source and zero kinetic-energy input, \(\bar U(t)=\bar U_0\) even if the phase densities in that exterior are spatially nonuniform. If \(\nu(t,x)\le N(t)\), nonnegativity of \(2U/3-h\) gives \(h'\le N(t)(2\bar U_0/3-h)\). Set \(H=2\bar U_0/3\le2h(0)\). A finite integrated \(N\) cannot reach \(H\) from below. If \(H>h(b)\), the gate further requires \(\int_0^b N(t)\,dt\ge\log[(H-h(0))/(H-h(b))]>0.402\), using \(h(0)=480652.9902\) Pa and the terminal window. This is a bound on the spatial upper rate, distinct from the bound on its physical mean.

For the adopted conditional isotropic D–T daughter law, N-404 bounds the *mean net* charged kinetic energy per accepted event by 3562 keV. Put \(D=K-\tfrac32w=\tfrac12K(1-1/\gamma)\). Each accepted parent has \(K\le200\) keV and \(mc^2\ge1.8\times10^6\) keV, whence the two parent defects together are below \(0.023\) keV. The alpha defect is nonnegative. The expected net pressure-moment contribution is thus below \((2/3)(3562+0.023)<2375\) keV per actual birth. If exterior reactions alone provide (1), more than **\(4.18\times10^{17}\) births per m³ of exterior volume** are required on this gate. By comparison the protected, homogeneous cold-fuel class of N-415 has fewer than \(4.35\times10^{10}\) births/m³, worth less than **0.0166 Pa** of this pressure rise locally. That yield estimate applies only on domains where the N-415 kinetic hypotheses hold. This comparison leaves the actual BGK, flux and applied-force contributions visible in (1). [Conditional nuclear kinematics](shaped-wall-full-buffer-tracking.md) · [Cold-fuel yield](shaped-wall-cold-fuel-yield.md)
