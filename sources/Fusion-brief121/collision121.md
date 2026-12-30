# The entropy price of spreading and returning a sheet current

## 1. A local inequality with no spectral assumption

Use the charged distributions and SI reference operator of fixed47 pp. 3–4 on the same history as joint120, including all earlier joint constraints, physical discrepancy and fixed48. Use electrons of mass $m$ and positive ions of mass $m_i\ge1800m$, charge $Z_i e$, $Z_i\ge1$. One may select such ions, in which case their charge and current with electrons need not equal those of the whole gas. Denote by $\bar v$ species means (zero if absent) and by $\Pi$ the laboratory kinetic tensors. Put
$$
 n_+=\sum_i Z_i n_i,\quad N=\max(n_e,n_+),\quad
 J=\frac{n_e}{N}\left|\sum_i Z_i n_i(\bar v_i-\bar v_e)\right|,\quad
 S=\frac{\operatorname{tr}(\Pi_e+\sum_i Z_i\Pi_i)}m .
$$
Zero conventions apply in vacuum. In neutral gas $eJ=|j|$. In general $eJ\ge (|j|-c|\rho|)_+$ for this subsystem. Indeed when $n_+\ge n_e$ subtract the convection of excess charge with the positive charge mean, and otherwise with the electron mean. This subtraction matters for a sheath.

Take dimensionless logarithms and entropy in units of $k_B$. Let $D$ be the local production density of the reference collisions alone in $\mathrm{m}^{-3}\mathrm{s}^{-1}$, including the electron–ion terms with both orders and the half factor. Let $\Gamma=30\pi(e^2/(4\pi\epsilon_0))^2$. With $G(x)=(1+x)^{3/2}(1+x/1800)^4$,
$$
 D\ \ge\ \frac{\Gamma}{150m^2}
 \frac{J^7}{S^5 G((5S/(2cJ))^2)},\qquad
 N\ge\frac{J^2}{1.001 S}.                                      \tag{1}
$$
At $J=0$ the right sides vanish. Use nonnegative densities with finite displayed moments and the entropy form on the relative spheres, including the weak square-root identity there. Infinite reference cost is permitted. A lower bound on a limit of approximation costs alone does not identify the physical production.

## 2. Remove the unknown high moments

The new step beyond drag53, spheres59 and universal61 is a local total-kinetic-energy truncation optimized on the observed current and stress, followed by Jensen's inequality for the resulting convex bound. No truncation in the actual equation, speed support, density cap, Maxwellian or fitted resistivity is required.

Use $d=v_i-v_e$, $F=f_i f_e$, $w^2=(K_i+K_e)/m$. Write $d\mu$ for $d^3p_i\,d^3p_e$. Then
$$
 |d|\le1.42 w,\qquad \sum_i Z_i\int F w^2\,d\mu\le NS,\qquad
 \sum_i Z_i\int F|d|^2\,d\mu\le1.001NS .
$$
Use mass-weighted Cauchy with $m|v|^2\le2K$ for the corresponding mass, and for the last inequality use $m_s |v_s|^2\le p_s\cdot v_s$. The pair count with weight $Z_i$ is at most $N^2$. This proves the count bound. For $J>0$ test the signed pair velocity with the unit vector along its weighted integral, of magnitude $NJ$. On $w>L=2.5S/J$ the discarded integral has magnitude at most $1.42NS/L$. The retained projection is at least $.43 NJ$.

Here are details of the angular price. Put $a,b$ equal to electron and ion total energies divided by $c$, $P=p_e+p_i$, $E=a+b$, $s=E^2-|P|^2$, $r$ as on p. 4, $H=r^2-1$, $k=m m_i c^2\sqrt H/\sqrt s$, $U=(I-PP^t/E^2)^{-1/2}$. Holding $P,E$ fixed leaves the whole sphere of directions $\omega$ for the ion momentum in the pair rest frame. Boosting gives $p_i=(s+(m_i^2-m^2)c^2)P/(2s)+kU\omega$. Hence
$$
 d\mu=A_0\,dP\,dE\,d\omega,\quad A_0=abk/\sqrt s,\qquad
 ab\,d=cEkU^{-1}\omega .
$$
The Jacobian follows by coarea or by scaling the ellipsoid. Substitution into the p. 4 kernel gives $r^2 U(I-\omega\omega^t)U/(c\gamma_i\gamma_e\sqrt H)$. The angular entropy integrand in $dP\,dE\,d\omega$ is $4 Z_i^2\kappa|\nabla_\omega\sqrt F|^2$ with $\kappa=\Gamma r^2/(cH)$, as in spheres59 §1. Coincidence has zero pair volume for densities.

$A_0 d$ is linear on the sphere and the cutoff is constant there. Integrate by parts with $-\Delta_\omega\omega=2\omega$. For the retained projection squared Cauchy gives an upper of $D$ times the sum over ions of
$$
 \int_{w\le L} F\, \frac{c^3 E^2 k^3 H}{4\Gamma r^2\sqrt s\,ab}\,d\mu .
$$
Indeed the squared angular gradient of the projected $A_0 d$ is at most $c^2 E^2 k^4/s$, the denominator is $4\kappa A_0$ and $Z_i$ cancels.

Set $M=m_i/m$, $x=w^2/c^2$. In units of $mc$, $E=M+1+x$ and $ab/(mc)^2\ge M+x$. Thus
$$
 \frac{E^2}{ab}\le\frac{(M+1)^2}{M}(1+x/1800),\quad
 r-1\le(1+1/M)x+x^2/(2M).
$$
The latter follows from $s\le E^2$. Hence $r\le(1+x)(1+x/1800)$, $H\le 2.01x(1+x)(1+x/1800)^2$, and $H/r^2\le2.01x$ by $1-(1+x)^{-2}(1+x/1800)^{-2}\le2(1+1/1800)x$. Use $s\ge(m_i+m)^2c^2$ and write $H^{5/2}/r^2=H^{3/2}(H/r^2)$. The price multiplying $F$ is at most $1.5m^2 w^5 G(x)/\Gamma$ since $2.01^{5/2}/4<1.5$. Integrate using $w^5\le L^3w^2$. This proves (1) since $.43^2/(1.5\cdot 2.5^3\cdot1.001)>1/150$.

## 3. A test on an entire history

For any finite spacetime region of measure $V$, possibly with phase probabilities or a common nonnegative weight, write $J_*,S_*,D_*,N_*$ for the integrals. Then
$$
 D_*\ge\frac{\Gamma J_*^7}{150m^2 V S_*^5 G((5 S_* /(2 c J_*))^2)},\qquad
 N_*\ge\frac{J_*^2}{1.001 S_*}.                                  \tag{2}
$$
For $y>0$, $f(y)=y^{-5/2}/\sqrt{G((5y/(2c))^2)}$ is log convex. Multiplying $(\log f)''$ by $y^2$ gives at least $5/2-(3/2+4)/8$ by $t(1-t)/(1+t)^2\le1/8$ for $t\ge0$. The square of the nonnegative convex perspective $J f(S/J)$ is convex. Jensen gives (2). A lower on $J_*$ and uppers on $S_*,V$ suffice. Simultaneous local bounds on disjoint regions may be summed. When using several weights charge their actual overlap once.

For a fixed tube $U$ and $[a,b]$, test Ampère with a smooth vector $X$ of magnitude at most one, including the spatial boundary. With $j_o$ every current outside the selected subsystem, a lower on $eJ_*$ is the positive part of
$$
 \left|\int_a^b\!\int_U X\cdot(\mu_0^{-1}\operatorname{curl}B-j_o)
 +\epsilon_0\int_a^b\!\int_U E\cdot\partial_t X
 -\epsilon_0\left[\int_U X\cdot E\right]_a^b\right|
 -c\int_a^b\!\int_U|\rho|.
$$
Include the field traces if integrating by parts. Use zero extension of a compact test or all moving terms on moving tubes. Applied before phase averaging, the absolute value may be bounded below using the averaged expression, retaining the mean absolute charge cost. For a planar jump tangentially periodic with constant test the integrated curl is the signed tangential field jump rotated by the normal, times area and time for a constant jump. On arbitrary shapes there are lateral, spatial variation and endpoint costs. This formula cannot infer current from two averaged field magnitudes.

To use (2) as an obstruction, sum the actual entropy equation. For constant phase reference densities per species and $H_f=\sum\int(f_s\log(f_s/f_{*,s})-f_s)$, use the same entropy flux at the moving faces. Then $D_*=H_f(a)-H_f(b)-\text{outward relative entropy flux}+\text{signed remaining production in the } H_f\text{ equation}$ on the selected region, including physical collision correction, other forces, reaction and transfer terms, or enclose the defects. The remaining production is obtained by testing the right side after moving all non-Lorentz terms to it with $\log(f_s/f_{*,s})$. This needs finite traces and justified renormalization. Include unselected collision pairs in the full reference cost or subtract them explicitly. Signed entropy flux can be negative. The lower has no direct conversion to electric, heater or R loss power.

## 4. Why the thin limit is expensive

On the neutral lifts of buildaudit §§1–4, any fixed surface patch of positive area where the jump is nonzero has $\int J\,dx$ bounded below on its $h$-collar as $h\downarrow0$. Test the mollified current against a compact extension of its limiting direction there. The weak limit is $n\times[B]\,dA/\mu_0$. Pressure is bounded so $S_*=O(h)$ and the spatial volume is $O(h)$. Apply (2) on a single slice. The carrier count is at least of order $h^{-1}$ and the reference entropy production rate at least of order $h^{-6}$. This holds for all neutral lifts with bounded weighted stress and the same sheet limit. For a sustained integrated current through a tube of width $h$ over time $T$ with $V,S_*=O(hT)$ and $J_*\gtrsim T$, the production is at least of order $T h^{-6}$. Even with only a global stress integral independent of $h$, the $1/V$ forces a divergence as $h\to0$. Constants depend on the fixed jump. Letting the manuscript parameter vary at the same time requires new bounds. No physical entropy budget, thermal credit or persistence of the initial current has been assumed. One initial rate alone yields no such interval.


## 5. Two full clocks on the earlier bore

Only on the two separate mobile histories of application118 §§1–2 with construction116 §§1–8, phase117 §§1–7, scratch/c117/viscosity, defect117, obstruction119 §§1–5 and obstruction120 §2 as there, use budgets $B_Q=33782\cdot6\cdot10^{19}$ and $B_R=18885\cdot10^{20}$ in counts respectively. Keep all cutoff, matching, transfer and limit hypotheses. Use the 5400 principal turns of geometry91, processing beyond 1.48 m, no later supply commands, 40 keV D–T or screened 10 keV H–D, all ordered reference collisions, reciprocal and neutron graph with CM isotropy and the neutron D–D extension through 5000 keV. Include other currents and defects when using the field test.

Select any subset of spacetime of volume at most $A d T$, $A=100$ square metres, $T$ seconds of exposure. Weight by at most one if used. Define $b_{\rm eff}=\mu_0 e J_*/(AT)$ in tesla and $P_{\rm eff}=m S_* /(A d T)$ in Pa. These normalize relative current and the weighted stress trace. Neither requires a planar layer. With $d=10$ micrometres, $b_{\rm eff}\ge0.10$ T and $P_{\rm eff}\le10^5$ Pa, inequality (3) with the final coefficient in §8 requires over $1.126\cdot10^{30}T$ units of production and $N_*>2.24\cdot10^{19}T$ elementary-charge units times seconds in the larger local charge population. Assigning even the entire budget forces $T<1.801$ microseconds on D–T and $T<1.678$ microseconds on H–D. With $d=100$ micrometres the corresponding bounds are 1.801 and 1.678 seconds. Disjoint bursts can be tested together. This excludes a combination of integrals, not a discharge.

For $T=20$ and 120 respectively, minimum effective trace in Pa at .10 T, then maximum effective jump in tesla at 100 kPa, are the following separate strict bounds.

| $d$ | D–T trace | H–D trace | D–T jump | H–D jump |
|---|---:|---:|---:|---:|
| 10 micrometres | 2565364 | 3723258 | .009851 | .007550 |
| 100 micrometres | 161863 | 234921 | .070894 | .054332 |
| 1 millimetre | 10212 | 14822 | .510213 | .391019 |

At the stated 0.10 T and 100 kPa bounds a full clock requires effective width above 149 micrometres on D–T or 203 micrometres on H–D. See scratch/c121/cost.py for rational checks of each rounded threshold after bisection. Values above either clock in cost.log are unapplied allowance/rate ratios. No budget transfers to the manuscript's windings.

## 6. Sharpness and failed alternatives

The matching launch upper for the smooth scaled bumps is buildaudit §9. A velocity cutoff based only on relative speed is not constant on the pair sphere. An alternative differential test with a tapered cutoff recovered the thin-limit exponent but in our first bound needed $J\ge32 S/c$. The whole-sphere split removes this restriction. Elastic redistribution cannot enter the R meter as heating or loss.


## 7. Remove the relativistic penalty and control concentration

Here is a stronger version of (1) and (2), sharpened in §8 for the thresholds in §5. Keep the same hypotheses and conventions, including all high momenta. One has
$$
 D\ge \frac{\Gamma J^7}{1.504 m^2 S^5},\qquad
 \|J\|_{L^{7/6}}\le(1.504 m^2 D_*/\Gamma)^{1/7} S_*^{5/7},
 \qquad D_*\ge\frac{\Gamma J_*^7}{1.504m^2 V S_*^5}.               \tag{3}
$$

First normalize the angular price in §2 by $m^2 w^5/\Gamma$. In this paragraph use $mc$ as momentum unit, so $a,b,E$ are divided by $mc$ and $s$ by $(mc)^2$. With $x=w^2/c^2>0$ the ratio is
$$
 \frac{E^2 M^3 H^{5/2}}{4 ab s^2 r^2 x^{5/2}} .
$$
Now $Mr/(ab)\le u=\min(2,1+\sqrt{2x/M})$ by the ion kinetic energy. Keep the two correlated factors together
$$
 MEr/s=\tfrac E2\left(1-\frac{1+M^2}s\right)
 \le \frac{E^2-1-M^2}{2E}\le 1+x .
$$
Hence the price ratio is bounded by $u(1+x)^2((1-r^{-2})/x)^{5/2}/4$. For $x\ge2$ this is at most $9/(2\cdot2^{5/2})<.8$ by monotonicity of $(1+x)^2/x^{5/2}$. For $x\le2$, $u\le1.05$ and $r\le(1+x)(1+x/1800)$. Consequently
$$
 (1-r^{-2})/x\le (2+x+1/900)/(1+x)^2 .
$$
The price ratio is at most $1.05(2+x+1/900)^{5/2}/[4(1+x)^3]$, decreasing from a value below $1.5$. This uniform estimate removes $G$ completely.

An intermediate improvement replaces the sharp split by a taper $(1-w/L)_+$. The discarded observation is still at most $1.42 NS/L$ and $w^5(1-w/L)_+^2\le(3/5)^3(2/5)^2 L^3 w^2$. This yields denominator 4.5. A better argument emerged from the independent audit, dispensing with the split altogether.

Return to SI. On each ion–electron sphere use $A=\int F A_0\,d\omega$, $F_2=\int |d|^2 F A_0\,d\omega$, $g=|\int d F A_0\,d\omega|$, with $d$ the relative velocity. Let $D_i$ be its contribution to entropy production per $dP\,dE$ including the ion charge factor. By the calculation above, with the test axis now chosen separately on each sphere,
$$
 (Z_i g)^2\le \frac{1.5m^2}{\Gamma} D_i A w^5,\qquad g^2\le A F_2 .
$$
Multiply the first inequality by $(Z_i g)^3$ and use $Z_i^3\le Z_i^4$ to obtain
$$
 (Z_i g)^5\le \frac{1.5m^2}{\Gamma}D_i(Z_i A w^2)^{5/2}(Z_i F_2)^{3/2}.
$$
Take fifth roots and use Hölder with exponents $5,2,10/3$ on spheres and species. The absolute signed sum $NJ$ is at most the sum of $Z_i g$. Hence
$$
 (NJ)^5\le \frac{1.5m^2}{\Gamma} D (NS)^{5/2}(1.001NS)^{3/2}.
$$
Substitute $N\ge J^2/(1.001 S)$ and $1.5(1.001)^{5/2}<1.504$. Hölder first on $J^{7/6}$ and then on $J$ gives both integral forms in (3).

In particular bounded total reference production and bounded integrated charged energy for a finite species list give uniform $L^{7/6}$ control of the relative current, since $m S\le 2 Z_{\max}$ times the charged kinetic energy density. On sets of spacetime volume $V\downarrow0$, even allowing arbitrary stress concentration with fixed total, $\int J=O(V^{1/7})$. Thus this current cannot acquire a nonzero singular measure as a spacetime limit. This is weak compactness and uniform integrability, not strong convergence or a trace estimate. Charge convection and displacement or external currents need separate controls. On a sequence of shrinking collars carrying fixed relative current with bounded stress density the $h^{-6}$ cost from §4 still applies and matches buildaudit §9.


## 8. Final coefficient by retaining the trace

Use this sharpening of (3) in §5. It arose in scratch/c121/critic.md §10. Let $t=1+x$, $M_0=1800$, $\alpha=1+1/M_0$, and $w_*^2=w^2(1+1/t)$. This is constant on each sphere. Since $r\le t+x(2+x)/(2M)$, the tangent bound for the convex reciprocal square gives
$$
 \frac{1-r^{-2}}x\le\frac{2+x}{t^2}\left(1+\frac1{Mt}\right).
$$
In the first coefficient estimate in §7 divide by $(1+1/t)^{5/2}$. The price per ordinary pair is therefore bounded by $C_0 m^2 w_*^5/\Gamma$, where
$$
 \frac{u}{4\sqrt t}(1+1/(Mt))^{5/2}\le C_0
 =\frac{\sqrt{1+2/M_0}}4\,\alpha^{5/2}
$$
by Cauchy on $(1,\sqrt x)$ and $(1,\sqrt{2/M})$. Both Lorentz factors are at most $t$. For $L=(p_e\cdot v_e+p_i\cdot v_i)/m$ use $p\cdot v=K(1+1/\gamma)$ to get $w_*^2\le L$ and $|d|^2\le\alpha L$. The sum of $Z_i F L$ pair integrals is $(n_+\operatorname{tr}\Pi_e+n_e\sum Z_i\operatorname{tr}\Pi_i)/m\le NS$. In the Hölder proof of §7 replace $w$ by $w_*$, $1.5$ by $C_0$, and $1.001$ by $\alpha$. This gives all three bounds of (3) with denominator coefficient
$$
 C_0\alpha^{5/2}=\tfrac14\sqrt{1+2/M_0}(1+1/M_0)^5<0.251
$$
in place of $1.504$. No optimality claim is needed. The table uses precisely $0.251$, the weaker count coefficient $1.001$ and directed rational enclosures of the constants.

