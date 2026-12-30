# A reacting gas through the entire experiment

## 1. The secondary reaction that removes a concentration premise

There is a global renormalized construction through 20 s on D–T and through 120 s on H with D, at finite density, with no extra peak or integrated-rate premise. It permits diffusion and energy defects. The [calibrated estimates](continuation116.md) give fitted D–T power on **every plane through 10 ns** on one of these histories. The H–D pressure estimate runs through 15 ns and the nuclear loss bound covers the entire 120 s in integrated form. No operational duration follows.

Use the finite gas, moving edge into vacuum, charges, conductors, stationary marks, gravity, external winding, data variations and unforced protocol of [transit115](transit115.md) §§2–3 and [layer115](layer115.md) §§6–8. Keep every ordered reference Beliaev–Budker term on the evolving gas. Start with smooth neutral populations of D,T,e or H,D,e. The parameters can vary as in the next chapter. Include all products, fast or slow, in the equations. Allow smooth fixed rates as there. Apply the [standard](fixed47/Standard.md), [application](fixed48/Application.md) and [joint tests](joint116.md).

Include the nuclear inverse $p+T\to D+D$ on the same marks as the proton branch of D–D. Use the competing neutron branch on the **same incident pairs**. One channel has a dissipative sign, the other prevents unbounded circulation of the reciprocal pair. This changes the comparison equations. The fixed physical specification still requires all differential laws and their extensions to be checked. In particular this argument does not prove (11) of reaction115 on its original forward-only system.

## 2. The precise event graphs

Use the masses, $k_0=10^{-22}$ m$^3$/s, invariant flux, differential graphs and fit switches of [reaction97](reaction97.md) §2 with isotropic centre of momentum (CM) scattering. Write $P,L,H,N$ here for proton, alpha, helion and neutron. Use them also for rest energies in numerical keV. Write $X,R,F,I$ for cumulative counts of

$$
 \begin{array}{ll}
 D+T\to L+N,&D+D\to H+N,\\
 D+D\to P+T,&P+T\to D+D ,
 \end{array}
$$
respectively. $P$ is one species including initial hydrogen if any. Use the common interval $[.5,5000]$ keV of incident excess on both D–D graphs. On $(4900,5000]$ this is an explicit polynomial continuation of the neutron branch, **outside its fitted range**. Section 9 gives an alternative without that continuation.

In ordinary momentum volumes let $d\nu$ include the identical one-half on the $F$ graph. Use the two event measures
$$
 A\,d\nu=f_D f_D'\,d\nu,\qquad B\,d\nu=(9/4)f_P f_T\,d\nu.
$$
All four momenta on the latter measure are interchanged in role. This is unpolarized reciprocity with spin degeneracies $3,2,2$ for D,P,T. Indeed [pairs84](pairs84.md) §2 gives the inverse area multiplier $(9/8)(k_D/k_{PT})^2$ with CM momenta $k_D,k_{PT}$. No further half is taken. In particular the inverse is shut below threshold and capped on this band. This is a secondary physical channel with a specified comparison kernel. There is no imposed chemical equilibrium or charge source.

## 3. The positive scales

Use the auxiliary solutions of [boundary94](boundary94.md) §§3–4, including the kernel (3), smoothing radius $\epsilon^8$ on collision partners and reciprocal field smoothing. Keep the stationary Ohmic modification of layer115 §6. In the fixed numerical densities $F_i$ per normalized momentum volume take
$$
        w_i=\chi_0(\epsilon\gamma_i)/(1+\epsilon\gamma_i^{20} F_i)
$$
with the smooth compact cutoff of boundary93 §6. On each neutron graph multiply the measure by the two **incident** weights only. On the reciprocal graph multiply both measures by the **same** four-leg product $h$. Apply each measure unchanged in all four increments of its event. Use no cap after taking limits.

The modifications preserve nonnegativity and the fixed-scale bounds of [boundary93](boundary93.md) §§5–8. In fact all reaction legs are supported on fixed-scale compact momentum sets by energy conservation. The loss on a leg is bounded by a scale constant times its density, since the other incident population is saturated. Gains have bounded values as the weighted densities on the graph are bounded. After pushing to any one leg the measure on compact sets has bounded density, by bounded flux and the reverse CM factor. The nonnegative iteration with implicit damping therefore applies.

Counts, charge and energy obey the same laws with the inverse included. Total mobile plus stored count is constant. The support stays inside the expansion at speed $c$. Each reaction is local in position. The Maxwell constraint propagates by charge continuity. Uniform bounds on total energy follow from the earlier energy proof including every rest mass. The support proof uses neither a wall return kernel nor periodic spatial continuation.

## 4. Derivatives of a common four-leg cutoff

Here is a check of the extra regularity step at fixed scale. In the reaction pushes take a boost of the output and move the **entire marked event** by this boost as in [lifting84](lifting84.md) (2). The flux times the two input volumes and angular measure is invariant, by CM coarea and isotropy. The pushed density has the ordinary one-leg volume Jacobian. Thus differentiating an output gives an algebraic multiplier and a sum of derivatives over **all** factors, including the other outgoing leg. No derivative hits a fit switch. Spatial derivatives act by the product rule.

After any word of order $m\le8$ the terms have smooth bounded multipliers at fixed scale and products of differentiated smooth functions of the densities at their respective legs. All compact supports above can be enlarged by a fixed factor. For $m>0$ a factor differentiated $j>0$ times has an $L^{2m/j}$ bound in position and momentum by
$$
 C_\epsilon(M)\left(1+\|F\|_{H^m}^{j/m}\right)
$$
on those supports, when weighted values are at most $M$. Use ordinary interpolation and smooth composition as in boundary93 §7 on the finite range of values. Apply Hölder on the **graph**, using bounded one-leg marginals to transfer each norm. Test against a square integrable function on the selected output and use its bounded marginal too. Positions stay in a fixed bounded region. This proves a linear top-order estimate. The same marginal argument on differences gives local Lipschitz bounds at order zero. Together with the smoothed collision and field estimates this closes the fixed-scale existence argument. Constants here need not survive scale removal.

## 5. Count the net reaction and the gross traffic separately

At every point of spacetime on the approximations the rates of $F$ and $R$ satisfy
$$
                  \gamma_F\le 1.035\,\gamma_R.                     \tag{C1}
$$
Cancel identical incidence, including its cap and half. The remaining outgoing weights of $F$ are at most one. Both fits contain the same tunnelling exponential, so it suffices to divide their positive polynomials. The [directed checks](kinetic116/create.py) bound this ratio, positivity and the continuation rate through 5000. In units of $k_0$ the extended neutron branch has the same upper 2.55 and reverse marginal upper 5.10 before the half. The latter uses the boost factor below two as in reaction97. Retain the separate D–T reverse cap 2.1.

Put $J=F-I$. Counts include mobile particles and material stocks together, over the entire space. On D–T, $J$ is the proton stock. On H–D, $J$ is $X$ plus the triton stock. In particular on both starts
$$
    J\ge0,\quad X+2R+2J\le N_D(0),\quad
    I\le F\le1.035 R .                                             \tag{C2}
$$
The middle inequality is the exact D balance with the remaining D dropped. All are prefix inequalities. It would be incorrect to treat the inverse count as a new free supply or to infer a bound on the gross traffic merely from net D depletion.

A bound on the **rate density** of $I$ by that of $F$ need not hold. To pass to the true laws we next prevent concentration of the inverse events without assuming that local bound.

## 6. The uniform entropy inequality

Use the charged entropy $\mathcal H$ of boundary94 §5, with physical momentum densities in fixed units, including stationary stocks. Let $\mathcal D$ be the full ordered production. The reciprocal graph contributes, with space and time integrated,
$$
       -\int h(A-B)\log(A/B)\,d\nu -J\log(9/4).
$$
Use the nonnegative perspective limit on zero legs. The second term is nonpositive on these launches.

On the neutron graphs use [boundary95](boundary95.md) §§2–4. Write $m$ for total mobile charged count per volume and $U=Cm$ for a fixed rate scale with $C>0$. The reverse marginal against the outgoing charged density and a fictitious integrable inverse fourth power of neutron energy costs at most a constant times $m$. The remaining neutron logarithm is integrable uniformly by the neutron energy test there. Jensen on the capped incidence, including both D–D and D–T separately, gives
$$
 \mathcal H(t)+\int\mathcal D+
 \int h(A-B)\log(A/B)\,d\nu+
 \int\sum_{j=X,R}\gamma_j\log_+(\gamma_j/U)\le C_T .             \tag{C3}
$$
Integrate on each prefix in the specified finite clock. Material and gravity terms use the earlier bounds. Constants do not depend on scale.

For zero densities use the entropy primitive regularized as in boundary94 §6. At fixed scale all reaction momenta are bounded. Each direction's regularized positive log contribution is dominated by an integrable constant there, using incidence at most the regularized incoming product times its fixed multiplier. Apply reverse Fatou to their sum before removing the scale. The collision proof is unchanged. The lower bound on $\mathcal H$ uses the energy and finite support.

## 7. A convergent rate for each direction

As in boundary95, the time-plane entropy and energy bounds make $m$ uniformly integrable. Equation (C3) then gives uniform integrability of both neutron rates. By (C1) this holds for $\gamma_F$ too. On a measurable spacetime set $S$, split the inverse marks at $B=M A$, $M>1$. This gives
$$
 \int_S\gamma_I
 \le M\int_S\gamma_F+
 \frac{\int h(A-B)\log(A/B)\,d\nu}{(1-1/M)\log M}.
$$
First take $M$ large, then shrink $S$. Even a large excess of inverse over forward rate on selected marks is covered.

Use boundary94 §§9–11 and [wall94](wall94.md) §§1–7 now. Every renormalized source array there involving reactions costs at most a constant times the four gross counts. The strong charged convergence in spacetime absolute integral follows first, using the ordered production, coefficient convergence and velocity averages. At almost every spacetime point on a subsequence take strong momentum $L^1$ convergence of each density. Each **uncapped** pair product then converges in absolute integral on the event measure before push, by bounded incident kernel. For inverse incidence use the inverse coarea bound. In addition take almost everywhere convergence in the one-leg variables. The graph marginals on compact marks are absolutely continuous, so all four cutoff factors converge to one almost everywhere on the graph. Apply dominated convergence against the limiting product.

Uniform integrability in spacetime now gives convergence in integrated absolute variation for every event, **by number**. This includes signed reaction sources after pushing to every particle, because pushforward contracts variation. Neutrons and their stocks converge by the linear transport and mark proof in boundary95. No reverse event is collapsed into a negative forward source when assigning rates or heat.

## 8. Scope of the limit

Uniform convergence against compact smooth population tests on time planes follows from the same one-sided estimate of wall94 §6 with the integrated reaction counts on each short strip, now uniformly small. Total-count complementation still applies. Energy and finite support give convergence of each count. Maxwell and the conductor respond to these charges. The renormalized kinetic equations have the full comparison operators, with possible nonnegative diffusion defects as in wall94 (1). The energy inequality may be strict. Neither momentum nor a gross power ledger without defects follows.

Here is one useful qualification of the loss. The two neutron graphs have finite integrated birth energy by boundary95 (2) and lower semicontinuity. On them the charged kinetic increment equals $Q-K_N$ in common energy units. The positive part therefore converges in integrated absolute variation by number convergence and the finite cap $Q$. Only the negative part can have missing energy from a high-boost concentration. On **both** directions of the reciprocal graph the change in total charged kinetic energy is exactly the signed mass defect, independent of boost. Positive and negative totals there converge separately without an energy tail premise.

These conclusions apply to the full comparison gas on each clock. Time-plane fitted release may be defined by nonnegative integration. Finiteness of the rates holds almost everywhere. Continuous finite meter readings, absence of harmful concentrations, singular diffusion or current, and quantitative stability on physically admissible control branches remain unsettled.

## 9. An alternative to extending the D–D fit

Restore the original D–D neutron endpoint 4900. Keep the reciprocal graph. Include the further secondary reaction $P+T\to H+N$ with isotropic CM law. Take a bounded area with compact invariant support **above** threshold and bounded below by a positive constant on the entire inverse support. This is possible kinematically since the lowest total CM energy on the latter is $2D+.5>H+N$. The cross section needs separate evidence. Use the same two incident weights as on every neutron branch.

Denote its count by $Y$. The gross inverse rate density now satisfies $\gamma_I\le C\gamma_Y$ by the common $P,T$ pair, the two extra weights bounded by one and the bounded area ratio including the reverse momentum factor. On D–T, $J$ equals the proton stock plus $Y$. On H–D it equals the T stock plus $X+Y$. Thus $Y\le J$, and the D balance still bounds $X+2R+2J$. This bounds $I$ and hence $F=J+I$ on all prefixes. Apply (C3) including $Y$ with its finite reverse cap. First infer uniform integrability of $\gamma_I$, then exchange $A,B$ in §7 to get it for $\gamma_F$. The same existence and convergence conclusions follow.

This gives a separate comparison. The quantitative calibrations below use the extension of §2, without $Y$. An extrapolation, inclusion of secondary channels and omission of competing channels each require their own physical uncertainty account. No selection between the two mathematical comparisons can be used to narrow that account.
