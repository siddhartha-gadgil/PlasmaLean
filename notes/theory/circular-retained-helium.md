# Retaining every helium ion through an autonomous ten-second burn

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-469` |
| Title | Retaining every helium ion through an autonomous ten-second burn |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-462](circular-isobaric-burn.md) for the microscopic channel, product law and fuel depletion. [N-465](circular-buffered-core.md) through [N-468](circular-spatial-performance.md) for the specified electrostatic transport model. |
| Dependency requirement | Nominal masses, original angular and two-state transfer laws, calorimetric preparation, a specified local heat sink and a safe plant |
| Produces | An autonomous reacting pulse with neither sustaining input nor ash exhaust nor direct fast extraction, together with a minimum cooling requirement |
| Difficulty | Research. Conditional Gaussian averages, selective depletion, conversion of stored alpha energy and a bound on every prefix |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [Signed panel integral](../../PlasmaLean/Design/CircularMovingGraphBurnBoschEvent.lean), [supporting exponentials](../../PlasmaLean/Design/CircularMovingGraphBurnHazardComparison.lean) and [effective decay from conditional second moments](../../PlasmaLean/Design/CircularMovingGraphBurnHazardLaunch.lean). [Gaussian contraction](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationAccepted.lean), [daughter spread](../../PlasmaLean/Design/CircularMovingGraphBurnSpreadNominal.lean) and [the nominal alpha budget](../../PlasmaLean/Design/CircularMovingGraphBurnCorrelationNominal.lean) now discharge the launch estimates, given depletion and the fast equation. The [retained cell](../../PlasmaLean/Design/CircularMovingGraphBurnRetainPulse.lean), [electron mixture](../../PlasmaLean/Design/CircularMovingGraphBurnRetainElectron.lean), [required cooling](../../PlasmaLean/Design/CircularMovingGraphBurnRetainCooling.lean) and [two layers on the same winding](../../PlasmaLean/Design/CircularMovingGraphBurnRetainJoint.lean) are also checked. The spatial proof remains informal. |
| Audit evidence | Independent proof at a slower transfer rate prompted this refinement at the original rate. [Rational checks](../../scripts/circular/check_burn.py) include the signed panel estimate and the scalar inequalities. |
| Last updated | 2026-12-27 |

## Purpose

[N-462](circular-isobaric-burn.md) removes helium ash, co-exhausts electrons, extracts a part of the fast energy and precomputes two cooling schedules. Can we dispense with all four choices? The finite pulse lets part of the last fast generation stay in flight. Accounting for it gives enough margin to deposit the full transferred energy and to keep the helium. It also exposes a large unavoidable cooling demand.

## 1. Statement and law

**Theorem.** Keep the accepted D–T reaction, compact launches at 15 keV, two-body products, free–free closure and nominal masses of N-462. Use its density range $n=N n_*$, $0.9\le N\le1$, $n_*=10^{20}\,{\rm m}^{-3}$. With the law below there is a radial homogeneous solution on $[0,10]$ in seconds, at exact charged pressure $30J_0 n$, where $J_0$ is one keV in joules. Each fuel temperature exceeds 11.4 keV, electron temperature exceeds 10.30 keV and the slow thermal inventory exceeds 38.95 keV per initial electron. With 50 keV absorbed preparation per electron and no subsequent auxiliary input, release divided by absorbed energy exceeds **16.34**. All transferred alpha energy enters the thermal populations. Its integral on every prefix is bounded by 3500 keV times the number of reactions on that prefix.

The stipulated **total cooling exceeds 159.65 keV per initial electron** in ten seconds. This is an energy removal law with no engineering realization supplied. The absorbed gain omits any electrical cost of operating that sink. The proof does not validate extrapolation of this law to a power plant.

Work per initial electron in the homogeneous calculation. Write $b'=R$ for event count and rate, $L_f$ for incident kinetic power, $Y$ for fast birth power, $f,a$ for fast and slow helium counts and $W_F$ for fast energy. Keep the original transfer clock $4\,{\rm s}^{-1}$ and put
$$
 J=4f,\quad P_{\rm tr}=4W_F,\quad
 f'=R-J,\quad a'=J,\quad W_F'=Y-P_{\rm tr}.
$$
All product inventories and $b$ start at zero. The fast birth window and its homogeneous loss keep the transfer multiplier equal to one. The fuel counts are each $1/2-b$, the electron count is one and $a+f=b$. Charge is conserved, the charged count is $2-b$ and the slow-ash energy is $22.5a$. Set all auxiliary heating, exhaust and direct fast extraction to zero. Deposit $D=P_{\rm tr}-22.5J$ into the electrons and $22.5J$ into slow helium.

The autonomous control uses only local reaction and radiation measurements. In the global units of [N-465, §2](circular-buffered-core.md) take
$$
 P=Y-L_f,\qquad C=(P-B)s(P-B),
 \tag{R1}
$$
where $B$ is the original free–free loss and $s$ is smooth, between zero and one, zero on $(-\infty,0]$ and one on $[1,\infty)$. The switch takes the numerical value in keV per $n_*$ per second. Powers per initial electron in a cell are multiplied by $N$ before switching. Use the electron law (P3) with $X=H=0$, heating $D$ and cooling $B+C$, then the common activation once. For arbitrary spatial states use $J=4\int\chi f_F$, $P_{\rm tr}=4\int\chi K_F f_F$ before activation, with precisely the same fast window $\chi$ in both. Thus $D\ge0$ even off the reference trajectory. Off the plateaus gross radiation can exceed $P$. There is no cancellation of that excess by artificial heating.

We will check that $B+C=P$ on the reference. Hence the required mean electron energy there is
$$
 u(t)=22.5+\int_0^t L_f(s)\,ds-W_F(t)-22.5a(t).
 \tag{R2}
$$
It starts at 22.5 and satisfies $u'=D-B-C$. As in N-462 the positive three-profile mixture realizes this moment equation. Pressure constancy is then an identity. The delicate inequality is the upper bound on cumulative deposition. Even the *mean* charged birth energy exceeds 3500 keV, so an argument assigning at most 3500 to each birth would be invalid.

## 2. A Gaussian estimate for the incident pair

Let $k_0(E)$ be the relative kernel including its gate, before the individual incident windows, and $k$ the actual two-velocity accepted law. Write $m_0$ for the full Gaussian average of $k_0$ and $m$ for the two cut launch probabilities applied to $k$. Let $\vartheta\in[15,15.01]$ be the common temperature parameter of those launches before truncation. By N-462, $2.54\le m<2.71$, $\mathbb E_0 k_0^2<27$ and $k_0\le16.9$. The extra cutoffs affect only two tails of probability less than $10^{-5}$ each. Since the launch normalizations increase the surviving integral,
$$
 m_0\le m+0.00034 .
$$

The new signed bound is
$$
 \mathbb E_0[k_0(E)(E-48.5)]\le-0.7 .
 \tag{R3}
$$
On $[a,b]$ let $\ell,u$ bound the product of the relative kernel with the gamma density, below and above. The contribution is at most
$(b-a)\{u(b-48.5)_++\ell\min(b-48.5,0)\}$. In particular we need lower bounds on the negative side. [The kernel proof](../../PlasmaLean/Design/CircularMovingGraphBurnBoschEvent.lean) uses the 1312 panels of N-462, keeping the positive and negative totals as separate nonnegative integers. Independent upper sums at 16 and 32 panels per keV are $-0.7023591838$ and $-0.9392531903$ respectively.

Here is a useful Gaussian contraction argument. For independent isotropic standard normal vectors $X,Y$ in dimension three put
$$
 C_h(\rho)=\mathbb E[h(X)h(\rho X+\sqrt{1-\rho^2}Y)] .
$$
Two conditionally independent copies of the second argument given $X$ have correlation $\rho^2$. Cauchy–Schwarz gives $C_h(\rho)^2\le C_h(1)C_h(\rho^2)$. If $C_h(\rho)=O(\rho^j)$ at zero, iteration gives
$$
 |C_h(\rho)|\le C_h(1)\rho^j,\qquad 0\le\rho\le1 .
$$
Indeed if the variance factor $C_h(1)$ is positive, divide by it and take $2^n$-th roots of the bound at $\rho^{2^n}$. The zero-norm case is immediate.

Project $k_0(\vartheta |X|^2/2)$ onto constants and $|X|^2-3$, with remainder $h$. Every polynomial of degree at most three is orthogonal to $h$. Odd terms vanish by parity, and rotation invariance makes the quadratic moment a multiple of the identity with zero trace. The fourth differential of $h$ is bounded because the gate is smooth, the kernel is supported in a compact positive band and the subtracted polynomial has degree two. Taylor expansion of the second factor about $\sqrt{1-\rho^2}Y$ in the direction $\rho X$ now gives $C_h(\rho)=O(\rho^4)$. Integrate first over $X$. The first four terms vanish and the absolute remainder is bounded by a constant times $\rho^4|h(X)||X|^4$. Equivalently one may normalize the Gaussian with variance $1/2$ and use energy $\vartheta|X|^2$.

The quadratic component has conditional multiplier $\rho^2$ by direct substitution. Its squared norm is
$$
 V_2=\frac{(\mathbb E_0[k_0(E)(E-3\vartheta/2)])^2}{3\vartheta^2/2}
 \le\frac{(26m_0)^2}{337.5}.
$$
Indeed the event-weighted mean of $E$ lies between 8 and 48.5 by (R3). Cross terms with the remainder vanish by the same conditional multiplier.

Let $k_D,k_T$ be the conditional means of $k$ given each incident velocity under the actual independent launches. Put $a_0=m_T/(m_T+m_D)$. In standardized Gaussian coordinates the relative vector is $\sqrt{a_0}X-\sqrt{1-a_0}Y$. Hence in the full Gaussians the two squared conditional norms are the correlations at $a_0$ and $1-a_0$. To bound the actual norms expand each as a nonnegative triple integral and discard all incident and launch cutoffs, paying at most $(1-10^{-5})^{-3}<1.000031$ for normalizations. With the [nominal masses](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean), $0.599<a_0<0.601$. The sums of second and fourth powers are at most $0.522$ and $0.16$. Consequently
$$
 \mathbb E k_D^2+\mathbb E k_T^2
 \le 1.000031\big(2m_0^2+0.16(27-m_0^2)+0.362(26m_0)^2/337.5\big).
 \tag{R4}
$$

## 3. Depletion and the energy spread

Use the launch event probability $\mu$ obtained by weighting the two cut probabilities by $k/m$. Let $z_t$ be the product of their two survivor fractions at a given pair. In N-462 units $q=0.01N$, $R(0)=qm/4$ and $R(t)=R(0)\mathbb E_\mu z_t$. Each individual loss rate decreases pointwise by depletion of the opposite species. Thus $\log z_t$ is convex with initial derivative $-q(k_D+k_T)/2$. Write $g_0$ for the mean magnitude of that derivative under $\mu$. By (R4),
$$
 g_0=\frac q{2m}\big(\mathbb E k_D^2+\mathbb E k_T^2\big)\le0.043 .
$$
Replace $m_0$ by $m+0.00034$ and maximize the resulting convex linear-plus-reciprocal expression over $[2.54,2.71]$. The endpoint upper bounds are below $0.04110$ and $0.04274$. In particular
$$
 \mathbb E_\mu\log z_t\ge-0.043t,\quad
 R(t)\ge0.005715e^{-0.043t},\quad z_{pt}\le z_t^p\quad(0\le p\le1).
 \tag{R5}
$$
Jensen gives the middle bound. [The Lean proof](../../PlasmaLean/Design/CircularMovingGraphBurnHazardLaunch.lean) starts with the bound on the conditional norms and uses supporting exponentials.

For $M=m_D+m_T$, $M'=m_\alpha+m_n$ and $\beta=m_n/M'$ let $I$ be incident kinetic energy and $K=I-E$ the incoming center-of-mass energy. The mean over emission directions from N-462 gives the excess
$$
 \xi=\bar A-3500=\beta Q-3500+\beta E+c_K K,\qquad
 Q=17589,\quad c_K=\beta+(1-2\beta)M/M'.
$$
With nominal masses $0.2013<\beta<0.20133$, $3540<\beta Q<3541.2$ and $c_K<0.802$. In the uncut event probability $\mu_0$ weighted by $k_0/m_0$, $K$ remains independent of $E$, with mean $3\vartheta/2$ and variance $3\vartheta^2/2$. Moreover
$$
 \frac{d\mu}{d\mu_0}\le
 \frac{1+0.00034/2.54}{(1-10^{-5})^2}<1.0002 .
$$
Bound the nonconstant part of the mean by this ratio. For the variance center at the uncut mean and use the same ratio, independence and $|E-48|\le42$. We obtain
$$
 \begin{aligned}
 0<m_\xi=\mathbb E_\mu\xi
 &\le41.2+1.0002(0.20133\cdot48.5+0.802\cdot22.515)<69.1,\\
 \operatorname{Var}_\mu\xi
 &\le1.0002(0.20133^2\,42^2+0.802^2\cdot1.5\cdot15.01^2)<300 .
 \end{aligned}\tag{R6}
$$

## 4. All prefixes of the alpha budget

Write $z=z_t$, $a_*=e^{-0.43}$ and $x=\mathbb E_\mu z-a_*\ge0$. The gap estimate
$$
 z-a_*-a_*\log(z/a_*)\ge(z-a_*)^2/2
$$
follows by integrating $(u-a_*)/u$ from $a_*$ to $z$ on $(0,1]$, in either order. Thus $\mathbb E_\mu(z-a_*)^2\le2x$ by (R5). For $F(z)=\int_0^1 z^p\,dp$, concavity gives an upper tangent at $a_*$. Here $a_*>0.65$, $F(a_*)=(1-a_*)/0.43<0.813$ and $0\le F'(a_*)=(1/a_*-1-0.43)/0.43^2<0.581$.

For $t>0$ put $A(t)=\int_0^t(Y-3500R)$. Since $\xi\ge0$, the last bound in (R5) and the tangent yield
$$
 \begin{aligned}
 A(t)/(tR(0))&\le\mathbb E_\mu[\xi F(z)]\\
 &\le69.1(0.813)+0.581\{(69.1+82)x+300/164\}\\
 &\le88.2(0.65+x)\le88.2\,\mathbb E_\mu z .
 \end{aligned}
$$
Indeed expand the cross term about $m_\xi$ and use
$164(\xi-m_\xi)(z-a_*)\le(\xi-m_\xi)^2+82^2(z-a_*)^2$.
On the other hand $Y\ge3540 R$, $R$ decreases, and $1-e^{-4t}$ is concave. Therefore
$$
 W_F(t)\ge\frac{3540}4(1-e^{-4t})R(t)
 \ge \frac{3540}{40}(1-e^{-40})t R(t)>88.4t R(t).
$$
The fast balance proves
$$
 3500 b(t)-\int_0^t P_{\rm tr}(s)\,ds=W_F(t)-A(t)
 \ge0.2t R(t)>0.00074\,t ,
 \qquad 0<t\le10 .
 \tag{R7}
$$
Both sides vanish at zero. The [conditional Lean theorem](../../PlasmaLean/Design/CircularMovingGraphBurnHazardDeposit.lean) checks this comparison from the launch bounds, the actual depletion law and the fast energy equation. Stored energy at time ten is essential. Full transfer continued indefinitely would require another availability argument.

## 5. Realization, transfer and the price of cooling

$Y(t)\le Y(0)<3569.1(0.006775)$ by (R6) and selective depletion. Thus $W_F<6.05$. Since $L_f\ge8R$ and $a\le b<0.06775$, (R2) gives
$$
 u>22.5-6.05-14.5(0.06775)>15.46,\qquad
 u\le22.5+191/40=27.275 .
$$
The effective charge is $1+2b$ in this neutral mixture. The specified radiation formula gives $B<1.62$ per initial electron per second. As $I\le400$ and $\bar A\ge3540$, $P\ge3140R$. The switch argument in global units exceeds $0.9(3140\cdot0.0029-1.62)>1$. Thus the switch and activation are one throughout. All reservoirs and the electron relaxation are defined and nonnegative. In particular the charged energy is 45 and its thermal part is $45-W_F>38.95$ per initial electron. This proves the reference temperature and inventory assertions, using N-462 for the two fuels.

At ten seconds (R5) gives
$$
 b(10)\ge0.005715(1-e^{-0.43})/0.043>0.04644977,\qquad
 17589b(10)/50>16.34.
$$
The [two-layer performance theorem](../../PlasmaLean/Design/CircularMovingGraphBurnRetainPerformance.lean) now verifies the homogeneous comparison with zero auxiliary ceiling, gain target 16.34 and the same material hypothesis. [Winding selection](../../PlasmaLean/Design/CircularMovingGraphBurnRetainJoint.lean) keeps the jumps and both volumes in this comparison. The spatial version has a smaller gain threshold.

For the spatial version retain the prescribed magnetic geometry, the inverse-cube angular law and the measurements of [N-467](circular-reacting-coil.md) and [N-468](circular-spatial-performance.md). The new source has the same compact velocity windows. It remains locally charge conserving with activated charged count derivative $-\Lambda R$. All new rate functions in (R1) use the same compact incident moments, with bounded derivatives on the active range. Time differentiation for the planar argument costs only the corresponding derivatives of the input densities. Gains are nonnegative and the electron heating and cooling coefficients stay bounded by the same cutoff mechanism. Thus the arguments of N-465 and N-466 apply to the revised law.

Use one such spatial solution, with $C_0$ actual initial electrons in the enclosing cut. Its event and deposition rates differ from the integrated two-cell reference by $O(L^{5/2})$ at every time. The comparison here uses the **occupied** reference volumes. The spatial analogue of (R7), in joules, is at least
$$
 J_0 C_0\,t\,(0.00074-C_S L^{-1/2})
$$
for every prefix. The common factor $t$ avoids a gap at short times. For the remaining comparisons to the design count include the empty collar error as in N-468. Use zero auxiliary, exhaust and fueling, keep the actual signed particle fluxes, and put the incident fuel loss, $C$, signed lab flux, negative thermal electric work and directed-energy derivative in the remaining heat loss. Radiation is counted separately once. The whole-device rate including lab kinetic energies, neutrons and electrostatic energy is $[17589R-B-C]_1$ in the notation of N-468. The core and the measured edge have strict temperature margins. Thus under the same plant assumption the numerical operating target is met for sufficiently large $L$, even if the absorbed gain threshold is raised from 13 to 16. This proof uses new histories. The old homogeneous operating theorem and its pointwise cap on deposited heat per transfer do not imply it.

[The necessary cooling](../../PlasmaLean/Design/CircularMovingGraphBurnRetainCooling.lean) is substantial. The imposed sink alone must remove more than 143.45 keV per initial electron. For a constant-pressure isotropic reference at fixed volume with these channels and no other energy exchange, conservation forces the total extracted power to equal $Y-L_f$ independently of how long slowing takes. In particular
$$
 \int_0^{10}(B+C)\,dt\ge3540 b(10)-191/40>159.65\ {\rm keV}
$$
per initial electron. At $n_*$ this exceeds 2.55 MJ per cubic metre, compared with the initial charged inventory of about 0.721 MJ per cubic metre. Free–free radiation in this model removes under 16.2 keV per electron. With that loss alone the initial charged power imbalance already exceeds $3140(0.005715)-1.62>16.32$ keV per electron per second. Merely changing the slowing clock cannot keep this fixed pressure.

For example, sending all extracted heat immediately to a wall over the pulse at the specified flux ceiling permits at most 100 MJ per square metre. At core density this fails if volume divided by receiving area exceeds $100/2.55$ metres. Use the actual weighted volume at other densities. This is a necessary energy constraint for that routing, independent of any peak concentration. The ideal isolated stores in N-468 evade prompt wall loading only by assumption. A physical solution would have to identify the cooling and its destination, any extra input, opacity, neutron deposition and post-pulse ash disposal. The present proof covers the stated accepted channel with ballistic neutrons, an effective slowing clock, prescribed electron heating and an imposed local heat sink.
