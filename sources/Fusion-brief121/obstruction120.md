# How narrow can the reacting or pressure-bearing energies be?

## 1. Dispersal across energies without a minimum boost

A shell of fixed total four-momentum can rotate without changing either incident energy when the spatial momentum is zero. The angular test of obstruction119 alone then gives no cost for a thin set of energies. Here we exchange partners between different pairs, using the full collision production to control the exceptional low boosts and all the exchanged momenta together.

Use [application118](application118.md) §§1–2 on the two separate 40 keV D–T and screened 10 keV H–D preparations, the 21 December brief, fixed47, fixed48 and joint119. Keep [construction116](construction116.md) §§1–8, phase117 §§1–7 with [viscosity](scratch/c117/viscosity.md), defect117 and [obstruction119](obstruction119.md) §§1–5. These include the nominal principal turns of geometry91, no later supply commands, fields, stationary processing outside 1.48 m minor radius, moving gas, all ordered reference collisions, the fitted reciprocal and neutron graphs, fast products, gravity, possible defects and all the approximation and matching requirements there. CM isotropy and the neutron D–D extension through 5000 keV remain comparison laws.

Examples on the full clocks follow. The limits on the **sum of widths** allow disconnected sets of arbitrarily many energies changing at every position and time.

* On D–T take all fitted events with invariant excess from 40 to 110 keV. Select D or T, one leg per spacetime point. Choose **any** local observer moving slower than light at each point. Events with that leg's kinetic energy in a chosen set of total width .001 eV in that frame account for less than **51.05 MJ** over 20 s.
* On H–D, if the protons credited to R at each point all lie in such a set in the lab below 20 keV, the mean provisional allowance for gross loss over 120 s is below **763 kW**, including possible D credit. There is a separate estimate for the full cutoff, and an explicit debit for unmarked protons. Actual gross loss remains open.

These numbers are useful only for very narrow populations. More generally the bounds go to zero with width for the marked D–T release and for the marked protons' own thermal stress. Neither statement assumes a continued plasma shape, later entropy ceiling, upper on local density, limit on the number of spectral components, or tracking by an actual controller.

## 2. The two collision budgets

Use $j$ joules per keV. For geometry in momentum space write $p,q,P=p+q$ for momenta times $c/j$ in numerical keV. Write $a,b,E=a+b$, $M_i,M_j$ for energies including rest, total and rest energies in these units. Put $s=E^2-|P|^2$, $w=\sqrt s-M_i-M_j$, $r=1+w(M_i+M_j+w/2)/(M_iM_j)$, $h=r^2-1$, $k=M_iM_j\sqrt h/\sqrt s$. In measures and kernels use ordinary SI mechanical momenta, denoting the SI versions by subscript $p$, e.g. $k_p=jk/c$. Thus the shell coordinates of obstruction119 §5 give
$$
 \begin{aligned}
 p&=\frac{s+M_i^2-M_j^2}{2s}P+kL\omega,\quad
 L=(I-PP^t/E^2)^{-1/2},\\
 a&=\frac{s+M_i^2-M_j^2}{2s}E+kP\cdot\omega/\sqrt s,\\
 g&=\sqrt{f_i f_j'},\qquad J=a_p b_p k_p/\sqrt{s_p},\qquad
 \kappa=\Gamma_{ij}r^2/(ch).
 \end{aligned}
$$
Here $\sqrt{s_p}=j\sqrt{s}/c$, and $f$ is per SI momentum volume. Per $d^3P_p\,dE_p\,d\omega$ the ordinary product mass is $Jg^2$ and the fitted D–T event count rate is $c k_p^2\sigma g^2$. In these same coordinates the D–T reference production is $4\kappa|\nabla_\omega g|^2$, or $2\kappa|\nabla_\omega g|^2$ for the proton self row. These numbers use ordinary angular area. The factor two on self pairs includes the half. The full production integrated in space and time is at most
$$
 B_Q=33782\cdot 6\,10^{19},\qquad B_R=18885\cdot10^{20}
$$
on the two respective histories by obstruction119 (2). Keep all the other terms of that estimate when using a tighter budget. No fresh budget is assigned to an energy, a spatial region or a time window.

## 3. Angular occupation at any mass fraction

For a measurable set $F$ of area fraction at most $d$, put $D(d)=d(d-\log d)$ for $d>0$, $D(0)=0$. On any sphere with $g\in H^1$,
$$
 \|g{\bf1}_F\|_2\le \sqrt d\,\|g\|_2+\sqrt{D(d)}\,\|\nabla_\omega g\|_2.        \tag{1}
$$
The first term alone suffices for $d\ge1$. Use the spherical rearrangement proof of obstruction119 §6 on $|g|$ to reduce to the decreasing profile $u(x)$ on $0<x<1$ with $x=(1-\cos\theta)/2$. With area normalized to one, the energy is $\int x(1-x)|u'|^2 dx$. Subtract the mean of $u$ from $u(x)$ by integrating $u'$ with weights $y$ for $y<x$ and $-(1-y)$ for $y>x$. Weighted Cauchy costs
$$
 \int_0^x \frac{y}{1-y}\,dy+\int_x^1\frac{1-y}{y}\,dy
 =-1-\log[x(1-x)] .
$$
Its integral on $(0,d)$ equals $d+(1-d)\log(1-d)-d\log d\le D(d)$. Triangle and Cauchy prove (1), first for regular profiles and then by approximation. This version handles a fraction tending to zero without paying a fixed positive fraction of unmarked pairs.

At each spacetime point use any one observer for all its D–T pairs. The formula for (1) and the D–T production budget need no extra factor for this change. The on-shell measure $d^3p_p/a_p$ is invariant, the distribution function is a scalar, and the change of $(E_p,P_p)$ is a Lorentz transformation of determinant one. For fixed total pair four-momentum the change of CM frame acts on directions by a rotation. Thus event and angular energy integrals are unchanged, including at almost every point of the weak limit. The frame choice need only be measurable since no derivative acts on it. The lab inventory, the central cutoff and all physical meters keep their specified frames.

## 4. An exchange lemma for the low boosts

Let $\mu,\nu$ be finite nonnegative measures on two momentum sets $X,Y$ at the point in question, with product $d\mu(p)d\nu(q)$. Call a pair near if $|p+q|\le\eta$, far otherwise, with a fixed $\eta>0$. There is one ball $A$ of radius $\eta$ on the first leg such that
$$
  (\mu\otimes\nu)(\mathrm{near},\ p\notin A)
   \le(\mu\otimes\nu)(\mathrm{far}).                                      \tag{2}
$$
Indeed choose $q_0$ with $\mu(B[-q_0,\eta])$ at least its $\nu$ average, taking $A=B[-q_0,\eta]$ and dropping empty cases. The total product mass with $p\notin A$ then already obeys (2). This proof also allows factors depending on the individual momenta in the respective measures.

The uses below split the first momentum into eight disjoint octants. The second sets can overlap, but all eight product rectangles are disjoint by the first leg. The test (2) can be applied pointwise before any integration in position. Continuous momentum densities are unnecessary. One may use rational approximate maximizers and take the pointwise limit of the bounds, avoiding any measurable-selection premise.

On a fixed shell of relative radius $k$, the preimage of a first-leg ball is contained in an ordinary Euclidean ball of radius $\eta/k$ in $\omega$-space since $\|L^{-1}\|\le1$. For $z=\eta/k\le.1$, the maximum fractional spherical area in any such ball is $(1-\sqrt{1-z^2})/2$, obtained by minimizing the cap boundary cosine over the distance to the ball centre. Hence the union of all eight tests has fraction at most $2.01(\eta/k)^2$. This holds even at $P=0$.

On a far shell the kinetic energy of the first leg is affine in the projection of $\omega$ onto $\widehat P$. The preimage of **any** set of kinetic energies of Lebesgue measure at most $\epsilon$ therefore has fraction at most
$$
                   \epsilon\sqrt{s}/(2k\eta).                             \tag{3}
$$
This is the second test. Hereafter all widths in formulas are in keV.

## 5. Keep the imported D–T pairs active

Take $0<\eta\le90$ in the chosen observer frame. In the target band $40\le w\le110$, $9400<k<15740$. For near pairs both momentum magnitudes lie between 9300 and 15840. Indeed the mass fractions in §2 belong to $[0,1]$ and $\|L-I\|\le (90/(M_D+M_T))^2$ here, so the departure from $k$ is below 91.

Use the chosen D or T as first leg. In each octant take $X$ to be all first momenta in that magnitude range with the selected kinetic energies. Take $Y$ in the same magnitude range, requiring $-q$ within distance $\eta$ of that closed octant. This covers every marked near pair. All pairs in each rectangle have $p\cdot q\le90|p|$. They all satisfy $18<w<120$, even after an arbitrary exchange of second partners in the rectangle. Indeed, writing $Z=M_D+M_T$, all kinetic sums are bounded by
$$
             15840^2(1/M_D+1/M_T)/2<120 .
$$
Moreover
$$
 w(Z+w/2)=ab-M_DM_T-p\cdot q
 \ \ge\ (M_D/M_T+M_T/M_D)\frac{9300^2}{2.001}-90(15840)
 \ >18(Z+9).
$$
Use $a-M_i=|p|^2/(a+M_i)$ and the analogous second factor. This also gives $k>6360$ on the rectangles.

Apply (2) in each rectangle to ordinary momentum mass with the **whole** local incident distributions, writing $\nu_{\rm rate}=c\sqrt h\,\sigma/(\gamma_i\gamma_j)$ for their event multiplier. On the rectangles this lies between $4.8\,10^{-23}$ and $v_*=1.7\,10^{-21}$ in $\mathrm{m^3/s}$. Consequently every contribution to the target count can be charged to the sum of

* actual marked far events in the target band,
* actual near events in the target band in the eight balls of §4,
* $v_*$ times **ordinary** product mass on the far rectangles.

For the last term keep the energy mark on the first leg, and enlarge to far shells at $18\le w\le120$ with kinetic sum at most 120, filtered only by that mark. There is no multiplicity from this enlargement. The angular cost on the enlarged shells uses the same reference law throughout. No event outside the target is credited to the target release.

## 6. One estimate over the entire D–T clock

For $d_0=2.01(\eta/9400)^2$ and $d_1=\epsilon(Z+120)/(2\eta\cdot6360)$ set
$$
 \begin{aligned}
 \alpha&=\max\{d_0,37d_1\},\\
 \beta&=\max\{D(d_0)/52,(1/52+.029)D(d_1)\}.
 \end{aligned}
$$
Let $N$ be the **total** fitted D–T count in $18\le w\le120$ over the test. The marked count $X$ in $40\le w\le110$ satisfies
$$
            \sqrt X\le\sqrt{\alpha N}+\sqrt{\beta B_Q}.                     \tag{4}
$$
Indeed use the norm on the direct sum of the three measures in §5 and apply (1) then triangle. The two ordinary event terms have disjoint base shells and marks of area at most $d_1$ or $d_0$ respectively. For the extra far term use $\sup_\omega v_*J$ as the weight on its shell. Relative to the event weight it costs at most 36 by the rate comparison. Relative to the full angular Dirichlet weight, it costs at most
$$
       \frac{v_* J}{4\kappa}
       =\frac{v_*(jk)^2\sqrt h\,\gamma_i\gamma_j}{4c\Gamma_{DT}r^2}<.029 .
$$
Use $\gamma_i\gamma_j<1.001$ on these shells. The true event terms cost at most $1/52$ by obstruction119 (3) on the entire enlarged band. This gives the two maxima after addition on the far base. The count budget and gradient budget are each used once. For a selection of spacetime points use just those integrals on the right, or the common upper. The selected leg can change pointwise.

By construction116 (C2) and the total D count, $N\le1.02\,V(6\,10^{19})<1.74\,10^{21}$ with $V$ as in obstruction119 §4. This bound is independent of subsequent expansion. The [interval calculation](kinetic120/obstruct.py) uses that volume expression. It multiplies the right side squared by $17590j$ per event.

| width in eV | $\eta$ | fitted release below, MJ |
|---:|---:|---:|
| .00001 | 8 | 3.08 |
| .0001 | 16 | 12.36 |
| .001 | 35 | 51.05 |
| .01 | 76 | 209.62 |
| .1 | 90 | 1464.04 |

For example at .001 eV and total fitted release of 98 MJ or more, over 46.95 MJ must come from outside the mark or from other invariant energies. The unmarked part may be much larger. No input is inferred.

## 7. Thermal pressure without a density-square assumption

Use lab variables now, and $M$ the proton rest energy in keV. At each spacetime point take any subset density $f_a\le f$ of the actual mobile protons, supported in a measurable energy set of width $\epsilon$ in $0\le K\le H\le120$ keV. Define
$$
       I=\iint k^4 f_a f_a'\,d^3p_p\,d^3q_p,\qquad \gamma=1+H/M.
$$
The selected energy-frame spatial trace in numerical keV per cubic metre is bounded by $2\gamma^3\sqrt I/M$. Indeed the observer estimate of stress119 §10 at the mean of the selected velocities bounds the trace by $M\gamma^3$ times the integrated variance of $v/c$. This variance is the integral of the pair squared velocity difference against $f_a f_a'$ divided by twice the selected count density $n_a$. For equal masses $|(v-v')/c|^2\le 4k^2/(ab)\le4k^2/M^2$ by stress119 §10. Cauchy cancels the selected count, including zero by convention.

If the credited population also includes protons outside the mark, use the same trial observer at the marked mean. When the mark is empty take rest. With $\gamma_c=1+120/M$, the outside count density $n_o$ costs at most $960\gamma_c^3 n_o$ in the same units since the squared velocity difference in units of $c^2$ is bounded by $8\cdot120/M$. The marked part can still use the smaller $\gamma$ since that observer and every marked velocity have Lorentz factors at most $\gamma$. This does not decompose the rest-frame trace additively.

Apply (2) and (3) with a new $\eta$ in the laboratory. Write $k_*=\sqrt{H(2M+H)}$ and require $0<10\eta<k_*$. Pairs with $k<10\eta$ cost at most $(10\eta)^4 n_a^2$ in $I$. On the rest, $k\le k_*$. Far pairs give a mark of fraction at most
$$
                  d_1(k)=\epsilon (M+H)/(k\eta).
$$
The retained near caps give $d_0(k)=2.01(\eta/k)^2$. To price the misses we need an exchange of **weighted** partners.

## 8. Exchanging partners without losing the velocity variance

On a near equal-mass pair at $k\ge10\eta$, $|p|,|q|\ge k-\eta/2\ge9.5\eta$, and
$$
          |p|\,|q|\ge k^2-\eta^2/4\ge(1-1/400)k^2 .
$$
Use $p=P/2+kL\omega$, $q=P/2-kL\omega$ and the minimum product for collinear summands. Use the same octants and second-leg condition as in §5 with both legs drawn from $f_a$ at magnitude at least $9.5\eta$. Apply (2) with first and second measures weighted by $|p|^2$ and $|q|^2$ respectively.

On all pairs in a rectangle $p\cdot q\le\eta |p|$ and
$$
 \begin{aligned}
    4k^2&=|p-q|^2-(a-b)^2\ge\gamma^{-2}|p-q|^2\\
          &\ge2\gamma^{-2}(1-1/9.5)|p|\,|q|.
 \end{aligned}
$$
The energy derivative on the ball of radius $k_*$ has magnitude at most $\sqrt{1-\gamma^{-2}}$. Thus the misses cost at most $5.1$ times the far marked pair integral weighted by $k^4$, since
$$
         \frac{4\gamma^4}{(1-1/9.5)^2(1-1/400)^2}<5.1.
$$
These far pairs can have smaller $k$ than the original group. The full far coefficient, including the unexchanged far pairs, is **6.1**. Retain one energy mark there, and enlarge to the actual proton distributions on all corresponding shells of kinetic sum at most $2H$, even when a particle on another direction of the same shell would be excluded from thermal credit. Apply the same enlargement with the cap mark on near shells with $k\ge10\eta$. This is only to charge the collision budget.

## 9. Take the square root before integrating over the sample

Define $d_i=d_i(k_*)$ and
$$
 A=\gamma^4\max\{d_0,6.1d_1\},\qquad B=\max\{D(d_0),6.1 D(d_1)\}.
$$
Set
$$
 J_*=(Mj/c)^2\gamma^2\sqrt{\gamma^2-1}/2,\qquad
 \kappa_*=\Gamma_{pp}(1+1/[4\gamma^2(\gamma^2-1)])/c .
$$
Let $n_p,U_p$ be the lab mobile proton count and kinetic energy densities with energy in numerical keV, and $\mathcal D_p$ the local reference proton self production. Then
$$
 \begin{aligned}
  \sqrt I\ \le\ &(10\eta)^2 n_p+
    \sqrt{A k_*^2 (M+H)n_p U_p}\\
        &+\sqrt{B k_*^4 J_* \mathcal D_p/(2\kappa_*)}.                    \tag{5}
 \end{aligned}
$$
This holds pointwise in spacetime almost everywhere. For kinetic sum at most $2H$, $\sup J\le J_*$ and $\inf\kappa\ge\kappa_*$ by obstruction119 §9. The angular variation ratio of $J$ on a single shell is at most $\gamma^2$ since $M^2\le ab\le E^2/4$ and the other factors are constant. We use the looser $\gamma^4$.

Use (1) on the disjoint near and far base shells with triangle, including the far coefficient from §8. The functions $k^2 d_i(k)$ and $k^4D(d_i(k))$ are nondecreasing on the ranges used. For $d=C/k^a$ with $a=1,2$, the derivative of the latter has the sign of
$$
      4D(d)-adD'(d)=d\{(4-2a)d-(4-a)\log d+a\}.
$$
This is positive even for $d>1$ when $a=1$, and the near cost uses $d<1$. Thus (1) gives the displayed last term in (5). Its first term on each sphere leaves a cost of $A k_*^2 k^2$ times ordinary product mass under the square root. For kinetic sum through $2H$ enlarge to the product of the two individual truncations at $2H$. Write $n_*,U_*$ for the count and kinetic density of that common truncation. From $2k^2=ab-p\cdot q-M^2$ the integral of $k^2$ against the enlarged product is
$$
 M n_* U_* + U_*^2/2-\tfrac12\left|\int_{K\le 2H} p f\,d^3p_p\right|^2
 \le(M+H)n_p U_p .
$$
This proves (5). The original low-$k$ term and the cost of any imported lower-$k$ pairs enter separately.

## 10. Price the trial on 120 seconds

Take $N_p=1.021\cdot10^{20} V$, $N_D=1.02\,10^{-7}\cdot10^{20} V$ with the H–D volume factor of obstruction119 §4. These bound instantaneous total proton and deuterium counts by positive charge and construction116 (C2). In particular the triton stock and D–T burns bound net proton production from below by zero. Use $W_b=4353000$ J as in application118 §2, $V_c=.50$ cubic metres and $\tau=120$ seconds. Define
$$
 \begin{aligned}
 U={}&(10\eta)^2 N_p+\sqrt{A k_*^2(M+H)N_p W_b/j}\\
     &+\sqrt{B k_*^4 J_* V_c B_R/(2\kappa_*\tau)},\\
 L_0={}&3.06\,10^{21}.
 \end{aligned}
$$
On the whole clock the time mean of any qualifying loss would have to obey
$$
 \overline{P_{\rm loss}}\le\overline{b_c W/L}
   \le\frac{W_b}{3V_c L_0}
 \left(\frac{2\gamma^3}{M}U+
        240 N_D+960\gamma_c^3 \overline N_o\right),                       \tag{6}
$$
where $\overline N_o$ is the time mean of the proton count credited outside the mark in the fixed central sample. Use Cauchy after the pointwise square root in (5), then $p\cdot v\le 2K$ in the lab as a bound on deuterium trace. Retain the actual criterion for qualifying thermal populations. The predetermined main fuels here are H and optionally D.

For $\overline N_o=0$ the checks give these upper bounds for the provisional mean **allowance**, including deuterium. For example the .001 eV and 20 keV row would rule out a required mean loss of 1 MW on such a credited spectrum if all other hypotheses were realized. No required mean loss is granted.

| width in eV | $\eta$ at 20 | below kW, $H=20$ | $\eta$ at 120 | below kW, $H=120$ |
|---:|---:|---:|---:|---:|
| .00001 | 5 | 158 | 9 | 1150 |
| .0001 | 12 | 332 | 20 | 2463 |
| .001 | 25 | 763 | 40 | 4828 |
| .01 | 51 | 1862 | 80 | 9733 |
| .1 | 90 | 4649 | 140 | 22427 |

## 11. A whole family of spectra, including weak limits

With $\eta$ proportional to $\epsilon^{1/3}$ in the indicated numerical units, (4) gives a uniform bound of order
$$
         \epsilon^{2/3}(1+|\log\epsilon|)
$$
on the marked events as $\epsilon\downarrow0$. The observer may even vary with the width. On R the marked-proton pressure cost in (5) integrated over the central sample and time is $O(\epsilon^{1/3}\sqrt{1+|\log\epsilon|})$ for each fixed $H$. This concerns the marked population's own thermal moment. Removing the unmarked part of a common flow need not preserve the original rest frame.

For example choose at each spacetime point any observer, leg and energy origin. Push the **entire** target-band event measure forward by the kinetic energy of this leg minus that origin. On the real line this distribution has a density with bounded $L^p$ norm for every $1\le p<3$, uniformly over the specified histories and choices. Indeed every set of measure $d$ costs at most $C d^{2/3}(1+|\log d|)$ at small $d$ by (4). This gives absolute continuity. The upper distribution rearrangement of its density is at most this bound divided by $d$, and at larger $d$ is at most $N/d$. Integrate the $p$th powers for $1<p<3$ and use the count bound at one. In particular any finite weak measure limit, even with changing frames and changing incident laws within the comparison, retains this estimate by weak compactness in $L^p$. No mass loss at infinity is ruled out.

Both arguments use the collision budgets on the common physical time and all energy widths at once. They control concentration, leaving broad distributions possible. They do not settle fusion power on any individual time plane or actual thermal classification. For the D–T estimates, partner exchange uses product distributions before angular rotation. For possibly correlated actual events, carry a comparison with that product. For example if $X_b$ is the fitted count and $X_a$ the physical count on the same measurable target using a common incident phase space, their discrepancy costs at least
$$
             X_a\log(X_a/X_b)-X_a+X_b
$$
in full finite-measure relative entropy of the actual event law against the fitted one, by partitioning off that target. Use the limiting conventions at zero. If $X_a$ exceeds the squared upper in (4), one can replace $X_b$ by the squared upper in (4) for a lower on this cost. This is only an error test. Neither a physical discrepancy bound nor a production budget for trajectories with changed physics has been supplied.

Keep the real collision coefficients and other reactions, emission and transfer, complete winding and material histories, energy provenance and loss meter, current, force, edge, nonlinear stability and all uncertainties and causal controls of joint119 on each proposed physical history. The observable sets in the proof are mathematical tests without actuation privileges. No physical discharge or universal exclusion follows.
