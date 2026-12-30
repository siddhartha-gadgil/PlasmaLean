# Recovering power from a finite reacting gas

## 1. The neutron-producing channels bound their own entropy cost

Use the primary construction of [construction116](construction116.md) §§1–8. Keep its event notation. Use (3) of [displacement115](displacement115.md) on **charges only**, including the stationary marks, a common nonnegative spatial exponent $U$, the electronic correction and the entire difference field. Write $G_i=n\xi_i e^{-U}M_i(T_0)$ with $M_i$ a unit Jüttner probability in physical momentum, partition $Z_i$, $T_0$ in keV. Let $y$ denote (3) in cubic metres. The symbol $X$ here counts D–T events.

For each neutron graph introduce the fictitious $n M_N(s)$ only in the logarithm. Take $s_X=10000$ and $s_R=1650$ keV throughout. On incident $i,j$ and charged output $k$, the reactive increment in $ny$ per event is
$$
 \log\frac{f_k n M_N(s)}{f_i f_j}
    +\log\frac{G_iG_j}{G_k n M_N(s)} .
$$
The second term equals
$$
 -U+\log\frac{\xi_i\xi_j Z_k(T_0) Z_N(s)}
                    {\xi_k Z_i(T_0) Z_j(T_0)}
       +(Q-K_N)/T_0+K_N/s .
$$
Here $Q$ is the mass release in keV. On the approximations the neutron graphs have only incident caps. Thus the CM angular law remains isotropic conditionally on both parents. The angular mean of lab neutron kinetic energy is at least the CM threshold energy. The CM energy increases with invariant mass, the boost multiplies by at least one and the linear angular term has zero mean.

## 2. Keep the heat and counts on the same growth clock

Write $C_X,C_R$ for upper bounds on the preceding second term **after angular integration**. For $s\ge T_0$ one may use the logarithm there plus
$$
 3561/T_0+14029/s_X,\qquad 830/T_0+2455/s_R,
$$
respectively, by CM threshold kinematics. For the logarithm use the Gaussian lower on each partition and the upper multiplier $1+15z/8+15z^2/16$ at $z=T_0/m$ or $s/m$ with rest energy $m$ in keV.

For the first term apply Jensen to the entire prefix measure, bounding the ratio of capped to uncapped incidence by one. The reverse marginals after multiplicity cost $2.1k_0$ and $2.55k_0$. The integrated upper on each graph at time $t$ is therefore
$$
 X\log(2.1k_0 n t),\qquad R\log(2.55k_0 n t).
$$
Indeed on each earlier plane the mobile alpha and helion counts are at most the final $X$ and $R$, respectively. Capture does not create either species. These multipliers hold with zero total interpreted by continuity. They need the absence of initial products and the specified reaction list. They need no control of a peak density.

At fixed approximation scale one may take the logarithms with the regularization in construction116 §6. All occupied event momenta are bounded there. Equivalently pass by the upper Fatou bound there and use Jensen on the resulting extended integral. The same inequality holds on every prefix of that approximation. In particular the factors inside the logs are rates times the elapsed time since the original preparation.

## 3. Charge the full signed reciprocal graph

Keep the subtraction of the nonnegative production in (C3), or discard it. The remaining contribution to the upper for $ny$ is $C_F J$, $J=F-I$, where
$$
 C_F \ \ge\ (2D-P-T)/T_0+
     \log\frac{4\xi_D^2 Z_P(T_0)Z_T(T_0)}
                   {9\xi_P\xi_T Z_D(T_0)^2}.
$$
Here $T$ in the mass term denotes the triton. The coefficient before rounding is constant on the marks. The two spatial factors cancel in each direction, and the spin term is **minus** $\log(9/4)$. Since $J\ge0$ on each prefix one can round the coefficient upwards. No pointwise sign on $\dot J$ was used.

For reference, take $n=6\,10^{19}$ m$^{-3}$, $T_0=40$, $\xi_D=\xi_T=1$, $\xi_e=2$, and $10^{-7}$ each on alpha, proton and helion. For any common nonnegative potential the [checks](kinetic116/create.py) give
$$
                  C_X<120,\qquad C_R<50,\qquad C_F<120 .
$$
One can use this on the different profiles elsewhere in this report. To avoid the time restriction on the first logarithms, use $a\log(b/a)\le b$ and bound the resulting two terms together by $3 k_0 n$ times integrated total particle number. With initial counts below $5(1.02)nV$ this costs below $V$ per second in $y$. Gravity and capture and release cost below $50V$ per second as in displacement115 §3. These bounds require the same stationary marks, gravitational acceleration bound and no new source. Any price for changing the potential or for motion of the gas remains separate.

## 4. A family without even an event-count premise

Choose a separate family on the same finite-turn geometry. Use the taper, density and temperature errors, neutrality, charge constraint and fixed conductor of transit115 §§2–3 with
$$
\begin{aligned}
  5\,10^{18}&\le n\le 8\,10^{19}\ {\rm m}^{-3},\qquad T_0=550\ {\rm keV},\\
 b&=.25\ {\rm m},\qquad \ell=.165\ {\rm m},\qquad u_*=11.85 ,\\
 \xi_D&=\xi_T=1,\quad \xi_e=2,\quad
 \xi_L=.0001,\quad \xi_P=.008,\quad \xi_H=.012.
\end{aligned}
$$
The last three factors are comparison weights. Initially there are no products. Take $\tau=10^{-8}$ s for the performance estimate, on a history constructed through 20 s. Define
$$
  \mathcal Y=y+\frac{\log2}{n}(2X+2R+J).
$$
The extra term is nonnegative and counts D plus T depletion. The [checks](kinetic116/create.py) give
$$
 \begin{aligned}
 C_X+\log(2.1 k_0 n\tau)+2\log2&<-.27,\\
 C_R+\log(2.55 k_0 n\tau)+2\log2
                 +1.035(C_F+\log2)&<-.25 .
 \end{aligned}
$$
Here the coefficient of $J$ is positive. Thus the **entire cumulative reaction contribution** to the upper on $\mathcal Y$ is nonpositive on every prefix through $\tau$, by (C1)–(C2). This is a cancellation against entropy of the incoming and produced populations, including the deuterons consumed in both D–D branches. There is no subtraction from actual charged heating.

## 5. Integrate a prefix inequality without restarting it

Use the volume function $V(k)$, initial entropy, Gauss correction $a_0$, $V=V(1)$, upper $V_*$ and inner $V_-$ of displacement115 §§6–7. Replace the product addition in the initial estimate by $(\xi_L+\xi_P+\xi_H)V_*$ with no neutron term. In the arithmetic take the smallest $n$ for $a_0$. The initial upper on $\mathcal Y$ is .665 m$^3$.

Allow a positive multiplier $\lambda$ in seconds. With $d_i$ of displacement115 §6, take $P_\lambda$ as there with cost $51V$ per second. For $d_i\ge .98$ use the actual finite ramp integral
$$
 20\pi^2\ell\int_0^{\sqrt{u_*}}\!
   (b+\ell z)\big(e^{(d_i-1)z^2}-e^{-z^2}\big)\,dz
$$
in place of $V(1-d_i)-V$. This remains finite even for $d_i>1$. The check uses its exact error-function primitive.

At each scale the transported entropy and the whole field give the prefix inequality
$$
 \mathcal Y(t)\le \mathcal Y(0)+
       \int_0^t(\mathcal Y(s)+P_{\lambda(s)})/\lambda(s)\,ds+o(1).
$$
Use layer115 §§6–7 to smooth the particle potential while keeping the field test unsmoothed. For the finite multiplier set the integrated error is uniform by the same dominated convergence. Apply comparison to the **right side**, retaining the original initial upper with a uniform error. Optimize that scalar majorant over 100 equal cells with $\lambda=i/10$ ns, $1\le i\le160$. Its successive values are continuous and increasing. This never restarts a reaction budget. Pass at every plane by lower semicontinuity of entropy and field and convergence of counts.

## 6. Enough pairs survive arbitrary separation

On the two reference momentum probabilities retain pairs with $K_D+K_T\le4500$ keV and relative excess at least 30 keV. The excess is at most the kinetic sum. The retained mass exceeds .976. Indeed, with $m=D$, $\mu=DT/(D+T)$, $w=1-5T_0/(4m)$ and $z=4500w/T_0$, the upper tail is bounded by
$$
           w^{-3}e^{-z}(1+z+z^2/2)<.01198 .
$$
This uses the two gamma densities of shape $3/2$ with tilt bounded by $\exp(5K/(4m))$. For the low excess write $u,v$ for momenta in each species' $mc$ units. The Lorentz factor has gradient below $\sqrt{.005}$ on the ball containing both under the sum cap. Thus
$$
 2(r-1)=|u-v|^2-(\gamma_u-\gamma_v)^2\ge .995|u-v|^2.
$$
Excess below 30 forces $\mu|u-v|^2/2<30.2$ keV. On the cap the two Jüttner densities together are bounded by their nonrelativistic Gaussian product times $\exp(4500^2/(2mT_0))$, using $mc^2|u|^2/2=K+K^2/(2mc^2)$ in consistent units. The Gaussian probability bound after this multiplier is
$$
 \frac4{3\sqrt\pi}(30.2/T_0)^{3/2}
    \exp(4500^2/(2mT_0))<.00978 .
$$
On all retained pairs the fitted D–T rate exceeds $1.52 k_0$ by reaction97 §2 and its script, with lab denominator at most $(1+4500/D)(1+4500/T)$.

## 7. Release on every plane of the renormalized gas

Write $Q_J$ for D–T mass release in joules and $P_0=1.52 n^2 k_0 Q_J$. Apply [gain115](gain115.md) §2 with the restricted probability of §6. Its marginals are bounded by one times the references. In notation there use $1\le g\le2$, $k>0$, $u=kg$, $A=e^{-U}$. The initial fuel count divided by $n$ exceeds $2(.98998)V_-$. Since $\log g\le\log2$, the depletion term paid by $\mathcal Y$ gives
$$
 \frac{kP_{\rm DT}}{P_0}\ge
 .976g\int_{r<.80} A\phi(uA)\,dx
 +2(1-g)V_*+2\log(g)(.98998)V_--\mathcal Y .
$$
This uses **only limiting densities** on the selected plane. There need not be pointwise convergence of the approximating product there. The script uses 384 radial subintervals on the taper, 1024 subintervals for the minimum and a chord mesh $1/32$ through ten for $\phi$. Use $u=i/16$ through ten and $g=1+j/20$ through two. The [independent calculation](scratch/c116/crit/arith.py) also checks the fitted rate of §6.

Multiply the following lower bounds in watts by $(n/(5\,10^{18}))^2$. Each is valid on the entire preceding interval.

| End in ns | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| W | 101490 | 94450 | 86270 | 76950 | 66330 |
| End in ns | 6 | 7 | 8 | 9 | 10 |
| W | 54550 | 41880 | 28750 | 15970 | 5070 |

Integrated release exceeds .0005717 joule and the count exceeds $2.028\,10^8$, both times the same factor. At the highest density this gives over 1.297 MW through 10 ns and over .146 joule.

## 8. H–D with the same global construction

Now use a separate launch through 120 s. Use the hydrogen parameters of transit115 including temperature 10 keV, $n=10^{20}$ m$^{-3}$ and the same errors and neutrality. Take proton, D and electron factors $1,\eta,1+\eta$, $\eta=10^{-7}$. All other species start empty. Use $10^{-9}$ as comparison factor each on tritons, alphas and helions.

For H–D put $D_0=1.02\eta V$. This bounds the initial D count divided by $n$. In §§1–3 each of $C_X,C_R,C_F$ is below 400. By (C2) and the linear reverse estimate of §3 one can place $400D_0$ at launch with total remaining gravity, material and reverse cost below $51V$ per second. Apply §5 to $y$ with that starting addition. Use the 15 ns ball, 100 cells, and initial bound of displacement115 with initial factor sum $2+2\eta$ and product addition $3\,10^{-9}V_*$. This gives
$$
                  y<.43628\ {\rm m}^3
$$
through 15 ns, on every plane of the renormalized solution. The fitted reactions have not been set to zero on the proton background. In particular the same solution accounts for the inverse branch even if a fast secondary triton encounters an original proton.

## 9. Separate the proton origins

At most $fn$ secondary protons are ever born, $f=1.035D_0/2$ in cubic metres by (C2). To track them, on the approximations split the proton equation into original and new. Use the same first-slot linear operator with all actual partners, allocating the whole proton gain to new and sharing any inverse reaction loss proportionally. Equivalently put the selected density in its own incident slot, leaving **every saturation factor** evaluated on total densities. The identical split applies to the linear mark processing. Positivity and summation recover the same proton history.

The split can be carried to a subsequence. In the entropy proof for the two colours the gain logarithm only decreases, and the extra cost from a proportionally divided loss is at most $\log 2$ times the gross loss in number. Indeed these are $\log\theta_{\rm new}$ on birth and $-\sum\theta_i\log\theta_i$ on loss at fixed mark, with $\theta_i$ the local colour fractions. Use the same limiting conventions at vacuum. Material logarithms use the split directly. The ordered production on the split pairs is nonnegative, so (C3) still holds with a changed finite constant. The proof of construction116 §§7–8 then applies to the two colours, using the total event rate to dominate either. In particular the count bound on new survives at every time.

For a **trial** central moment use original protons through 120 keV only. No credit for the secondaries is needed. The thermal assignment of the original ones remains a measurement question.

## 10. Positive trial allowance on this H–D solution

Use the thermal pressure estimate of [thermal115](thermal115.md) §§1–2 on the total proton distribution, taking the observer at each point to be the rest observer of the retained original protons. This observer speed is at most the maximum selected speed. Indeed vanishing energy flux in that frame expresses the observer velocity as an average of laboratory velocities with positive weights proportional to the energy in the observer frame. Take zero on an empty tag. Hence $Y$ in (7) there is at most $8(120)/(3T_0)=32$ on the laboratory cutoff, even on rejected new protons.

In numerical keV/m$^3$ the resulting lower is
$$
 b_c\ge nT_0\left[
  \frac{1-1.001(1+2s/3)^{-3/2}-.00011-2y}{s}-64 f\right] .
$$
Take the best $s=i/10$ through 19.9. Include the whole kinetic energy of mobile protons and electrons, ignoring only positive contributions to a lower. The Cauchy estimate in thermal115, now with the electron count factor $1+\eta$, gives
$$
 W\ge n T_0 j_{\rm keV}(3V_- - \sqrt{48(1+\eta)yV}).
$$
Through 15 ns the tube stock exceeds 2.004 MJ and $b_c>8.11\,10^{18}$. The **provisional** allowance at the floor exceeds 350 kW through 6 ns, 166 kW through 9 ns and 5318 W through 15 ns. It remains unproved that the actual gross loss lies in the required positive interval.

## 11. Bound on the entire negative nuclear contribution

The elementary neutron channels have negative charged change in magnitude at most $K_N$, since each $Q>0$. The other negative contribution is the inverse, at most 4040 keV times $I$. Separate the energy balance of the neutrons, including marks. Each starts at birth. Its kinetic energy ends in final stock, in material or cancels negative gravitational work. There is no neutron reaction sink here.

On every approximation the difference-field plus particle energy balance bounds **all neutron birth kinetic energy** by the initial charged kinetic stock, total signed mass release, and the absolute gravitational work bound. In detail subtract final neutron kinetic energy and neutron material dissipation from the account. The drop of these terms leaves the negative of integrated birth energy and cancels the work on the neutron leg. All remaining final kinetic energies, capture heat, Ohmic dissipation and difference-field energy are nonnegative. The launch difference fields vanish.

The signed mass release is at most $17590nD_0$ keV by (C2). On every prefix it is nonnegative, since $J\ge0$. Thus the summed rest mass including all mobile products never exceeds the initial rest mass including electrons. Multiply this mass by $10 c(120)$ in SI for the work upper. The initial kinetic upper uses reaction97 §4 at $1.01T_0$ on each species, with count factor 1.02.

The [calculation](kinetic116/create.py) bounds the initial stock by 4.423 MJ, the work by 532 kJ, mass release by 249 J and inverse debit by 30 J. With unrounded terms the total **negative part of nuclear events** integrated over 120 s is below 4.955 MJ, mean below 41284 W. Pass by lower semicontinuity as in construction116 §8. This is neither a pointwise bound nor an upper on the other losses.

## 12. A simultaneous strict loss sign on the 550 keV fuel

Return to the D–T history of §4. This estimate concerns its own nuclear losses. Keep D pairs with each lab kinetic energy in $[700,2200]$ keV and relative excess $E\ge40$ keV. The double probability under the **reference** exceeds .161 with marginals bounded by .423 times reference. Indeed the shell probability is between .4208 and .422 by the gamma integral with the same partition bounds. The exclusion costs less than .0151 by §6 with threshold 40.3, kinetic sum 4400 and both masses D, using the unrounded endpoints. The directed fit check gives $k>.024 k_0$ before the half on the neutron branch.

On these pairs take neutron CM cosine along the boost at least .60, a fraction .2. For zero boost any fixed axis suffices. The CM neutron kinetic energy is above $2440+.74E$ by its threshold value and derivative on $0\le E\le4400$. For $E\le1400$ the boost factor exceeds or equals $1+(1400-E)/(2D+4400)$. Thus lab neutron kinetic energy exceeds
$$
 2440+.74E+.60\sqrt{4(2440)N(1400-E)/(2D+4400)}
$$
in keV. This concave lower exceeds 3425 at both endpoints. Larger $E$ needs only the CM lower. Since $2D-H-N<3275$, each such event **removes** at least 150 keV from the charged kinetic stock. The D–T mass release still counts only D–T.

## 13. Use the same spatial and momentum deficit twice

Let $a=f_D/G_D$. Apply the dual in gain115 §2 to both draws of this one species. The two marginals together cost at most $.846$ times the D contribution to $y$. Put $s=n/(5\,10^{18})$. Through 2 ns the very same $\mathcal Y$ used to prove D–T power stays below 2.002 m$^3$. Hence the integrated product of density ratios against the restricted reference pair measure, weighted by $A^2$ in $r<.80$, exceeds
$$
 \left(.161 \int_{r<.80} A\phi(8A)\,dx-.846(2.002)\right)/8
             > .089\ {\rm m^3}.
$$
Evaluate the inner plateau plus the next 64 radial annuli of width $\ell/32$, using the right endpoints for the integrand. Use the direct minimum of §7 for each $\phi$, improving a negative lower by zero if needed. The estimate reuses a bound on one state to test a second observable. It does not add two dissipation budgets.

Multiplying the unrounded bound by $n^2(.024) k_0(.2)/2$ and the energy per loss shows a negative event debit above $.01284\,s^2$ W throughout this interval and over $1069s^2$ selected expected events. The tiny sign alone is of limited interest. Its significance is a **simultaneous** positive nuclear-event debit and D–T release on a moving finite gas with all fitted partners and no spatial concentration assumption. The rate is finite almost everywhere. No pressure or loss upper for R follows on this D–T family from the separate H–D result.

## 14. Cost of that launch

On §4 at launch with $s$ as in §13, even allowing the density and temperature reductions, one has

| Quantity | Above, times $s$ |
|---|---:|
| Plateau pressure | 1.727 MPa |
| Charged kinetic stock | 41.63 MJ |
| Radial pressure moment | 50.23 MJ |
| Tritium in gas | .398 mg |
| Classical acceleration test | 123.29 MW |

Use $p=n_iT_i$ summed over all species and the lower kinetic moment $1.5T_i$. The pressure moment pairs $-\nabla p$ with $(R-5)e_R+Ze_Z$ where $R$ denotes cylindrical radius. Its divergence is at least $2-.8/4.2$. The launch has zero current on every cut and no balancing Lorentz force. This computes the initial imbalance only.

Indeed the turns of geometry103–104 link each azimuthal circle of that gas once, by homotopy to their offset-free poloidal circles outside the .82 m tube. The clearance estimate uses $.868-.00163-.00585-.005-.00014>.82$. Include both current boxes there, allowing all planar errors to oppose. Ampère gives $R|[C_\phi]_\phi|/5>2.502$ T. Jensen and the azimuthal and poloidal integrations give a weighted mean of $|C|^2$ above $2.502^2$ on $r\le.79$ with weight $A$. Use continuation115 §9 with the reduced electron count and temperature. Even the fitted upper $17 k_0 Q_J n^2(1.01002)^2V$ at launch is less than this acceleration test divided by 3.8. The relation to actual radiation remains unproved.

The numerical duration results cover no physical preparation, emission, control stability or protection certificate. Keep the high density as a severe stress test. At $s=16$ the pressure already exceeds 27 MPa.
