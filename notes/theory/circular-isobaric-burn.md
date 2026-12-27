# An isobaric D–T pulse with velocity-selective depletion and delayed deposition

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-462` |
| Title | An isobaric D–T pulse with velocity-selective depletion and delayed deposition |
| Kind | model and proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28` |
| Depends on | [N-461](circular-reacting-kinetics.md) for the vessel comparison. Kinetic cross section, mass ranges and controller laws below. |
| Dependency requirement | Use the compact support variant in section 7 of N-461. The recoil example in section 8 of that note has a different heat transfer law. |
| Produces | Charged pressure, fuel temperatures and gain margins in a specified homogeneous model, plus a fixed-duration transfer under dilation |
| Difficulty | Research. Selective depletion and the same energy account for both fast and thermal products |
| Status | Compiled Lean proof for the controlled homogeneous cell. Informal arguments for the velocity-space source and spatial evolution. |
| Lean evidence | [Bosch.pulse](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean) and [Bosch.nominal](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean) in the default build. |
| Audit evidence | All 1312 panels checked in Lean. Local umbrella audit at 9d190549. Independent rational checks with two resolutions. |
| Last updated | 2026-12-27 |

[N-463, section 8](circular-reacting-poisson.md) transfers the absorbed-input ratios to the full Dirichlet field using fixed compact windows on the local interactions. The kinetic populations themselves have no velocity restriction in that proof.

## Question

Can a specified evolution account for the velocities of disappearing fuel ions and their products while keeping a chosen pressure and obtaining more fusion energy than the absorbed startup and auxiliary heat? This tests the finite-duration objective. The model assumes controlled removal of charged energy, including a local sink that must work throughout the volume. A proof of electrical export would require a different account.

## Result

For each chosen density fix its own schedule of cooling. The common controller below serves the two endpoint densities in a single vessel. Let $n=N\,10^{20}\,\mathrm{m}^{-3}$, $0.9\le N\le1$. Start a neutral cell with $n/2$ deuterons, $n/2$ tritons and $n$ electrons at pressure temperature 15 keV each. Use smooth compactly truncated Maxwellians calibrated to that second moment. Start with no helium. There is no refuelling. The charged pressure, including the fast alphas, is exactly $30n$ keV per cubic metre throughout $0\le t\le10$ seconds in the radial comparison solution. Thus one can take $N=1$ in the core and $N=0.9$ in the pressure shell, with pressures about 480.65 and 432.59 kPa. No volume-ratio restriction is needed.

For every prescribed duration in $[9.75,10]$ seconds the following inequalities hold for this homogeneous model.

* More than 8.18% of each initial fuel species has reacted. The deuteron and triton temperatures exceed 11.4 keV and the electron temperature exceeds 10.4 keV throughout. Each fuel retains more than $0.432n$ particles per cubic metre, and electrons more than $0.864n$.
* Charge 50 keV per initial electron at startup, comprising 45 keV of actual initial charged kinetic energy and a further allowance of 5 keV for preparation. During the pulse charge all absorbed auxiliary heat, at most 5 keV per initial electron. **Fusion energy divided by this total absorbed input exceeds 13.08.** Even the heat actually transferred from fast alphas to electrons, after subtracting every incoming fuel ion's kinetic energy in each reaction, exceeds 2.33 times the input.
* The model needs positive heat removal from the outset. The required controlled cooling alone is between 3 and 27 keV per initial electron per second. Other channels are a separate fast-energy drain, bremsstrahlung and charge-balanced ash exhaust. Their rates are derived below. Providing these sinks is an explicit assumption.

The gain definition agrees with the numerical energy comparison in `PlasmaLean/Theory/Contract/PulseGain.lean`. The full operating and transport premises of `FinitePulsePerformance` remain separate. These estimates give no electrical export or immediate receipt of the neutron energy at the wall.

## The accepted reactions

Use seconds, velocities in SI, $J_0=1.602176634\,10^{-16}$ joules per keV and $K_s(v)=m_s|v|^2/(2J_0)$ in keV. For one cell normalize densities and energy densities by its initial $n$. Put $q=n\,10^{-22}=0.01 N$ in inverse seconds. Write $g_s$ for the density in velocity, $d,t_f,e,f,a$ for the five normalized numbers of D, T, electrons, fast helium and slow helium, and $W_s=\int K_s g_s$. Here $t_f$ denotes the triton density and $t$ is time.

Let $M_D,M_T$ be probability densities proportional to
$$
 \exp[-K_s/\theta]\,c(K_s),
$$
where $0\le c\le1$ is smooth nonincreasing, equal to one through 199 keV and zero from 200 keV. The same $\theta\in[15,15.01]$ gives mean $\epsilon=22.5$ keV for both species. This follows from continuity, the decrease of the mean under a decreasing cutoff, and the upper-tail estimate below. A strictly positive variance gives strict increase with $\theta$. Use the same prescription for thermal ash. For electrons use a smooth cutoff equal to one through 100 keV and zero from 120 keV. Calibrate three such densities $M_0,M_-,M_+$ to means $22.5,10,40$ keV. The limit at infinite temperature is at least the uniform-ball mean 60 keV, so these calibrations exist. Launch $g_D=M_D/2$, $g_T=M_T/2$, $g_e=M_0$, $g_F=g_A=0$. These are cut Maxwellians. In particular they are compactly supported, while a full Gaussian is not.

For $E=\mu |v-w|^2/(2J_0)$ use
$$
 k(v,w)=c(K_D(v))c(K_T(w))\,h(E)\,
       \sigma_{\rm BH}(E)|v-w|/10^{-22}.
$$
Here $\mu=m_Dm_T/(m_D+m_T)$, the cross section is in $\mathrm{m}^2$, and $h$ is any smooth function taking values in $[0,1]$, equal to one on $[9,81]$ and zero outside $(8,90)$ keV. Products with the cutoffs are extended by zero. There are factors of $c$ from both the launch and the reaction. Both factors equal one below 199 keV. The model uses this accepted channel alone. It makes no monotonicity inference about the pulse after restoring rejected reactions.

Use the supplied [Bosch–Hale microscopic fit](https://doi.org/10.1088/0029-5515/32/4/I07), also tabulated in the [MIT magnetic fusion formulary, §9.7](https://www-internal.psfc.mit.edu/research/MFEFormulary/files/MFEFormulary.pdf#page=80). In millibarns the law used here is
$$
 \frac{(69270+745400000 E+2050000 E^2+A_4 E^3)e^{-34.3827/\sqrt E}}
 {E(1+63.8 E-0.995 E^2+0.00006981 E^3+0.0001728 E^4)} .
$$
Our bounds allow $52000\le A_4\le52002$, covering the rounded formulary coefficient and the value in the N-256 checker. For scale, the [corrected Bosch–Hale thermal table](https://iopscience.iop.org/article/10.1088/0029-5515/33/12/513/pdf#page=2) gives $2.740\,10^{-22}$ cubic metres per second at 15 keV. No fixed thermal reactivity is imposed on the depleted populations.

The event measure and the two fuel equations are
$$
 d\mathcal R=q\, k(v,w)g_D(v)g_T(w)\,dv\,dw,\qquad
 \dot g_D(v)=-q g_D(v)\int k(v,w)g_T(w)\,dw ,
$$
and the transposed equation for $g_T$. Write $R=\int d\mathcal R$, $b(t)=\int_0^t R$, $I=K_D(v)+K_T(w)$ and $L_f=\int I\,d\mathcal R$. Both $d$ and $t_f$ equal $1/2-b$. The bilinear losses are locally Lipschitz on bounded sets of compactly supported densities. Their integrating factors give $0\le g_s\le M_s/2$, global continuation and radial symmetry. The smooth kernel and differentiating the integrating factors give bounded first velocity derivatives on this finite interval. A finite-dimensional version of this closed fuel equation follows below.

### Kinematics and the neutral account

Use the nonrelativistic two-body model with $Q=17589$ keV per event. Set $M=m_D+m_T$, $M'=m_\alpha+m_n$, $\mu'=m_\alpha m_n/M'$, $P=m_Dv+m_Tw$, $U=P/M'$ and $B_c=|P|^2/(2M'J_0)$. Independently for each event use uniform $\omega$ on the sphere and
$$
 p_*=\sqrt{2\mu' J_0(Q+I-B_c)},\qquad
 v_\alpha=U+p_*\omega/m_\alpha,\qquad
 v_n=U-p_*\omega/m_n.
$$
Momentum and kinetic energy plus the assigned release balance event by event. These are exact identities within the adopted classical model. For the masses use $2.001\le10^{27}\mu\le2.005$ with $\mu$ in kg, $1\le M/M'\le1.005$ and $0.2\le\beta=m_n/M'\le0.202$, consistent with the [NIST mass table](https://physics.nist.gov/cuu/pdf/all.pdf#page=6). Since $I\le400$ and $B_c\le1.005 I$, the square root is regular on the incoming support.

Let $\mathcal B_F,\mathcal B_n$ be the resulting velocity gains, each of mass $R$. Both are smooth for smooth inputs. In $(U,v-w)$ coordinates, at fixed $v-w,\omega$ the map from $U$ to either outgoing velocity is the identity plus a fixed-direction displacement. Its derivative perturbation has norm at most
$$
 (1-M'/M)\sqrt{\frac{M'\mu'}{m_j^2}\frac{B_c}{Q+I-B_c}}<0.002
 \qquad (j=\alpha,n).
$$
This bound holds on the convex intersection of the two input balls for each relative velocity. Change of variables there and integration over the compact remaining variables give bounded-density gains. The angular mean alpha birth energy at each incoming pair is
$$
 \bar A=\beta(Q+I)+(1-2\beta)B_c,\qquad 3500<\bar A<3900.
$$
Individual birth energies lie between 1500 and 6500 keV by the triangle inequality applied to their square roots, since $\sqrt{\beta(Q+I-B_c)}\in(59,61)$ and $\sqrt{(1-\beta)B_c}<18$. Define $Y=\int\bar A\,d\mathcal R$. Neutron birth power is exactly $Q R+L_f-Y\ge13689R$. Either transport $g_n$ ballistically with source $\mathcal B_n$ or record it as leaving the charged subsystem at birth. In a vessel dilated with a vacuum buffer a neutron born during the finite pulse need not reach any material within that pulse.

## A depletion bound that retains velocity selection

For the launch product probability let $m=\mathbb E k$, $m_2=\mathbb E k^2$, $k_D(v)=\mathbb E_w k(v,w)$ and $k_T(w)=\mathbb E_v k(v,w)$. The rational enclosures below are
$$
 0\le k<16.9,\quad 2.54<m<2.71,\quad m_2<27,\quad
 \mathbb E[k I]<191,\quad \operatorname{Var}_{M_s}K_s<340.
 \tag{1}
$$
The exact survivor factors $u_s=2g_s/M_s$ on the original support lie between $\exp(-qt k_s/2)$ and one because the opposite density only decreases. The centered conditional means $k_D-m$ and $k_T-m$ are orthogonal on the product launch law. Subtracting both from $k-m$ and expanding the nonnegative squared norm gives
$$
 \mathbb E k_D^2+\mathbb E k_T^2\le m_2+m^2.
$$
Now weight that original product by $k/m$ and apply Jensen to the exponential. Thus
$$
 \frac{qm}{4}\ge R(t)
 \ge \frac{qm}{4}\exp\!\left[-\frac{qt}{2m}
                   (\mathbb E k_D^2+\mathbb E k_T^2)\right]
 \ge 0.005715\,e^{-0.067t}.
 \tag{2}
$$
This uses the actual event kernel throughout. It avoids estimating every velocity by the fastest reacting velocity. In particular $0.0029<R(t)<0.006775$ through 10 seconds, $b(t)<0.06775$, and $b(9.75)>0.04091$. The lower count follows by integrating (2), with the outward bounds described below.

For either fuel, $u_s\in[0.42,1]$ through time ten and $\mathbb E u_s=1-2b$. Hence $\operatorname{Var}u_s\le 2b(0.58-2b)$ by averaging $(u_s-0.42)(1-u_s)\ge0$. Cauchy–Schwarz applied to $\operatorname{Cov}(K_s,u_s)$ gives a mean kinetic energy conditional on survival of at least
$$
 \epsilon-\frac{\sqrt{340(0.1355)(0.58-0.1355)}}{0.8645}>17.1 .
$$
The pressure temperature is two thirds of this mean by isotropy. Finally $L_f\le q\mathbb E[k I]/4<191/400$.

### How the numerical inequalities were checked

The [rational checker](../../scripts/circular/check_burn.py) uses only integer arithmetic and rational intervals for its assertions. It adapts the one-dimensional quadrature in `notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/collisional_thermal_burn.py` to the classical source, and also checks a second moment and the kinetic energy charged to the disappearing fuel. For the full Gaussians $E$ has gamma density $2\sqrt{E/\theta}\,e^{-E/\theta}/(\theta\sqrt\pi)$. The incoming centre-of-mass kinetic energy $I-E$ is independent with mean $3\theta/2$. This identity is used for the upper moment before any cutoff.

Divide $[8,90]$ into panels of width $1/16$. On each panel use endpoint bounds on each positive monomial, reversing endpoints for the negative term in the denominator, and verify denominator positivity. Bound the exponential by taking reciprocals of the positive Taylor sum through degree 40 and of that sum plus its first omitted term divided by $1-x/42$. Use $1.128<2/\sqrt{\pi}<1.13$. For lower bounds sum only the panels in $[9,81]$. For the mass and first moment above 199 keV use $\sqrt y\le y/\sqrt{x}$ on $y\ge x=199/15.01$. Their bounds for one full Maxwellian are $p<10^{-5}$ and $0.003$ keV. Subtract $2p\sup k_{\rm uncut\,ions}$ in the lower integral, retaining the relative-energy cutoff. Divide each upper integral by $(1-p)^2$ for the two normalizations. Use $\mathbb E K_s^2\le (15/4)15.01^2/(1-p)$ for variance. The raw lower and upper reactivities enclose the accepted response between 2.54248 and 2.70099 in the units of (1). All rounded inequalities in (1) allow a further uniform error $10^{-4}$ in $k$.

## Fast products, slower helium and the thermal controller

All rates in this section are normalized per initial electron. All kinetic energies are in keV. Use a two-state transfer law with fast-to-slow rate $\nu=4\,{\rm s}^{-1}$ and slow-ash exhaust rate $\eta=1\,{\rm s}^{-1}$. Put
$$
 J=\nu f,\qquad X=\eta a,\qquad
 \dot g_F=\mathcal B_F-\nu g_F,\qquad
 \dot g_A=J M_A-\eta g_A .
$$
Each transfer removes one fast alpha, adds one thermal helium ion with mean $\epsilon$, and apportions the remaining kinetic energy as specified below. Each exhausted ash carries away two electrons. Thus
$$
 f'=R-J,\quad W_F'=Y-\nu W_F,\quad a'=J-X,\quad e'=-2X,\quad
 W_A=\epsilon a,\quad e=1-2(b-f-a).
 \tag{3}
$$
This gives exact neutrality $d+t_f+2(f+a)=e$. The choice of $\nu$ is a supplied effective energy residence time. Actual collisional slowing has a distribution of times and shares heating between electrons and ions. For comparison see the [JET analysis of fusion-alpha interactions](https://iopscience.iop.org/article/10.1088/1741-4326/ad4b3c) and the [ITER lecture, pp. 36–37](https://www.iter.org/sites/default/files/education/IISS2011_Putvinski.pdf#page=37). Those sources motivate tracking a finite inventory. They do not validate this rate or the two-state approximation at 15 keV.

In (3), $f\le0.006775/4$, $W_F\le3900 f<6.61$, $W_F\ge3500f$ and $a\le0.006775$ by the integral representations. Also $e\ge1-2b>0.8645$. The reference pressure requires the electron energy
$$
 W_e^*=45-W_D-W_T-W_F-\epsilon a
       =22.5+\int_0^t L_f-W_F-\epsilon a .
 \tag{4}
$$
Consequently $15.7<W_e^*/e<32$. For the lower bound subtract $6.61+22.5(0.006775)$ from 22.5. For the upper bound use $(22.5+191/40)/0.8645$. These bounds are independent of the subsequent choice of energy controller.

Write $u=W_e/e$ and $T_e=2u/3$. Define
$$
\begin{aligned}
 Z&=\eta W_A+2Xu, & H&=0.5 e,\\
 B&=\frac{5.35\,10^{-37} n}{J_0}\,
     e[d+t_f+4(f+a)]\sqrt{T_e},\\
 D&=\min(3400J,\nu W_F-\epsilon J),&
 G&=\nu W_F-\epsilon J-D .
\end{aligned}
\tag{5}
$$
Here $Z$ is exhaust power, $H$ is absorbed auxiliary heat, $B$ is free–free radiation, $D$ is electron heat deposited by slowing, and $G$ is the fast kinetic energy routed directly to an external sink. The rate $D$ uses a common local energy pool. On the reference solution $D=3400J$ and $0\le G\le(3900-3422.5)J<3.24$. Depositing 3400 keV plus the 22.5 keV carried into the thermal ash leaves room in the nominal 3500 keV budget of the project. The assumed direct extraction of $G$ is a physical input. The two-body energy of individual alphas fluctuates around the conditional mean.

The usual hydrogenic free–free coefficient is the SI normalization adopted in `PlasmaLean/Kernel/Fusion.lean`, consistent to rounding with [NRL Plasma Formulary, equation 30](https://homepage.physics.uiowa.edu/~ghowes/teach/phys4731/resources/NRL_Plasma_Formulary_2023.pdf#page=59). Its use for varying, non-Maxwellian populations through their temperature moment, with full photon loss, is a closure. The brem rate responds to temperature, ion depletion and helium accumulation.

Evaluate $Z,H,B$ first at $u^*=W_e^*/e$ and prescribe an electron heat sink of power
$$
 C_*(t)=Y-L_f+H-B-Z-G .
 \tag{6}
$$
This is computable in advance from the two fuel equations and (3)–(5). It requires no future observations of the kinetic vessel. On the reference curve $d+t_f+4(f+a)\in[0.8645,1.1355]$. Thus $0.7<B<1.8$, $Z<0.6$, and
$$
 3 < 3100(0.0029)-1.8-0.6-3.24
    < C_*(t)<3900(0.006775)+0.5<27.
$$
At the very start, removing heat from the thermal reservoir offsets the immediate increase of fast pressure. This is why an initial electron temperature above the desired floor matters.

The electron source is the positive relaxation law
$$
 \dot g_e=\frac{D+H}{e(40-u)}(eM_+-g_e)
       +\frac{B+C_*}{e(u-10)}(eM_--g_e)-\frac{2X}{e}g_e .
 \tag{7}
$$
The actual moment $u$ is used in both coefficients. Taking moments gives $e'=-2X$ and $W_e'=D+H-B-C_*-2Xu$. With (3) and (5) this yields
$$
 (W_D+W_T+W_F+W_A+W_e)'=Y-L_f+H-B-C_*-Z-G.
$$
Equations (4) and (6) give an exact scalar solution $W_e=W_e^*$ with initial energy 22.5. Uniqueness on the interval $10<u<40$ follows from local Lipschitz continuity. The strict bounds already proved keep the solution there through ten seconds. Equivalently solve (7) linearly with these prescribed moments and verify the moments by integration. Positive gains and nonnegative loss rates preserve positivity. Radial data remain radial and the thermal electron distribution is a positive mixture of three profiles. The total charged energy is identically 45 by (4). This proves the asserted pressure statement without presupposing that the electron source is realizable. Physically, realizing this particular heating and extraction law in a vessel is a separate problem.

## One ledger and two distinct comparisons

Let $W_{\rm th}=W_D+W_T+W_A+W_e$ exclude the fast inventory. Then, on every prefix,
$$
 W_{\rm th}'=H+(D+\epsilon J)-B-(L_f+C_*+Z),\qquad
 (W_{\rm th}+W_F)'=Q R+H-(Q R+L_f-Y)-B-C_*-Z-G .
 \tag{8}
$$
The parentheses in the second equation contain the neutron birth power. The first equation assigns the entire energy transferred into the thermal population to $D+\epsilon J$, including the slow ash. The fast reservoir equation pays for that energy and for $G$. The nuclear release enters only once. In particular
$$
 \int_0^t (D+\epsilon J)=3422.5[b(t)-f(t)]\le3500 b(t).
$$
This checks the numerical availability condition used by `PulseOperatingLimits.alphaAvailable` in `PlasmaLean/Theory/Contract/FinitePulse.lean`. It avoids treating the full outgoing two-body kinetic energy as newly supplied nuclear energy.

For $9.75\le S\le10$, put $I_{\rm abs}=50+\int_0^S H\le55$. Since $b(S)>0.04091$,
$$
 \frac{Q b(S)}{I_{\rm abs}}>\frac{17589(0.04091)}{55}>13.08,\qquad
 \frac{\int_0^S(D-L_f)}{I_{\rm abs}}>
 \frac{3400(0.04091-0.006775/4)-4.775}{55}>2.33 .
$$
The second inequality uses $\int_0^S L_f\le 10(191/400)=4.775$ and subtracts all incident kinetic energy even though only a portion can reach the charged product. This conservative comparison avoids assigning any of that energy to new deposited heat. The two numerators describe the same burn. Adding them would double count the alpha contribution. For completeness, the neutron birth tally alone exceeds $13689(0.04091)>10 I_{\rm abs}$. No assumption of prompt wall absorption enters any of these inequalities. The sum over cells preserves each ratio lower bound after multiplying by $nJ_0$ and by each physical volume.

## Admissibility away from the comparison trajectory

One must define positive local kinetic sources even for non-neutral, cold or empty cells. The following extension makes all divisions safe and preserves energy and charge pointwise as reaction identities.

1. Write sources in physical densities, equivalently in units $n_*=10^{20}\,\mathrm{m}^{-3}$. With global units use $q=0.01$ and $n=n_*$ in the coefficients. Multiply prescribed volumetric schedules by $N$ when passing from per-initial-electron densities to $n_*$ units. The two-body kernel and exhaust and transfer rates are unchanged.
2. Use a smooth cutoff $0\le\chi(K_F)\le1$ equal to one on $[1500,6500]$ and zero outside $[1000,7000]$. Replace the fast loss by $-\nu\chi g_F$, $J$ by $\nu\int\chi g_F$, and $\nu W_F$ in (5) by $\nu\int\chi K_Fg_F$. Then $D$ and $G$ are nonnegative even if the velocity law takes alphas far from their injection energies. Retain $W_A$ itself in the exhaust power. The electron term removes exactly two electrons per exhausted ash for arbitrary positive distributions. For nonradial states one may use the centered temperature in $B$, smoothly bounded away from zero where the rate is active, or the raw moment in (5) as a specified closure. Use the raw moment for the explicit example.
3. To give one continuous time-dependent law for both pressure cells, precompute (6) at $N=1$ and $0.9$. Interpolate the two schedules in global units by a smooth nondecreasing weight of the actual normalized charged energy, equal to zero below 41 and one above 44 keV in $n_*$ units. The two reference energies are 40.5 and 45. Thus the exact schedules are recovered on open neighbourhoods of both reference curves. Off them $B$ is still computed from the actual distribution. There is no need for a reaction coefficient discontinuous at the pressure interfaces.
4. Multiply **all** local reaction terms and their corresponding ledger rates, including both fuel losses, the two product gains, all transfers and sinks, by a single smooth factor between zero and one. It is one for total charged number at most 2.1 in global units, electron number at least 0.75 and $15\le u\le33$. It vanishes if the total charged number is at least 4, electron number is at most 0.6 or $u\notin(12,36)$. Extend the rates by zero there. Smoothly floor the denominators outside the active region before evaluating. This factor equals one along both reference curves since the smallest global electron number exceeds $0.9(0.8645)$. The shared factor preserves every local number and energy identity. All the rates in (3)–(7) are evaluated first with positive extensions of the denominators and square root away from the active set. Apply the common factor exactly once to the assembled sources and rates. In particular $C_*$ is the interpolated schedule. The minimum in (5) is Lipschitz, and on the radial solution reduces to $3400J$ even at launch.

These gains and loss rates preserve nonnegativity. Local charge changes vanish exactly. The charged count has derivative $-R-3X$ before the common factor, and including neutrons leaves $-3X$. In particular these sources cannot create arbitrarily many particles. All injected velocities have a uniform compact support. On bounded speed sets the rates are Lipschitz on bounded density boxes in the velocity $L^1$ and $L^\infty$ norms. For two-body gains this follows from the preceding Jacobian estimate. The fuels have no gains, so both fuel suprema are bounded by their launch values. This bounds the daughter gains using the first two-body Jacobian estimate. In the active range the number cutoff bounds the remaining gains on each bounded velocity ball, which gives (R8) of N-461. For a tested outgoing velocity moment, averaging the test at the two-body velocity gives a continuous kernel of $v,w$ on the compact incoming support. Finite sums of products approximate it uniformly.

By [N-461, sections 6–7](circular-reacting-kinetics.md), integration of these source and ledger functions transfers each strict gain comparison to all sufficiently large dilations, with any slightly reduced margins, for example fusion gain above 12 and the second comparison above 2. For this deduction one needs convergence of the volume-time velocity moments and reaction products and the corresponding normalized initial energies. In particular it does not follow from weak convergence of individual fuel densities alone. The local availability inequality persists over the whole vessel by the fast-number balance with nonnegative escape and zero incoming fast population. A comparison inside a smaller subvolume must account for incoming fast alphas. Exact pressure equality is claimed only for the homogeneous comparison. No time scale growing with dilation is required here. The source terms of the vessel preserve charge by construction, but the nonradial relaxation and extraction can exchange momentum with the background.

For example, write all rates in global units. Put $\mathscr K$ equal to the integrated kinetic energy of all species, including neutrons, plus the electric energy. Let $\mathscr W$ be the integrated kinetic incidence at the wall in the same units. Then at each prefix $s$,
$$
 \mathscr K(s)-\mathscr K(0)+\mathscr W(s)
  = n_* J_0\int_0^s\int_{D_L}
       (Q R+H-B-C_*-Z-G)\,dx\,dt .
$$
This follows by testing (R4) and using the field cancellation of (R22). The rates on the right include the common factor. If the neutron distribution is omitted, subtract its birth power $Q R+L_f-Y$ on the right, making the same omission in both inventories and wall energy. No credit appears for a neutron reaching a blanket.

A variant realizes the whole density interval by a single time-dependent law. Clamp the measured charged energy in global units divided by 45 to $[0.9,1]$ and call the result $\widehat N$. Use $\widehat N C_*(t;\widehat N)$ as the prescribed power per global density unit, with the schedule in (6) computed per initial electron at $\widehat N$. This reproduces every reference schedule since the charged energy equals $45N$ there. Subtracting the two bounded fuel equations for two values of $N$ and applying Gronwall proves Lipschitz dependence on $N$. The subsequent scalar linear equations, the minimum in (5) and divisions on their strictly positive ranges preserve it. Hence the modified schedule has the required box Lipschitz and moment continuity properties. The two-plateau law above is sufficient when only $N=0.9$ and $N=1$ are prescribed.

## Optional finite system of scalar ODEs

The exact smooth kernel above gives a Banach-space ODE for the two radial fuel profiles, followed by the scalar equations (3)–(7) and a linear reconstruction. There is also a finite scalar version with the same margins, if desired. This changes the supplied microscopic kernel by at most $10^{-4}$ in its normalized units.

Choose the original cutoff $h$ supported in a compact subinterval of $(8,90)$ and equal to one on $[9,81]$. In the two incident speed intervals use smooth nonnegative partitions of unity $\phi_i(r)$ and $\psi_j(s)$ with representative radii $r_i,s_j$. Use only the zero representative in a neighbourhood of each zero radius. Interpolate the relative-energy part of $k$ at $(r_i\widehat v,s_j\widehat w)$, retaining the two actual incident cutoffs. Uniform continuity gives error at most $10^{-4}$ and preserves the support $8<E<90$ by sufficiently small mesh. At zero radius the angular factor is independent of that direction. The resulting law is smooth, nonnegative and rotation invariant. Its angular mean for radial inputs has the form
$$
 \sum_{ij}K_{ij}\,\Phi_i(r)\Psi_j(s),
 \qquad \Phi_i=c(K_D)\phi_i,\quad \Psi_j=c(K_T)\psi_j.
$$
Solve for $x_i,y_j$ initially zero by
$$
 x_i'=q\sum_j K_{ij}\int\Psi_j g_T,\qquad
 y_j'=q\sum_i K_{ij}\int\Phi_i g_D,\qquad
 g_D=\tfrac12 M_D e^{-\sum_i x_i\Phi_i},\quad
 g_T=\tfrac12 M_T e^{-\sum_j y_j\Psi_j}.
$$
The rates $R,Y,L_f$ are functions of this finite state, keeping the actual two-body kinematics in $Y$. Append (3) and the scalar electron energy equation. Recover the fast and neutral profiles by their linear source integrals, the ash by $g_A=aM_A$, and the electron mixture by (7). The assertions in the [rational checker](../../scripts/circular/check_burn.py) already allow the interpolation error. No approximation of the exact model is required for the earlier result.

## Claims and checks

Run `python3 scripts/circular/check_burn.py` for the 16-panel checks. For the independent finer subdivision run `python3 -B -c 'from scripts.circular.check_burn import check; check(32)'` from the repository root. The displayed values in the table are rounded to the nearest shown decimal.

| Panels per keV | Peak bound | Mean lower | Mean upper | Second moment upper | Fuel energy upper |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 | 16.8141561 | 2.5424845 | 2.7009863 | 26.9568453 | 190.4949189 |
| 32 | 16.7652341 | 2.5562248 | 2.6865980 | 26.7320089 | 189.4860748 |

The checker uses exact rational arithmetic for every comparison and prints a directed lower bound of 0.04091326 for the number of events per initial electron by 9.75 seconds. The two runs are external numerical evidence. Neither the floating output nor the Python assertions are used as proofs in Lean.

**Compiled result.** In the namespace `PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch`, [pulse](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean) constructs the two normalized fuel profiles, scalar reservoirs and controller on one trajectory. It proves the fuel inventories, temperatures, charged pressure, cooling, event count and both absorbed-input comparisons. Parameters are the mass ranges, $A_4\in[52000,52002]$, a continuous relative-energy gate with the stated support and plateau, $0.009\le q\le0.01$ and $9.75\le S\le10$. No solution or numerical moment enclosure is assumed. It includes momentum and kinetic energy conservation and the fast transfer window for each accepted pair and emission direction.

[The nominal example](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean) takes $q=0.01$, $S=10$, $A_4=52002$ and [a smooth relative-energy gate](../../PlasmaLean/Design/CircularMovingGraphBurnBoschChannel.lean). Its masses in units of $10^{-30}$ kg are the [NIST CODATA 2022 central values](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) for the deuteron, triton, alpha particle, neutron and electron, respectively $3343.5837768$, $5007.3567512$, $6644.6573450$, $1674.92750056$ and $0.91093837139$. The release is prescribed as 17589 keV. The declaration `Bosch.nominal` has no hypotheses and includes an electron distribution. The physical assumptions enter through the definitions of the equations, rates, thermal control and input costs.

**Proof of the integral bounds.** The [Gaussian change of variables](../../PlasmaLean/Design/CircularMovingGraphBurnGaussianMoments.lean) proves the gamma law and the centre-of-mass contribution. A [smooth launch](../../PlasmaLean/Design/CircularMovingGraphBurnCalibrateSmooth.lean) attains the exact 22.5 keV mean. Its mass and energy tails are proved in Lean. On the 1312 intervals of width $1/16$ the [integer checker](../../PlasmaLean/Design/CircularMovingGraphBurnBoschCheck.lean) bounds the squared positive factors by cross multiplication. For the exponential, divide the nonnegative argument by 32 and bound its positive exponential by the degree-six Taylor polynomial and that polynomial plus twice the next term. Invert and take the 32nd power. This differs from the independent Python calculation. [The certificate](../../PlasmaLean/Design/CircularMovingGraphBurnBoschCertificate.lean) uses a binary tree with a checked equality at every leaf and concatenation. Its [four sums](../../PlasmaLean/Design/CircularMovingGraphBurnBoschSums.lean) before the incident cutoffs give mean in $[2.541,2.701]$, second moment at most 26.96 and incident cost at most 190.5. [Transfer through both cutoffs](../../PlasmaLean/Design/CircularMovingGraphBurnPanelLaunch.lean) yields the inputs in (1). No interpolation or fitted surrogate is needed for this theorem.

**Proof of the evolution.** [Burn.exists_depletion](../../PlasmaLean/Design/CircularMovingGraphBurnFuel.lean) solves a globally Lipschitz equation for the two optical depths by the Tau Ceti ODE theorem. They remain nonnegative. [Burn.exists_cell](../../PlasmaLean/Design/CircularMovingGraphBurnEvolution.lean) constructs the scalar inventories and the rates. [BirthMass.launch](../../PlasmaLean/Design/CircularMovingGraphBurnBirthLaunch.lean) and the [direction averages](../../PlasmaLean/Design/CircularMovingGraphBurnBirthAverage.lean) identify the actual daughter energies. [Burn.Cell.plasma_electrons](../../PlasmaLean/Design/CircularMovingGraphBurnPlasma.lean) realizes (7) with three calibrated compact electron profiles. The estimates in [Burn.Cell.performance](../../PlasmaLean/Design/CircularMovingGraphBurnPerformance.lean) therefore apply to a constructed solution.

* [Burn.rate_lower](../../PlasmaLean/Design/CircularMovingGraphBurnRate.lean) uses the two conditional kernel means and the exponential inequality on the reaction-weighted distribution. [Burn.Depletion.lower](../../PlasmaLean/Design/CircularMovingGraphBurnDepletion.lean) derives the needed survivor inequality by integrating factors.
* [Burn.Depletion.energy_in](../../PlasmaLean/Design/CircularMovingGraphBurnEnergy.lean) differentiates the two remaining energy integrals. [Burn.fuel_temperature](../../PlasmaLean/Design/CircularMovingGraphBurnTemperature.lean) uses a square completion with slope $0.0133$ and $(u-0.42)(1-u)\ge0$ in place of the covariance argument above.
* [Bath.Burn.Source.pulse](../../PlasmaLean/Design/CircularMovingGraphBurnLedgerInventory.lean) controls the two helium inventories and the fast kinetic energy. [Bath.Burn.Pulse.availability](../../PlasmaLean/Design/CircularMovingGraphBurnLedgerGain.lean) and [Burn.burn_count](../../PlasmaLean/Design/CircularMovingGraphBurnCount.lean) give the integrated bounds. The actual injection hardware and the dissipative channels do not follow from these equations.

**Informal steps.** The full product velocity profiles with local source regularity and the passage to a spatial vessel use the arguments above. The optional finite ODE interpolation is separate from the verified direct kernel. The default theorem [Reaction.gain_transfer](../../PlasmaLean/Design/CircularMovingGraphReactionCompare.lean) checks the implication from absolute rate errors and an initial energy error to a strict gain comparison. The differential equations that supply these errors in N-461 are treated informally.

## Remaining obstructions

* This is an accepted-channel, classical kinetic model with a chosen two-state slowing time, isotropic centre-of-mass emission and a local thermal controller. It omits other fusion channels, full Coulomb slowing, cyclotron losses, detailed radiative transfer and the realizability of selective ash extraction. The temperature-dependent absorption and cooling assumptions in the paper's decreasing-field dilation have a different scaling.
* The controller must remove order-volume power. A wall with bounded load per area cannot dispose of this power uniformly in an unbounded dilation by instantaneous surface transfer alone. A supply of local heat sinks or a separate transport and storage argument would be necessary. The 5 keV startup allowance beyond the initial thermal stock is stipulated. No startup path or energy for establishing the magnetic configuration is derived.
* The perturbed solution does not itself solve the coupled moving-interface force law. The full Poisson comparison in [N-463](circular-reacting-poisson.md) controls the pressure tensor in an integral norm. It does not supply the magnetic sheet currents, induction, sheath response or detailed wall histories required for a whole device.
* Compare the shaped-wall notes N-256, N-258 and the radiative-pulse note for different hypotheses on relativistic thermal populations, thermal collisions and radiation. Their model results are not being transferred as verified dependencies here.
