# Core temperatures and wall incidence for buffered reacting pulses

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-465` |
| Title | Core temperatures and wall incidence for buffered reacting pulses |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `G-10`, `Q-26`, `Q-27`, `Q-28`, `Q-43` |
| Depends on | [N-461](circular-reacting-kinetics.md), [N-462](circular-isobaric-burn.md), [N-463](circular-reacting-poisson.md) |
| Dependency requirement | Fixed finite time, compact launch and product gains, fixed bounded magnetic data, macroscopic vacuum collar |
| Produces | A uniform speed bound for smoothed launch steps, a criterion for exact jumps and passage to essential core bounds and zero kinetic incidence |
| Difficulty | Research. A field estimate that remains local under dilation |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [The controlled reaction cell](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean) is verified. The spatial estimates here are outside Lean. |
| Audit evidence | Independent review of the weighted projection, source hypotheses, speed stopping and localized estimates. |
| Last updated | 2026-12-27 |

## Purpose

A small total kinetic loss per unit volume does not control the peak incident power per unit wall area. We use an empty collar near the wall. The issue is to obtain a bound on the occupied speeds independent of the size of the system. Section 4 proves it for smooth transitions and gives a small-contrast test for true jumps. The separate planar argument treats the original two pressure jumps.

## 1. Statements

Use the bounded $C^2$ vessel $D_L=LD$ and finitely many fixed smooth cell surfaces, scaled by $L$. Let the piecewise constant initial density parameter $N^{\rm step}_L$ be one in the core, $0.9$ in the shell and zero throughout a wall buffer of width at least $cL$. Other finite choices in $[0,1]$ are possible for the kinetic conclusions. Use the neutral radial compact launch of N-462 at the specified density, with $N$ measured in units $n_*=10^{20}\,{\rm m}^{-3}$. Use a full grounded potential, $-\epsilon\Delta\phi=\rho_c$, $E=-\nabla\phi$, zero incoming particles and the prescribed fields $\sup_L\|B_L\|_\infty<\infty$. The collision frequencies are nonnegative functions of speed, continuous away from zero and bounded by $C(1+r^{-3})$ near zero as in [N-463](circular-reacting-poisson.md), section 1. A ballistic neutron is allowed. Write $S>0$ for a fixed pulse duration and prescribe the local law below with bounded nonnegative Lipschitz cooling schedules. For durations longer than ten seconds one may continue the schedules by constants. The performance claims use only the first ten seconds. For the numerical burn comparisons take $9.75\le S\le10$ seconds.

**A. Smooth transition in the actual launch.** Replace the density steps by $0\le N_L\le1$, equal to their plateaus outside the physical $CW$-tube of the interfaces, with $|\nabla N_L|\le C/W$, $W\ge1$ and $W=o(L)$. Convolution by a nonnegative smooth kernel at scale $W$ works. The pressure variation can instead be placed entirely on one side of a given surface by a signed-distance taper. Let $H_s(t,x,v)=F_s(t;N_L(x),v)$ where $F$ is the **actual local reaction solution** for that initial density, including the off-reference safeguards in §2. For each $2<p<3$ there is a $W_0(S,p)<\infty$ such that if $W\ge W_0$ and $L$ is sufficiently large there exists a full-Poisson weak solution on the entire prescribed interval with a uniform speed bound, zero wall incidence and
$$
 \sup_{0\le t\le S}\left(\|E(t)\|_\infty+
       \sum_s\|f_s(t)-H_s(t)\|_\infty\right)\le C_{S,p} W^{(1-p)/2}.
 \tag{P1}
$$
Thus any $W\to\infty$ with $W=o(L)$ suffices eventually. A sufficiently large **fixed physical width** already suffices for existence with a uniform speed bound, zero incidence and convergence on buffered cores. In fact on points at distance at least $c_1L$ from the original interfaces the right side in (P1) can be replaced by $C_{S,p,c_1}(L^{2-p}/W)^{1/2}$. The stronger unweighted integrated estimate is
$$
 \sup_{t\le S}\left(\sum_s\|f_s(t)-H_s(t)\|_2^2+\|E(t)\|_2^2\right)
 \le C_S L^2/W .
 \tag{P2}
$$
Consequently the normalized $L^1$ discrepancy of the densities and any fixed polynomial moments from the original step profiles is $O_S((LW)^{-1/2}+W/L)$. The two terms represent transport error and the deliberately altered launch. For example, $W=L^{1/3}$ gives $O_S(L^{-2/3})$ in that metric. The launch changes on a vanishing fraction of volume. The theorem does not identify it with an exact stepped equilibrium.

**B. Exact pressure jumps given a uniform speed bound.** Keep $N_L=N_L^{\rm step}$. Suppose a fixed $Q_*>V_0$ bounds the speed envelope of section 3 through $S$ on a sequence of approximations tending to the true equation for every sufficiently large $L$. Then the original stepped launch has a solution with uniform speed bound, zero kinetic incidence and buffered core convergence. The squared error in (P2) relative to the actual stepped homogeneous profiles is $O_S(L^2)$. The normalized integrated discrepancy is $O_S(L^{-1/2})$. On each plateau at distance at least $c_1 L$ from the interfaces the essential error in (P1), now against its homogeneous solution, is $O_{S,p,c_1}(L^{(2-p)/2})$. The constants here may depend on $Q_*$. The speed condition is a substantive additional premise. [N-466](circular-planar-continuation.md) proves this condition for the inverse-cube law with planar magnetic limits.

The buffered estimates concern all essential values in the indicated region at every time. The density, centered temperature, pressure tensor, source integrals and ledger entries inherit their convergence wherever the corresponding denominators stay bounded below. The wall statement means all outward phase measures vanish, so also their essential peak kinetic power density is zero. This follows from a macroscopic empty buffer and finite travel in a fixed time. It does not give any prompt receipt of neutron or exhaust energy at a wall.

## 2. The actual local law and profiles at intermediate densities

Here is one precise way to implement the burn calculation. It matters that the loss terms, as well as the gains, fit the windows used during construction.

* Use global $n_*$ units for all density profiles. In N-462 use $q=0.01$ in the accepted event law, $n=n_*$ in the radiation coefficient, and reaction energies in keV, $K_s=m_s|v|^2/(2J_0)$. Factors $n_*$ are restored in physical charge and current. Keep the two actual incident cutoffs $c(K_D)c(K_T)$ through $199$ and off from $200$ keV, the smooth relative-energy cutoff $h$ zero outside $(8,90)$ and equal to one on $[9,81]$, and the two-body product kinematics. The loss of each fuel at its own velocity equals its marginal of the very same event density. The two gains are its outgoing pushforwards. The normalized incoming kinetic power is $L_f$, the fast birth power is $Y$ and the neutron birth power is $Q_{\rm nuc}R+L_f-Y$ with $Q_{\rm nuc}=17589$.
* Use the fast loss $-\nu_{\rm tr}\chi(K_F)f_F$ with $\nu_{\rm tr}=4$ and $0\le\chi\le1$ smooth, one on $[1500,6500]$ and zero outside $[1000,7000]$. This transfer rate is separate from angular scattering. Write $J_{\rm tr}=\nu_{\rm tr}\int\chi f_F$, $P_{\rm tr}=\nu_{\rm tr}\int\chi K_F f_F$. Put $D_{\rm dep}=\min(3400J_{\rm tr},P_{\rm tr}-22.5J_{\rm tr})$ and $G=P_{\rm tr}-22.5J_{\rm tr}-D_{\rm dep}$. Both are nonnegative by the support of $\chi$. The slow ash gain is $J_{\rm tr}M_A$ with mean $22.5$.
* To use the unwindowed electron and slow ash laws on the eventual solution, choose a smooth radial outer multiplier $0\le\beta_s\le1$ equal to one on the speed ball through the prospective stop $Q_*$ and through all launch, birth and fast transfer windows, and zero beyond twice that ball. In the interim construction use $\bar f_s=\beta_s f_s$ in every moment, local control coefficient and unconstrained electron or ash loss. The incoming kernel and fast window already impose their own compact support. In particular define $X=\eta\int\bar f_A$ with $\eta=1$, ash loss $-\eta\bar f_A$, $e=\int\bar f_e$, $u=\int K_e\bar f_e/e$, and electron exhaust $-2X\bar f_e/e$. Use the **same** $e$ for the normalized relaxations. In terms of the unscaled ledger entries the electron law is
$$
 \frac{D_{\rm dep}+H_{\rm aux}}{e(40-u)}(eM_+-\bar f_e)
 +\frac{B_{\rm rad}+C_{\rm ctrl}}{e(u-10)}(eM_--\bar f_e)
 -\frac{2X}{e}\bar f_e .
 \tag{P3}
$$
Here $H_{\rm aux}=0.5e$, $B_{\rm rad}$ is the specified raw-temperature closure (5) of N-462, and the exhaust power is $Z=\eta\int K_A\bar f_A+2Xu$. The means of $M_+,M_-$ are $40,10$ respectively. Both relaxation terms have zero number and their energy increments are $D_{\rm dep}+H_{\rm aux}$ and $-B_{\rm rad}-C_{\rm ctrl}$.
* In global units the two prescribed cooling schedules are $N C_*(t;N)$ at $N=0.9,1$. Interpolate those by the weight of the **actual** charged kinetic energy specified in N-462, zero below 41 and one above 44. Use precisely this local $C_{\rm ctrl}$ also at all intermediate densities. It agrees with the designed cell schedules at the two plateaus. No interpolation of kinetic **solutions** is made. In particular a point in the transition need not stay isobaric. If pressure control at every $N\in[0.9,1]$ is required, a different permitted law evaluates the global schedule at the measured energy divided by 45, clamped to that interval. Lipschitz dependence of the cell ODEs on $N$ makes this map Lipschitz. The two-plateau argument does not need this change.
* Use one smooth activation $0\le\Lambda\le1$ exactly once on the entire assembled vector and its ledger. It is one if the charged number is at most $2.1$, $e\ge0.75$ and $15\le u\le33$, and zero if charged number is at least 4, $e\le0.6$ or $u\notin(12,36)$. Smoothly regularize all denominators and the square root strictly outside this active range. All formulas involving division are used only where $\Lambda>0$. There the displayed divisions are exact. Unscaled transfer, exhaust, relaxation and cooling rates are computed before the common multiplication. This preserves every charge and energy identity. The charged count derivative due to these sources is $\Lambda(-R-3X)$, or $\Lambda(-3X)$ for the total including neutrons. Net charge change is zero pointwise even in a nonneutral state. All sources vanish in vacuum.

At a fixed stop all gains obey the bounded-box hypotheses of N-463. The fuel profiles have only nonnegative loss rates and stay bounded by the common launch supremum. The compact incoming domain and the uniform positive Jacobian of the two outgoing maps in N-462 therefore give a uniform bound on both birth densities. For the other gains, activation bounds charged count, $u$ and $1/e$, the fast window bounds $P_{\rm tr}$, and the precomputed schedules are bounded. Thus the uniform phase bound through fixed $S$ is **independent of the prospective outer speed window**. This independence is crucial for part B. The loss rates multiplying arbitrary high velocities are nonnegative. The Lipschitz constants on a fixed box may depend on the outer window. The charged dynamics never use the neutron density. The outgoing maps give the local $L^1$ Lipschitz bounds by variation of the incoming product. Their bounded inverse Jacobian and compact remaining variables give $L^\infty$ Lipschitz bounds, and interpolation by splitting at levels as in (D6) gives the $L^2$ bounds. Continuous tests against a product gain are continuous kernels of the incident velocities on the compact support. This suffices for the moment compactness argument.

For every $0\le N\le1$, solve the same spatially local evolution with initial data $N(M_D/2,M_T/2,M_0,0,0,0)$ in the indicated species order. These solutions never leave the fixed product and launch ball. Positivity, bounded phase density and the Lipschitz bounds give continuation and uniform Lipschitz dependence on $N$ in $L^\infty_v$ by subtracting the two integral equations. They are neutral for all time by the local charge identity, radial by rotation covariance and zero at $N=0$. The velocity derivatives are uniformly bounded. Indeed the fuel integrating factors have bounded derivatives because the compact incident kernel is smooth. For the outgoing gain, at fixed relative velocity and outgoing direction the map in the center variable is a smooth diffeomorphism on the incoming support with derivative perturbation below $0.002$ as in N-462. Smooth cutoff factors permit extension by zero and differentiation inside the remaining compact integral. The other gains have fixed smooth shapes and every velocity-dependent scalar loss multiplier is smooth. Derivatives therefore stay bounded by the integral equations. The minimum and activation in the control coefficients need only be Lipschitz in the moments, since these scalar coefficients are independent of the test velocity. Thus $H$ in part A is Lipschitz in space and velocity, vanishes near the wall and satisfies
$$
 \partial_t H=\mathcal Q(t,H),\qquad
 |v\cdot\nabla_x H|\le C_S W^{-1}
    \mathbf1_{\{\operatorname{dist}(x,\Sigma_L)\le C W\}}
    \mathbf1_{\{|v|\le V_0\}}
 \tag{P4}
$$
almost everywhere, where $\Sigma_L$ is the union of interfaces. Take $V_0>0$ strictly above every initial, product and intrinsic transfer speed in the model. The supplementary $\beta_s$ windows do not enter the definition of $V_0$. Lipschitz chain rules along smooth approximating flights are justified by spatial and velocity mollification or by volume preservation and Fubini at the null sets of nondifferentiability.

## 3. Approximation, local electric estimates and a stopped comparison

Use delayed full-field approximations. For each fixed $L$ smooth the magnetic field in $L^1$ at a common supremum bound. Use the six-rotation angular jump generator $\mathcal A_\delta$ of N-463. Compute the full grounded field $E$ at each time from the charge density of the approximate solution and use as the flight force $\widetilde E(t)=\xi_h*(E(t-\tau)\mathbf1_{D_L})$ with a nonnegative smooth unit-mass spatial kernel supported in $|x|\le h\le1$, setting the field to zero at negative times. For fixed regularizations the convolution kernel is bounded with bounded spatial derivatives by integration of the first Green derivative. Successive intervals of length $\tau$ give the positive killed-flight mild solution with local sources. The number inequality, the phase bound in §2 and the fixed support of gains give continuation on $[0,S]$. In particular all occupied speeds are bounded above by
$$
 Q(t)=V_0+C_q\int_0^t\|\widetilde E(s)\|_\infty\,ds,\qquad
 C_q=\max_s |q_s/m_s| .
$$
This only uses magnetic and angular speed preservation. Stop at the first value $Q(t)=Q_*>V_0$. Through that time the auxiliary outer multiplier is identically one on all occupied velocities. The vacuum buffer makes the wall inactive for sufficiently large $L$ at fixed $Q_*,S$. Indeed in the backward-expanding cone of spatial speed $Q_*$ disjoint from the initial occupied region the zero solution agrees with the data and the local source vanishes at zero. The integral mild comparison on that cone has zero initial error and zero inhomogeneity, hence is zero by Gronwall. One can truncate transport outside a slightly larger speed ball when tracing empty characteristics. The occupied trajectories and sources are unchanged. Equivalently use the total number inequality on a shrinking wall collar with inward edge moving toward the wall at speed $Q_*$. No wall loss or final mass in that collar is then possible.

Write $P$ for the orthogonal projection in $L^2(D_L)$ on gradients of $H^1_0(D_L)$. Charge continuity and zero trace of the field test give
$$
 E_t=-PJ_{\rm el}/\epsilon,\qquad J_{\rm el}=\sum_s q_s\int v f_s\,dv .
 \tag{P5}
$$
Physical charge factors are understood. This is a strong integrated $L^2$ identity at the fixed stop. In particular at fixed $Q_*,L$,
$$
 \sup_{t\text{ before stop}}\|\widetilde E(t)-E(t)\|_2=o(1)
 \quad\text{as } h,\tau\downarrow0
 \tag{P6}
$$
uniformly in the other approximations. The time bound follows by (P5), bounded phase density and the speed stop, including at launch where $E=0$. For the spatial bound the charges are bounded and the grounded inverse gives an equicontinuous bounded family of fields on $\bar D_L$ by $W^{2,q}$ estimates with $q>3$. Zero extensions of that compact family form a compact set in $L^2$. Convolution therefore converges uniformly on it in $L^2$. No uniform convergence across the boundary is required.

Here are the local estimates used below. Write
$$
 w_{z,R}(x)=(1+|x-z|^2/R^2)^{-p/2},\qquad
 2<p<3,\quad R\ge1,\quad z\in\bar D_L ,
$$
and use $w_z=w_{z,1}$. The projection is bounded uniformly in $L,z,R$ in $L^2(w_{z,R})$. To see this, split about $z$ into the ball of radius $R$ and shells of radii $r_k=2^k R$, $k\ge1$. On equal and neighboring shells use unweighted contraction. Between shells separated by two or more levels the mixed Green derivative is bounded by $C|x-y|^{-3}$, so the operator norm between those shells is bounded by $C 2^{-3|k-l|/2}$. Weighting costs at most $C 2^{p|k-l|/2}$, a summable convolution. Spatial smoothing after zero extension has a uniform weighted norm by comparability over distances at most one.

For the Green bounds see [Kenig, Lin and Shen, (3.1), p. 9](https://arxiv.org/pdf/1201.1440#page=9) with the identity coefficient on the fixed domain. Use $G_L(x,y)=L^{-1}G(x/L,y/L)$. They also follow from $0\le G(x,y)\le (4\pi|x-y|)^{-1}$ and the harmonic first derivative estimate in balls of radius a small constant times $|x-y|$. This includes the zero-boundary version on scaled $C^2$ charts. First differentiate in $x$, then in $y$, using that the first derivative continues to have zero boundary values in the other variable on separated balls. The constants scale uniformly from the fixed reference domain. We use the following immediate local form of the field estimates. For $1<b<3$, $b^*=3b/(3-b)$, $1\le r\le C L$, and $B_r=B(z,r)\cap D_L$, one has
$$
 \|E\|_{L^{b^*}(B_r)}
 \le C\big(\|\rho_c\|_{L^b(B_{C' r})}
   +r^{3/b^*-3/2}\|E\|_{L^2(B_{C' r})}\big).
 \tag{P7}
$$
We use this only for $b^*>2$. Remove the potential of charges in the enlarged ball. Its gradient obeys the fractional integration bound for the kernel $|x-y|^{-2}$, by the first Green derivative estimate and the Hardy–Littlewood–Sobolev inequality after extension by zero. The remainder is harmonic with zero data at any nearby part of the wall. The local interior or boundary estimate on its gradient gives the second term, with the removed gradient converted to $L^2$ by Hölder. At radii comparable to $L$ take the enlarged ball to contain the vessel, using the potential bound alone. A finite covering in the other cases gives the displayed form. The same proof at unit scale gives
$$
 |E(z)|\le C\big(\|E\|_{L^2(B_{C'})}+
                         \|\rho_c\|_{L^b(B_{C'})}\big),
 \quad b>3
 \tag{P8}
$$
including $b=\infty$, by direct integration of the kernel. For example the zero-boundary harmonic estimate follows by the local boundary gradient estimate with the potential's average size controlled by Poincaré on a ball centered at the nearest wall point. The constants are uniform by dilation. For a direct harmonic remainder estimate, multiply it by a cutoff supported on a patch of radius $4r$, equal to one on the inner patch. The forcing on the larger annulus is $-2\nabla\chi\cdot\nabla u-u\Delta\chi$ for a harmonic remainder $u$. The first Green derivative bound gives $C r^{-3/2}\|\nabla u\|_2+C r^{-5/2}\|u\|_2$ there as a bound on the inner gradient. In the interior first subtract the average of $u$. At the wall center on a nearest boundary point and extend by zero for Poincaré, using the uniform exterior volume fraction.

At a fixed speed stop write $d=f-H$ with the radial profile from (P4), or a unit-width radial spatial mollification of the stepped cell profiles in the exact-jump case. In the latter case $H$ is only a comparison and the launch remains stepped. Set
$$
 D_z(t)=\sum_s\|d_s(t)\|^2_{L^2(w_z dx\,dv)}
             +\|E(t)\|^2_{L^2(w_z dx)} .
$$
The weighted square estimate on live flights is legitimate by the ordinary chain rule for the mild solution pulled back along flights. The angular operator is dissipative, the magnetic derivative of $H$ is zero, and the derivative on the spatial weight costs at most $C Q_*D_z$. The electric derivative on $H$ costs $C(D_z(t)+D_z(t-\tau))$ by weighted convolution. The compact-speed Lipschitz bounds on the reaction operator give $C_{Q_*,S}\|d\|_2^2$ with the same weight. By radiality the reference current is zero, so $\|J_{\rm el}\|_{L^2(w_z)}\le C Q_*^{5/2}\|d\|_{L^2(w_z)}$. Apply (P5) and the projection bound. With
$$
 I_z=\sum_s\left(\|d_s(0)\|^2_{L^2(w_z)}
       +\int_0^S\|\mathcal Q_s(t,H)-\partial_t H_s-v\cdot\nabla_x H_s\|^2_{L^2(w_z)}dt\right),
$$
Gronwall yields
$$
 \sup_{r\le t}D_z(r)\le C_{S,Q_*} I_z .
 \tag{P9}
$$
Here $t$ is any stopped prefix, and initial field zero is used. The same estimate holds with weight one. There is a useful additional bound. Write $U_{s,j,\pm}$ for pullback by each of the six rotations at this step. Keeping the angular term on the left gives
$$
 \sum_s\sum_{j=1}^3\sum_\pm\int_0^t
       \frac{1}{\delta}\|U_{s,j,\pm} f_s-f_s\|_{L^2(w_z)}^2\,ds'
 \le C_{S,Q_*}I_z.
 \tag{P9a}
$$
Indeed the scalar product of $d_s$ with the jump generator is minus the sum of these squares divided by $12\delta$, by volume preservation. Radiality gives $U H_s=H_s$. This version controls angular derivatives in local limits. For a true step, the unit-width comparison also gives the useful estimate
$$
 I_z\le C(1+\operatorname{dist}(z,\Sigma_L))^{2-p}.
 \tag{P9b}
$$
The residual and initial discrepancy are bounded on a unit tube and vanish outside it. The dyadic sum below can therefore start at the distance of that tube from $z$.

## 4. Smooth transitions, buffered cores and a small-step criterion

For $r\ge W$, the volume of the $CW$-tube in any ball of radius $r$ is at most $C W r^2$ by the fixed interface charts, and for $r\le W$ use the ball volume. Thus
$$
 \int_{\{\operatorname{dist}(x,\Sigma_L)\le CW\}}w_z\,dx\le C_p W^{3-p}.
$$
Indeed sum dyadic shells below $W$ with exponent $3-p>0$ and above it with exponent $2-p<0$. For a center at distance at least $c_1L$ the bound improves to $C W L^{2-p}$. By (P4), $d(0)=0$ and
$$
 I_z\le C W^{1-p},\qquad
 I_z\le C_{c_1} L^{2-p}/W\quad\text{at buffered points},\qquad
 I_{\rm unweighted}\le C L^2/W .
$$
Choose $Q_*=2V_0$ and take $L$ large enough for the wall buffer argument. Let $D_\infty(t)$ be the global essential supremum of $|d|$ on the speed ball. By neutrality of $H$, $\|\rho_c(t)\|_\infty\le C_{Q_*}D_\infty(t)$. Therefore (P8)–(P9) imply
$$
 \|E(t)\|_\infty\le C_{S,Q_*}(W^{(1-p)/2}+D_\infty(t)).
$$
The mild comparison under the same transport, using angular contraction, the sup-norm source estimate and (P4), gives
$$
 D_\infty(t)\le C_{S,Q_*}\int_0^t
        \big(D_\infty(s)+\|\widetilde E(s)\|_\infty+1/W\big)\,ds .
$$
Since $\|\widetilde E(s)\|_\infty\le\|E(s-\tau)\|_\infty$, Gronwall closes (P1) on this stopped interval. Choose $W_0(S,p)$ with $C_q S C_{S,Q_*} W_0^{(1-p)/2}<V_0/2$. The proposed first stop is impossible. This proves the arbitrary fixed-time estimate without an assumption on the strength of angular diffusion. The unweighted form of (P9) gives (P2).

For a stronger buffered estimate, (P9) controls the local electric $L^2$ norm there by $b_L=C(L^{2-p}/W)^{1/2}$. To avoid losing the sharp rate at the fixed-radius neighborhoods in (P8), use the following nested interior argument. Write $D_j(t)$ for the essential supremum of $|f-F_i|$ in a plateau at distance at least $c_1 L-jD_0$ from its interfaces, with $D_0$ a fixed number exceeding $Q_*S+C'+3$. Here $F_i$ is the homogeneous reaction solution in that plateau. For $j\le n=\lfloor c_1 L/(2D_0)\rfloor-1$ these sets and all needed neighborhoods are at macroscopic distance from the transitions. For the backward mild comparison leave the actual nonnegative attenuation on the left. The source difference then involves $P(f)-P(H)$ and $-(\ell(f)-\ell(H))H$, supported within the fixed gain and reference ball. The other forcing is supported there as well. A contribution from a launch or forcing point follows a forward path of speed at most $Q_*$ by the envelope. The spatial enlargement therefore costs at most $Q_* S$. One may equivalently cap streaming at larger speeds, where both distributions vanish. The field estimate there uses at most $C'+1$ more distance by (P8) and convolution, and the reference is neutral. There is no streaming residual in the plateau. Thus with $B_j(t)=\sup_{r\le t}D_j(r)$,
$$
 B_j(t)\le C_{S,Q_*}\int_0^t\big(b_L+B_{j+1}(s)\big)\,ds .
$$
The same bound holds near a vacuum wall since the incoming data are zero. The terminal $B_n$ is bounded independent of $L$. Iteration gives $B_0(S)\le C_S b_L+C_S(C_SS)^n/n!$, and starting with one or two enlarged neighborhoods gives the field bound as well. This proves the improved buffered rate. For exact jumps under a uniform speed bound the same argument uses $b_L=C L^{(2-p)/2}$ from the unit-width comparison, whose residual and initial discrepancy are merely bounded and supported in a fixed-width tube. At the limit the uniform speed bound permits all polynomial moments and the centered temperatures where density is bounded below.

A related exact-jump case uses small physical contrasts rather than growing transition widths. Suppose the reference profiles on either side differ by at most $\delta$ in phase supremum through the fixed pulse, and the unit-width tubes have a fixed overlap and area-growth constant. The unit-smoothed stepped comparison then has initial and residual discrepancies $O_S(\delta)$ on those tubes, by local Lipschitz continuity of the reaction map, and $I_z\le C_S\delta^2$. The global version of the above argument with $D_\infty(0)\le C\delta$ gives $\|E\|_\infty+\|d\|_\infty\le C_S\delta$ before the fixed stop. It closes if $\delta$ is sufficiently small depending on all these constants. It does not certify the size of the $0.9$-to-vacuum jump. A staircase of many separated small jumps must also control the tube constant and the distances throughout the comparison.

## 5. Passage, energy ledger, loss and scope

For either part take the approximations to zero at each fixed large $L$. The speed bound and common phase density bound give narrow continuity and subsequential compactness by testing the kinetic equations. On a bounded velocity ball the angular rotation differences on smooth tests are bounded by $C r\nu_s(r)$, integrable near zero by the stipulated $O(1+r^{-3})$ bound. Away from zero the generators converge on smooth tests, since the support bound is fixed. The fields are compact by the estimates for (P6), and the actual force differs in $L^2$ from the underlying field by a vanishing amount. Uniformly bounded magnetic approximations converge strongly in $L^1$ and multiply bounded densities on that same speed ball.

For clarity the nonlinearity requires more than weak convergence of the incident profiles. Localize to interior time-space and annular velocity tests. The transport derivative lies in a bounded subset of $L^2_{t,x}H^{-2}_v$ there by the velocity-divergence form of the force, bounded sources and the rotation difference estimates. For a smooth velocity average, splitting the Fourier transform in $(t,x)$ into $|\tau'+v\cdot\xi|\le\eta|(\tau',\xi)|$ and its complement gives the squared high-frequency tail above $N$ bounded by $C(\eta+\eta^{-6}N^{-2})$, as in N-463 §3. The near part has velocity volume at most $C\eta$ and the $H^2_v$ norm of the test divided by the streaming symbol on the complement is at most $C/(\eta^3 N)$. This proves local strong $L^2$ compactness of the moments. Restore small speeds and boundary strips by the bounded phase box. A countable determining set gives almost-everywhere weak convergence of the local compactly supported velocity measures. The tested product gains pass using continuous kernels on two incident velocity balls, approximated uniformly by finite sums of separated functions. Every other coefficient uses continuous moments, and its tested multiplication with a distribution passes by bounded convergence and weak convergence at those points. This gives the actual full-Poisson Green law. Narrow convergence at each time transfers the pointwise box inequalities in their essential sense, and the vacuum collar and zero outward measures pass directly. The outer multipliers are identically one on the resulting support and may be deleted. The fast $\chi$, thermal profile cutoffs, actual accepted events, activation and controller are retained.

Let $\mathcal K$ denote the total physical kinetic energy of all transported species, including neutrons if tracked. The exact limiting energy balance with transported neutrons and no wall incidence is
$$
 \left[\mathcal K+\frac{\epsilon}{2}\int_{D_L}|E|^2 dx\right]_0^t
 = n_*J_0\int_0^t\int_{D_L}
   \Lambda\big(Q_{\rm nuc}R+H_{\rm aux}-B_{\rm rad}
                        -C_{\rm ctrl}-Z-G\big)\,dx\,ds .
 \tag{P10}
$$
This follows by the actual kinetic Green law with radial energy tests compactified outside the speed support, and (P5) with $PE=E$. The term $J_0$ here is the joule conversion per keV. All reaction rates on the right are unscaled global-unit rates before the one multiplication by $\Lambda$. If neutrons are recorded as leaving the charged subsystem at birth, subtract their birth power $Q_{\rm nuc}R+L_f-Y$ inside that integrand and omit their kinetic inventory. The fast number law gives $\int\Lambda J_{\rm tr}\le\int\Lambda R$ on each whole-vessel prefix since the initial fast count is zero and the terminal count is nonnegative. In particular the total thermal availability assignment is at most $3422.5\int\Lambda R<3500\int\Lambda R$ for a positive burn. Smaller regions can have incoming products and require their own flux balance.

For the internal first-exit interpretation, follow a selected initial population inside any smooth $LU$ and remove its label at first exit or at its first kinetic loss, using the same local loss coefficient as the full species. Do not count a reaction or transfer as a surface crossing. Positive gains of a new species are not part of that initial label. At the approximation level the killed passive label is dominated by the parent density by the positive mild comparison. Its total **surface** exit mass is bounded by the initial population within distance $Q_*S$ of $\partial(LU)$, hence by $C_{U,Q_*,S}L^2$. This follows by finite propagation or by a moving inner collar test with the nonpositive removal term discarded. Surface exit energy is at most a fixed multiple by the speed cap. If new births in the region are labeled as well, add their integrated near-boundary production in the same collar, again $O_{U,Q_*,S}(L^2)$ since gains are bounded with compact support. These labels pass by the same compactness argument with the already convergent moment-dependent full loss coefficients. For a fuel the loss is a continuous compact kernel averaged against the opposite density, converging uniformly on compact velocity sets at almost every $(t,x)$ by uniform continuity and weak convergence. The other rates are scalar continuous functions of moments times fixed smooth windows. The selected outgoing measures are tight by the speed bound, dominated by the bounded outgoing phase box times $(v\cdot n)_+\,dt\,dS\,dv$ on the subregion, and preserve every prefix by absence of time atoms. Thus number and heat of first exits per vessel volume are $O_{U,S}(1/L)$. The losses of a label through ion burn, thermal transfer or exhaust are distinct source ledger entries.

The volume estimates against the stepped reference follow from (P2) or its part B analogue by Cauchy–Schwarz on the common speed ball and the vessel of volume $O(L^3)$. For part A add $O(W/L)$ for the tube if comparing to the original steps. On the actual stopped support all source and ledger integrals are Lipschitz on the bounded boxes, so their normalized space-time errors obey the same estimates. The initial thermal energy and the stipulated startup charge change by at most the normalized tube volume in part A. Since the core and shell have nonzero fixed volume fractions the normalized initial electron inventory stays bounded below. The strict homogeneous gain and net deposited heat margins of N-462 therefore transfer for all sufficiently large $L$ at the stated fixed durations, under exactly the same physical assumptions on preparation, heat sinks, removed ash and the accepted reaction channel. For example, the thresholds 13 and 2.3 follow from the strict homogeneous bounds 13.08 and 2.33, by the same denominator estimate as (D22)–(D23) of N-463. On plateaus the radial reference has positive electron and fuel densities and temperature margins. The buffered essential estimates give the corresponding lower bounds with any fixed small erosion of those margins. The full kinetic pressure equals the reference only up to the proved discrepancy.

The proof concerns existence of these weak solutions. It does not establish uniqueness of all weak solutions, a useful numerical minimum size, pressure-jump force balance during a smoothing layer, electromagnetic self-consistency beyond the given magnetic geometry, or a physical implementation of the stipulated local energy removal. The speed assumption in B is independent of the weighted projection estimate. The latter is valid for any uniformly bounded magnetic family, including jumps. Part A does not require any high-speed lower bound or any symmetry of local interface limits. A vanishing kinetic flux at the remote wall says nothing about the wall temperature or the peak deposition by photons, extracted heat or returning exhaust. Those channels would have to be supplied by a separate model.
