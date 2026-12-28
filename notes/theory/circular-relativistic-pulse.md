# Relativistic reactions, pressure and thermal measurements on the Maxwell pulse

Alternative method in [N-474](circular-momentum-tail.md).

**Update of 28 December.** [N-475](circular-ten-second-device.md) proves the spatial measurement and gain conclusions on the same Maxwell solution. It supersedes the open status of this step below.

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-472` |
| Title | Relativistic reactions, pressure and thermal measurements on the Maxwell pulse |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-462](circular-isobaric-burn.md), [N-465](circular-buffered-core.md), [N-468](circular-spatial-performance.md), [N-469](circular-retained-helium.md), [N-470](circular-fixed-wall-performance.md), [N-471](circular-maxwell-continuation.md) |
| Dependency requirement | Large-dilation Maxwell comparison with the modified accepted channel and scalar controls of this note |
| Produces | True relativistic kinematics and energy release on the ten-second model with retained helium and an absorbed gain threshold of 16 |
| Difficulty | Research. Relativistic collision kinematics, a time-dependent electron pressure controller and the power margin at every prefix |
| Status | Lean verifies the homogeneous and spatial conclusions for the inverse-cube law via N-474 and N-475. |
| Lean evidence | [Both kinetic cells, winding and wall](../../PlasmaLean/Design/CircularMovingGraphRelKineticWall.lean), [source energies](../../PlasmaLean/Design/CircularMovingGraphRelStationaryEnergy.lean), [uniform thermal bounds](../../PlasmaLean/Design/CircularMovingGraphRelSharp.lean) and [spatial implication](../../PlasmaLean/Design/CircularMovingGraphCutSITest.lean). [`CompleteBurn.inverse_cube`](../../PlasmaLean/Design/CircularMovingGraphRelRetardedCompleteCubic.lean) supplies the full weak pulse. The measured SI comparison is proved in [N-475](circular-ten-second-device.md). |
| Audit evidence | [Rational enclosure](../../scripts/circular/check_rel_burn.py), independently checked with different exponential bounds. An independent review supplied the joint thermal estimate and the distinction between physical release and the fixed event unit. |
| Last updated | 2026-12-28. Lean evidence and alternative method |
| Alternatives | [N-474](circular-momentum-tail.md) |

## Purpose

Can we keep both the prescribed temperature measurement and the alpha budget if even the electrons and outgoing products obey their relativistic mass shells? The conserved energy, the isotropic pressure and the measured velocity variance then involve three different functions of momentum. Keeping them separate is essential for a proof.

## 1. Statement

Use the two physical densities $n=N n_*$ with $N=1,0.9$, $n_*=10^{20}\,{\rm m}^{-3}$ and $J_0=1.602176634\cdot 10^{-16}$ joules per keV. Keep the ten-second duration, loss and temperature tests, control volumes, velocity measurements and wall limits of [N-468](circular-spatial-performance.md). Change the launch pressure to $32J_0 n$ and the fast-helium transfer clock to $3\,{\rm s}^{-1}$. Keep all the helium. Use the accepted channel and local electron law below. There is no external fueling, auxiliary heating or direct fast extraction. All the transferred energy enters the thermal populations.

**Theorem for the stated model.** At these pressures one can choose a single positive-thickness finite winding and an ideal conducting wall as in [N-470](circular-fixed-wall-performance.md). There are two marked embedded invariant tori with $|\iota|\ge 1/3$, zero net toroidal plasma current including the sheets, exact weak force balance, positive volume beta and linear fixed-wall ideal stability at launch. On every sufficiently large dilation the released-sheet problem of [N-471](circular-maxwell-continuation.md) admits a kinetic and electromagnetic solution satisfying all the operational bounds on the same device, with the event-based power convention of §7. Every species has relativistic dispersion and every accepted reaction conserves four-momentum. For a preparation charge of 50 keV per initial electron the homogeneous absorbed gain exceeds 16.398. The spatial gain exceeds 16, using even the conservative event value. There is a positive reserve on **every** positive prefix against the deposition allowance of 3500 keV per event.

Take the [arbitrary-pressure selection](../../PlasmaLean/Design/CircularMovingGraphWallVariationFamily.lean) at these two pressures directly. The amplitude, wall and trace tolerances are chosen before fixing a sufficiently small positive winding thickness. Equivalently, at the level of physical fields one may multiply the original fields, winding and sheets by $\sqrt{32/30}$ and multiply pressure by $32/30$. This preserves the stress identity, field lines, zero net period, beta and ideal energy sign, since the vacuum minimization is linear in field amplitude and the complete ideal form scales by $32/30$. Start with a proportionally smaller period bound if needed.

The exact initial pressure comes from the construction below. After release the kinetic current drives both fields together with the maintained winding. As in N-471, disturbances are permitted near the sheets. This theorem concerns the stability of the initial ideal equilibrium and the performance of one evolving solution. The accepted microscopic channel, angular scattering, slowing, free–free closure, local cooling, preparation cost and isolated energy stores are model assumptions. The controls use a laboratory frame. No perturbation stability of the reacting solution, practical size, electrical gain or removal of stored heat between pulses follows.

## 2. Incident energies and flux

Use $c=1$ with rest energies in keV and momentum in keV/$c$. The [five nominal masses](../../PlasmaLean/Design/CircularMovingGraphBurnBoschNominal.lean) are the central values from the [2022 CODATA tables](https://physics.nist.gov/cuu/pdf/all.pdf). Multiply the numbers in $10^{-30}\,{\rm kg}$ by $299792458^2/(1.602176634\cdot 10^{14})$. Write $D,T,A,n_0,m_e$ for the deuteron, triton, alpha, neutron and electron rest energies, $M=D+T$, $\mu_r=DT/M$ and $Q=M-A-n_0$. With these data
$$
 17589.24788799<Q<17589.247888 .
$$
For mass $m$ at momentum $p$ put
$$
 H_m=\sqrt{m^2+|p|^2},\quad K=H_m-m,\quad V=p/H_m,\quad
 x=|p|^2/(2m),\quad U=p\cdot V/2=x/(1+K/m).
$$
The true kinetic energy is $K=U(1+K/(2m+K))$. The isotropic pressure in energy units is the density times the mean of $2U/3$. The velocity diagnostic uses $m|V|^2/2=U/(1+K/m)$.

For each fuel take the cut Gaussian launch proportional to $\exp(-x/\vartheta)c(x)$ with $\vartheta\in[15,15.01]$ calibrated to mean $x=22.5$ by N-462. The same smooth cutoff $c$ is one through 199 and zero from 200. Apply $c(x_D)c(x_T)$ also in every event. The standardized Gaussian laws and tail probabilities coincide with those in N-462. Define
$$
 \begin{gathered}
 u=p_D/D,\quad v=p_T/T,\quad E_0=\mu_r|u-v|^2/2,\quad X=x_D+x_T,\quad
 Z=X-E_0=|P|^2/(2M),\\
 P=p_D+p_T,\quad I=K_D+K_T,\quad
 W=\sqrt{(M+I)^2-|P|^2},\quad E=W-M .
 \end{gathered}
$$

Evaluate the Bosch–Hale cross section of [N-462](circular-isobaric-burn.md) at $E$, allowing $52000\le A_4\le52002$ as there. Compare the [MIT formulary, §9.7](https://library.psfc.mit.edu/catalog/online_pubs/MFE_formulary_2014.pdf#page=80). Multiply by a smooth gate between zero and one, supported in $[8.9,81.1]$ and equal to one on $[9,81]$. Use the incident flux per product of laboratory number densities
$$
 c_{\rm SI}\frac{\sqrt{(H_D H_T-p_D\cdot p_T)^2-D^2T^2}}{H_D H_T},
 \qquad c_{\rm SI}=299792458\ {\rm m/s}.
$$
This is $c_{\rm SI}(1-V_D\cdot V_T)$ times the invariant relative speed in light-speed units. See [Cannoni, §§II–IV](https://arxiv.org/pdf/1605.00569). Denote the resulting kernel including the cuts by $k$ in units $10^{-22}\,{\rm m^3/s}$. Its value at coincidence is zero by the gate. This specifies an accepted channel without claiming a bound on the experimental uncertainty of the fit.

Write $\gamma_D=H_D/D$, $\gamma_T=H_T/T$ and $d=|u-v|^2-(\gamma_D-\gamma_T)^2$. Direct expansion gives
$$
 W^2-M^2=DTd,\qquad
 \gamma_D\gamma_T-u\cdot v=1+d/2 .
$$
On the incident ball $|u|^2,|v|^2\le400/D<0.000214$. The gradient of $\sqrt{1+|u|^2}$ gives $|\gamma_D-\gamma_T|^2\le0.000214|u-v|^2$. As $X\le400$,
$$
 0.9997 E_0\le E\le E_0,\qquad
 0.9995<\frac{\sqrt{d/|u-v|^2}\sqrt{1+d/4}}{\gamma_D\gamma_T}<1.0005
$$
away from coincidence. Indeed the energy factor includes $2M/(W+M)\ge(1+200/M)^{-1}$. The second expression is the ratio of the flux factor to $c_{\rm SI}|u-v|$. On the accepted support $E_0<82$. Since $0\le X-I=\sum_i K_i^2/(2m_i)\le400\cdot200/(2D)<0.022$ and $0\le E_0-E\le0.0003\cdot82<0.025$, the difference of those errors gives
$$
 |(I-E)-Z|<0.025.\tag{K1}
$$

## 3. Relativistic products

Draw uniform $\omega$ on $S^2$ in the incoming center frame. Write
$$
 h(W)=\frac{W^2+A^2-n_0^2}{2W},\quad k_*=\sqrt{h^2-A^2},\quad
 (h_\alpha,h_n)=(h,W-h),\quad (w_\alpha,w_n)=(k_*\omega,-k_*\omega).
$$
Boost to the laboratory using
$$
 p_j=w_j+(h_j/W)P+\frac{(P\cdot w_j)P}{W(M+I+W)},\qquad
 H_j=\frac{(M+I)h_j+P\cdot w_j}{W}.
$$
Squaring and adding gives the two future mass shells and four-momentum conservation, using $(M+I)^2=W^2+|P|^2$. Thus the two kinetic birth powers sum to $Q R+L_f$ where $R$ is the event rate and $L_f$ the incident kinetic power. The directional mean alpha energy at fixed incident pair is
$$
 \bar A=h-A+(h/W)(I-E).
$$
On $0\le E\le82$, $0.7964<h/W<0.7965$, $h'=1-h/W$, $3560.85<h(M)-A<3560.86$ and $k_*<164000$. Use $h/W=1/2+(A^2-n_0^2)/(2W^2)$ for monotonicity.
With $y=I-E\in[0,400]$, $|P|=\sqrt{y(2W+y)}$. The directional deviation is at most $108\sqrt y$. Hence
$$
 1700 <3560+0.7964y-108\sqrt y\le K_\alpha\le3578+0.7965y+108\sqrt y<6100 .
$$
The lower envelope decreases throughout the interval and the upper increases. In particular the original fast-transfer window is one on the entire birth support. Also $K_n=Q+I-K_\alpha$ is bounded away from zero.

To bound both gain densities and their derivatives use incoming coordinates $(P,l)$, where $l$ is the deuteron momentum after the inverse rotationless boost. For the inverse map take the displayed boost of $(l,-l)$ with masses $D,T$ and $W=\sqrt{D^2+|l|^2}+\sqrt{T^2+|l|^2}$. These are global smooth inverse coordinates since the sum of two future timelike vectors is timelike. Fix $l,\omega$. Now $W,h_j,w_j$ are constant. In the ball $|P|\le62000$, strictly containing the accepted support, the derivative of the last correction in $p_j$ has norm at most $3|w_j||P|/W^2<0.0015$. Each linear coefficient $h_j/W$ exceeds $0.20$, so the output distances on chords are at least $0.1985$ times the input distances. The absolute Jacobian determinant is at least $0.1985^3$. Include both the incoming coordinate Jacobian and the inverse output Jacobian in each density. The compactly supported smooth incident factors extend by zero. Changing back in integrals of absolute derivatives bounds the gain derivatives by a constant plus the two integrated incident derivatives, as required by (M18) of N-471. Continuous output tests give compact continuous pair kernels. This also proves the bounded gain and lower momentum separation used in that note.

## 4. Interval enclosure and depletion

Use bounds depending only on $E_0$ before applying the correlation estimate of N-469. In the original Gaussian product, $E_0$ and $Z$ are independent by an orthogonal change of standardized variables. Both have gamma law of shape $3/2$ and scale $\vartheta$. Independence would generally fail with $E$ in place of $E_0$.

On each panel $[a,b]$ of width $1/32$ covering $[8,82]$ use the [N-462 interval sample](../../scripts/circular/check_burn.py) on $[0.9997a,b]$. This bounds each factor of the Bosch–Hale expression separately and encloses the speed $c_{\rm SI}\sqrt{2E_0/\mu_r}$ even though the cross section uses $E$. The upper step $k^+$ is zero if $b<8.9$ or $0.9997a>81.1$, and otherwise $1.0005$ times the upper sample. The lower step $k^-$ is $0.9995$ times the lower sample if $0.9997a\ge9$ and $b\le81$, and zero otherwise. Put both steps zero outside the panel range. The lower estimate for the full kernel requires $x_D,x_T\le199$. The upper estimate discards those cuts.

The [rational bounds](../../scripts/circular/check_rel_burn.py) with expectation $\mathbb E_0$ on the original Gaussian product are
$$
 \begin{aligned}
 \sup k^+&<16.9,\qquad
 2.550009<\mathbb E_0 k^-\le\mathbb E_0 k^+<2.606081,\\
 \mathbb E_0[(k^+)^2]&<25.51,\quad
 \mathbb E_0[k^+ X]<180.675,\quad
 \mathbb E_0[k^+(E_0-48.5)]<-3.97 .
 \end{aligned}\tag{K2}
$$
For the signed upper sum use the lower step on negative panels. The two tails have probability below $10^{-5}$ each. Subtracting their cost in the lower bound and allowing the factor $(1-10^{-5})^{-2}$ in the upper bounds gives, for the actual cut launches,
$$
 2.549<m=\mathbb E k<2.607,\qquad \mathbb E[kX]<181 .
$$

Expand each squared conditional norm of $k$ as a nonnegative triple integral. Replace both kernels by $k^+$ and discard the cuts, paying $(1-10^{-5})^{-3}$. Apply [N-469, (R4)](circular-retained-helium.md) to $k^+$, using (K2) for its quadratic projection and $E_0\ge8$ on its support. The bound extends to step functions by smooth radial approximation in Gaussian $L^2$ and Cauchy–Schwarz for every correlation. The polynomial bound increases with $\mathbb E_0 k^+$, so set $u_+=2.607$. With reaction coefficient $q=0.01N$ and mean initial pair hazard $g_0$, this gives
$$
 g_0\le\frac{(1-10^{-5})^{-3}}{200(2.549)}
 \left(2u_+^2+0.16(25.51-u_+^2)+0.362(26u_+)^2/337.5\right)<0.043.
$$
Solve first the homogeneous depletion equations with activation one. Then solve the linear product equations. The electron construction below verifies that the common activation really does stay one. Per initial electron $R(0)=qm/4$, $b(t)=\int_0^t R(s)\,ds$ and the survival argument of N-469 yields
$$
 \begin{gathered}
 0.00652>R(0)\ge R(t)\ge R(0)e^{-0.043t}\ge0.009(2.549)e^{-0.043t}/4>0.0037,\\
 b(10)<0.0652,\qquad
 17589 b(10)/50\ge\frac{17589\cdot0.009(2.549)(1-e^{-0.43})}{4\cdot0.043\cdot50}>16.398 .
 \end{gathered}\tag{K3}
$$
Write $L_U$ for pressure-moment loss from both fuels in units of $U$. We have $7.99 R\le L_U\le181/400$ from $X\ge8.9$ on accepted events, $U_i\ge x_i/(1+200/D)$ and the launch upper bound. The individual fuel survivor $s$ is in $[e^{-0.845},1]\subset(0.42,1]$ since the hazard is at most $q\sup k^+/2$. Its mean exceeds $1-0.1304$. Write $l=1-\mathbb E s$. The variance of $s$ is at most $l(1-0.42-l)$ and the launch variance of $x$ is below 340. Hence
$$
 \frac{\mathbb E[xs]}{\mathbb E s}\ge22.5-\frac{\sqrt{340l(1-0.42-l)}}{1-l}>17.1.
$$
The conditional mean of $m_i|V_i|^2/2=x_i/(1+K_i/m_i)^2$ therefore exceeds 17 on both fuels.

## 5. The alpha budget at every time

Write $\mu_1$ for the actual launch probability weighted by $k/m$. Its density against the Gaussian product reweighted by $k^+/\mathbb E_0 k^+$ is at most $2.607/(2.549(1-10^{-5})^2)<1.024$. Under the latter law $E_0$ and $Z$ are still independent. Put $\xi=\bar A-3500$. Since $h'\le0.204$, (K1) and (K2) give
$$
 0<\mathbb E_{\mu_1}\xi\le60.86+1.024(0.204\cdot48.5+0.797\cdot22.515+0.025)<90.
$$
On the accepted set $\xi$ differs from $60.86+0.204 E_0+0.797 Z$ by at most $0.4$. Indeed the error is bounded by
$0.01+0.0005\cdot82+0.204\cdot0.025+0.0006\cdot400+0.797\cdot0.025$.
Center the linear expression at its **majorizing-law mean**, use the density ratio on its square, and add $0.4$ in $L^2(\mu_1)$. Since $|E_0-48|\le42$ on the majorant, this gives
$$
 {\rm sd}_{\mu_1}\xi\le
 \sqrt{1.024(0.204^2\,42^2+0.797^2\,1.5(15.01)^2)}+0.4<\sqrt{350}.
$$

Let $Y$ be the actual alpha kinetic birth power, $z$ the product of the two survivor probabilities at $t$ and $x_*=\mathbb E_{\mu_1} z-e^{-0.43}\ge0$. As in [N-469, §4](circular-retained-helium.md), $\mathbb E(z-e^{-0.43})^2\le2x_*$. Apply the tangent bound for $\int_0^1 z^s\,ds$ there and use $164ab\le a^2+82^2 b^2$ on the covariance term. This yields for $0<t\le10$
$$
 \frac{\int_0^t(Y-3500 R)}{tR(0)}
 \le90(0.813)+0.581\left(172x_*+\frac{350}{164}\right)
 <115(0.65+x_*)\le115 R(t)/R(0).
$$
Let $f,a$ denote fast and slow counts, $b=f+a$, $W_F$ fast kinetic energy, $J=3f$ and $P_{\rm tr}=3 W_F$. The populations start at zero and satisfy $f'=R-J$, $a'=J$ and $W_F'=Y-P_{\rm tr}$. The lower mean birth bound $Y\ge3560R$, monotonicity of $R$ and concavity give
$$
 W_F(t)\ge\frac{3560}{30}(1-e^{-30})tR(t)>118tR(t).
$$
Therefore
$$
 3500b(t)-\int_0^t P_{\rm tr}(s)\,ds
 =W_F(t)-\int_0^t(Y-3500R)>3tR(t)>0.0111t .\tag{K4}
$$
Equality holds at zero between the two inventories. Each event can release more than 3500 keV to the alpha. Part of this energy remains in flight until after the pulse. Depletion gives $Y\le Y(0)<3590(0.00652)$ and hence $W_F<7.81$.

## 6. The pressure controller

Choose a smooth radial slow-helium probability of mean $K=22.5$ supported in $K\le100$. Denote its mean $U$ by $U_A\le22.5$. For electrons choose two smooth radial probabilities $M_-,M_+$ of mean $U=13,31$ supported in $K<14,34$ respectively. A [direct calibration](../../PlasmaLean/Design/CircularMovingGraphRelProfileMix.lean) works for all three profiles. Put one nonnegative smooth bump near momentum zero and another on a thin spherical shell where the observable exceeds its target. Normalize and mix them to get the exact target. For electrons $U(K)=K(2m_e+K)/(2m_e+2K)$ exceeds the respective target already at $K=13.8,33$. The same argument for slow helium uses $K$ itself. The [chosen preparation](../../PlasmaLean/Design/CircularMovingGraphRelSharp.lean) therefore also obeys the looser electron cutoffs 24 and 55 used in the controller estimates.

Write $k_\pm$ for the two electron means of $K$. Then
$$
 1<\ell=(k_+-k_-)/18<1.09 .
$$
Indeed $K-U=K^2/(2(m_e+K))$ has mean at least $31^2/(2\cdot566)$ on the upper profile, exceeding the bound $24^2/(2\cdot510)$ on the lower one. Also $k_+\le31(1+55/1075)$ and $k_-\ge13$. On each mixture the kinetic mean is $k_-+\ell(u-13)$ where $u$ denotes the electron mean of $U$.

The combined launch fuel moment $U_f(0)$ per initial electron lies in $(22.49,22.5]$. Launch the unique electron mixture with $u_0=48-U_f(0)\in[25.5,25.51)$. The charged pressure is exactly $32J_0 n$. The true initial kinetic energy per electron is bounded by $22.5+25.51(1+55/1075)<49.316$. Charge 50 for absorbed preparation and record the difference as preparation loss.

Use $Y_U$ for the incoming event integral of the actual daughter $U$, including the angular average. Use $w$ for the fast $U$ inventory and $P_U=3w$ for its transfer rate. Thus $w'=Y_U-P_U$. For electrons set
$$
 u(t)=u_0+\int_0^t L_U(s)\,ds-w(t)-U_A a(t),\qquad
 u'=G_U=L_U-Y_U+P_U-U_A J .
$$
The total charged $U$ inventory is exactly 48. Since $w\le W_F$, $a\le b$ and $L_U\ge7.99R$, we have
$$
 16.74<25.5-7.81-14.51(0.0652)<u(t)
 \le25.51+181/40-w(t)=30.035-w(t).\tag{K5}
$$
In particular the mixture stays strictly positive. Its true electron kinetic mean $k_e=k_-+\ell(u-13)$ lies between 16.74 and 31.65 by the bound on $K/U$. The stipulated free–free closure evaluated at raw temperature $2k_e/3<22$ has loss $B_{\rm rad}<1.8$ per initial electron per second because the effective charge is $1+2b\le1.1304$. This uses the prescribed closure of N-469.

Deposit $22.5J$ into slow ash and $D_e=P_{\rm tr}-22.5J$ into the electrons. For the smooth switch $s$ of N-469, zero through 0 and one from 1, use
$$
 P_c=D_e-\ell G_U,\qquad C=(P_c-B_{\rm rad})s(P_c-B_{\rm rad})
$$
in global units per $n_*$. Check the switch on the candidate trajectory. In per-initial-electron units,
$$
 P_c=\ell(Y_U-L_U)+(P_{\rm tr}-\ell P_U)+(\ell U_A-22.5)J .
$$
Since $U/K=(2A+K)/(2A+2K)$ for alphas and $K\le6500$ at birth, $Y_U\ge3556R$. Also $L_U\le400R$, $P_U\le P_{\rm tr}<23.43$ and $J\le0.00652$ by the scalar count equation. Thus the global switch argument is bounded below by
$$
 N(P_c-B_{\rm rad})\ge0.9\big((3556-400)0.0037-0.09(23.43)
               -22.5(0.00652)-1.8\big)>1 .
$$
Hence $B_{\rm rad}+C=P_c$.

For electron density $g$ in momentum and local count $e$ use the relaxation source
$$
 \frac{D_e}{e(k_+-k_e)}(eM_+-g)
 +\frac{B_{\rm rad}+C}{e(k_e-k_-)}(eM_--g).
$$
The denominators use **true kinetic means**. This expression conserves number and has kinetic moment $D_e-B_{\rm rad}-C=\ell G_U$ on the proposed trajectory. It lies in the span of the same two profiles. Number and energy on this span determine its coefficients, so the specified mixture solves the full electron equation. There is no assumption about pressure closure for arbitrary distributions.

The [ten-second homogeneous ledger](../../PlasmaLean/Design/CircularMovingGraphRelPair.lean) quantifies the burden on the controller. Even before any cost of power conversion the [cooling integral](../../PlasmaLean/Design/CircularMovingGraphRelCooling.lean) satisfies $\int_0^{10} C(t)\,dt>143.42$ keV per initial electron in each region. This is an energy removal requirement. No equipment to carry it out is constructed here.

For the spatial problem compute all these moments locally before applying a single common activation to the entire vector and ledger. Retain the charged count and electron density conditions of [N-465, §2](circular-buffered-core.md). Replace the kinetic mean plateau by $k_-+2\le k_e\le k_+-0.6$, with support inside $(k_-+1,k_+-0.3)$. The reference lies strictly in the plateau since $k_e-k_->3.74$ and $k_+-k_e>0.9$. Its charged count is $N(2-b)$ and electron count is $N$. Use smooth extensions on inactive sets. The gain and all local coefficients are bounded where active, independently of the prospective outer momentum window.

Use the same multiplier $\chi(K)$ as in N-465 on the fast loss and on all fast transfer moments with rate 3, so $D_e\ge0$ also off the reference. Use the same outer cutoff on $g,e,k_e$ and the same preactivation data for $G_U$ and all powers. Gains have fixed intrinsic windows, and the kinetic moment in the controller is bounded on the active range. The positive production estimate in N-471 therefore holds before choosing the final outer window. Choose it equal to one through the proved cap. The charged count loss is $\Lambda R$ with zero net change of charge. The support and regularity arguments of §3 give the required compact product estimates. Here $|V|/\sqrt{1-|V|^2}=|p|/m$ and $DV$ is positive definite on every finite ball. All the conditions of N-471 hold, including for the inverse-cube angular law. The pressure controller uses only local data on the resulting solution. Its exact pressure identity was needed only on the homogeneous states.

## 7. Measurements, physical release and event counts

**Thermal floor.** Use the original velocity-based measurement in [N-468, §1](circular-spatial-performance.md). It is a temperature diagnostic. Pressure and true energy have their own equations. In each homogeneous region the fuel temperatures lie between $2\cdot17/3$ and $15/(1-0.1304)<17.25$. For each species the deficit between $U$ and $m|V|^2/2$ is $UK/(m+K)$. For the thermal ions taken together it is bounded per initial electron by $48\cdot200/1875000$. For the two electron profiles use the actual upper cutoffs and put
$$
 d_-=\frac{13\cdot14}{510+14},\quad d_+=\frac{31\cdot34}{510+34},\qquad
 d(u)=d_-+(d_+-d_-)(u-13)/18 .
$$
Mixing gives the electron deficit bound $d(u)$ with $0<d'<1$. The same fast inventory $w$ reduces both the thermal inventory and the upper bound on $u$ in (K5). Keeping that dependence gives
$$
 \begin{aligned}
 T_e&\ge\tfrac23(u-d(u))>\tfrac23(16.74-d(16.74))>10.43,\\
 W_{\rm vel}&\ge48-w-d(30.035-w)-48\cdot 200/1875000\\
 &>48-7.81-d(30.035-7.81)-48\cdot 200/1875000>38.95 .
 \end{aligned}\tag{K6}
$$
There is also a tighter upper bound. On $[0,10]$ we have $0.4+1.2t<3556(0.0037)\le Y_U$, so $0.4t$ is a subsolution for $w$. The accumulated loss of $U$ is at most $181t/400$. Hence $u<25.51+(181/400-0.4)t\le26.035$ and $T_e\le2u/3<18.2$. The measured thermal inventory includes both fuels, electrons and slow helium. The neutral launch gives fuel counts above $0.4348$ per initial electron through ten seconds, and electron count one.

**Release and number balance.** [The kernel](../../PlasmaLean/Kernel/Fusion.lean) uses exactly 17589 keV per event. [The contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean) divides reported release by this value to recover both fuel losses. Hence feeding the true $Q$ into this field would overcount consumption by a factor $Q/17589$. Positive burn makes the resulting equality false at every scale.

Fix the measurement convention in advance. Write $[a]_r=J_0n_*\int_{U_r}\Lambda a\,dx$ for an energy rate. Report
$$
 {\cal P}_{\rm event}=[17589R]_r,\qquad
 {\cal P}_{\rm phys}=[QR]_r={\cal P}_{\rm event}+[(Q-17589)R]_r.
$$
The first is the calibrated event output used for the exact count, the prefix credit and a conservative gain. Keep the whole second quantity in the physical ledger. Equivalently, a specification using literal release needs an event divisor $QJ_0$ and deposition fraction $3500/Q$. There is no additional fuel source or loss of physical energy.

**Kinetic energy measurements.** Keep the cube-centered physical velocity formula of N-468 with the corrections of [N-471, §11](circular-maxwell-continuation.md). In particular
$$
 \mathcal X_r=\sum_{\rm thermal}\int_{U_r}\int(K-m|V|^2/2) f\,dp\,dx
$$
in consistent physical units is already extensive on the homogeneous cells. Subtract it and the directed-velocity correction $\mathcal D_r$ from thermal lab energy. Use
$$
 \mathrm{otherLoss}_r=[L_f+C]_r+\Phi_{{\rm th},r}
   -\int_{U_r}E\cdot J_{\rm th}\,dx
      +\dot{\mathcal D}_r+\dot{\mathcal X}_r .
$$
Use $[P_{\rm tr}]_r$ for deposited power and $[B_{\rm rad}]_r$ for radiation. The fuel term uses kinetic loss. The three lab source powers before common activation, for thermal particles, fast helium and neutrons, are respectively
$$
 P_{\rm tr}-L_f-B_{\rm rad}-C,\qquad Y-P_{\rm tr},\qquad Q R+L_f-Y .
$$
After restoring the corrections, including Maxwell energy and summing, the full-device total increases at rate $[Q R-B_{\rm rad}-C]_1$. The coil work vanishes by causal separation. The signed thermal and species fluxes arise from the same Maxwell solution, with all prefix equations as in N-471. Free neutrons, removed heat and the preparation loss receive no electrical credit.

**Spatial comparison.** Use N-471 on the common winding with these data. In units $c=1$ the disturbed region at time $t$ lies within distance $t$ of a sheet. Its volume, even enlarged by a fixed cube diameter, is $O_S(L^2)$. Uniform phase and momentum bounds control the discrepancy on that entire set. Elsewhere the occupied plasma agrees exactly with the radial states. The error in each of the occupied source powers is therefore at most $C_S L^2$ uniformly in time. With $C_0$ the actual enclosing initial electron count, (K4) gives a deposition reserve of at least $J_0 C_0 t(0.0111-C_S'/L)$ on every prefix. The gain error in (K3) is $O_S(L^{-1})$. Thus the calibrated gain and the larger physical gain both exceed 16 eventually.

For the remaining comparisons charge the empty measuring extension of volume $O(L^{8/3})$. The core cuts up to half the inner volume and their cubes are untouched for all large $L$. Beyond that threshold the design count is bounded below by a fixed positive multiple of $L^3$. Thus (K6) and the count margins prove the floors on every cut. On the annular observations the minimum volume has order $L^{11/4}$ and both errors divided by volume vanish uniformly. The ideal means are zero and the limiting mixtures have particle-weighted temperatures. The positive lower bounds on density permit centering and division without losing the strict temperature margins at the edge or in the core. With the prescribed thermal isolation, no incident particle or wave can reach the ideal wall in the stipulated time. As in N-470 this realizes the formal operating limits only under the assumed cooling and material model.

## 8. Checks and limitations

Run the rational calculation from the repository root.

```sh
python3 -B scripts/circular/check_rel_burn.py
```

For (K2) it uses exact fractions, outward rounding of square roots and reciprocal Taylor bounds on the exponential. It refuses to run if assertions are disabled. An independent check with 64 and 128 panels per keV and directed repeated squaring of the elementary exponential bounds gave stronger margins. The stated theorem uses only the 32-panel certificate.


**Scope of the Lean proof.** The [joint theorem](../../PlasmaLean/Design/CircularMovingGraphRelKineticWall.lean) chooses one preparation, the winding and wall and both homogeneous solutions for every coefficient in $[52000,52002]$. The [six weak equations](../../PlasmaLean/Design/CircularMovingGraphRelStationaryVlasov.lean) use one magnetic field and allow separate angular rates. The fuel losses, outgoing products, transfer and control use one event process. [Charge](../../PlasmaLean/Design/CircularMovingGraphRelStationarySystem.lean), [stress](../../PlasmaLean/Design/CircularMovingGraphRelStationaryStress.lean) and [source energy](../../PlasmaLean/Design/CircularMovingGraphRelStationaryEnergy.lean) are checked on that process. The [calibrated event count](../../PlasmaLean/Design/CircularMovingGraphRelEventGain.lean) and physical energy release have different roles.

For the spatial implication, [the test](../../PlasmaLean/Design/CircularMovingGraphCutSITest.lean) fixes one family of measurement regions before choosing a solution. The [reduction](../../PlasmaLean/Design/CircularMovingGraphCutSISpatial.lean) uses the SI kinetic laws for the four thermal species, bounded source powers, the source moments, a common cap bound, the Gauss law including fast helium, initial agreement, and homogeneous phase laws and release and transfer rates away from the sheets with exterior vacuum. It yields the measured history on every sufficiently large dilation under the plant assumption. A proof in Lean of existence of the spatial solution with these properties still requires the nonlinear part of N-471.
