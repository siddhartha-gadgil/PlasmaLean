# Growing Gaussian pulses with full grounded Poisson and first-exit heat

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-464` |
| Title | Growing Gaussian pulses with full grounded Poisson and first-exit heat |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-10`, `Q-43` |
| Depends on | [N-459](circular-absorbing-vpfp.md), sections 7–9, for the interacting gas and selected populations. [N-463](circular-reacting-poisson.md), section 4, for the determinant method. |
| Dependency requirement | The field is the full Dirichlet solution on a dilated vessel. There are no local reactions in sections 1–6. |
| Produces | Absolute species work and cumulative internal first-exit heat bounds for a growing time, and improved exponents for the reacting estimate at fixed time |
| Difficulty | Research. Short time intervals balance time-face costs and the field term in the tensor divergence |
| Status | Informal mathematical proof |
| Lean evidence | [Scalar estimates](../../PlasmaLean/Design/CircularMovingGraphWorkShort.lean) and [tensor determinant](../../PlasmaLean/Design/CircularMovingGraphSerreTensor.lean). The analytic hypotheses and the limiting kinetic equation are not verified in Lean. |
| Audit evidence | Checked the powers, fixed-size integrability, endpoint terms, entropy inputs and the distinction between tagged and exterior loss |
| Last updated | 2026-12-27 |

## Question

How long can a neutral launch with genuine Gaussian tails be followed while retaining small absolute work and first-exit heat? The estimates below apply directly to the full Poisson solutions of [N-459](circular-absorbing-vpfp.md). Time subdivision restricts a limiting solution to subintervals. No evolution rule or physical parameter depends on that subdivision. Sections 1–6 concern nonreacting particles. Section 7 explains which parts apply to a reacting pulse.

## 1. Statement and input estimates

Use the piecewise neutral Gaussian launch of N-459 Theorem 2, allowing pressure jumps and vacuum cells, in the dilates $D_L=LD$. Let $U_L=LU$ be any fixed smooth selected subregion as in Theorem 3, with $U\Subset D$. Write $m_U=L^{-3}\sum_s G_s(\Gamma^{U_L}_S)$ for the $m_A$ in that theorem. The bulk fields solve $-\epsilon\Delta\phi=\rho_c$ with zero Dirichlet trace and $E=-\nabla\phi$. Use the bounded magnetic family $\sup_L\|B_L\|_\infty<\infty$. For angular species take the hypotheses of Theorem 2 and (E0). All species constants and Gaussian temperatures are fixed.

Write
$$
 T_*=\max(1,S),\quad a=3\log L,\quad
 \sigma=T_*^\kappa/L,\quad A=L^2a^2 T_*^\kappa,\quad
 M=\max(1,\max_s\|f_s\|_{L^\infty_{t,x,v}}).
$$
Here $\kappa=4/5$ when an angular species is present and $1/2$ for all OU. More generally, if each angular species satisfies $\nu_s(r)\ge c_s(1+r)^{-b}$ with $0\le b\le3$, one can use $\kappa=(b+1)/(b+2)$. Suppose $S\ge S_0>0$ and $a^2\sigma=o(1)$. Theorem 1 of N-459 gives $M\le C\exp(3\gamma_{\max} S)$, with $\gamma_s=0$ for angular species. All constants in sections 1–6 are independent of $L,S,M$, allowing dependence on $S_0$, the reference data and $U$.

The following bounds hold, with $r=|v|$ and $e_s=m_sr^2/2$,
$$
 \begin{aligned}
 \mathcal W&:=\sum_s\int_0^S\int_{D_L\times\mathbb R^3}|E|\,r f_s\,dx\,dv\,dt
       \le C S M^{5/7} A^{10/7},\\
 \mathcal H_U&:=\sum_s\int_{\Gamma^{U_L}_S}e_s\,dG_s
       \le C\big(A+\gamma_{\max} S A/a+\mathcal W\big),\\
 m_U&\le C a\sigma,\qquad
 L^{-3}\sum_s\int_{\Gamma^{D_L}_S}e_s\,dF_s\le C a^2\sigma .
 \end{aligned}\tag{G1}
$$
In particular
$$
 L^{-3}(\mathcal W+\mathcal H_U)
   \le C M^{5/7} a^{20/7} L^{-1/7} T_*^{1+10\kappa/7}.
 \tag{G2}
$$
The work takes absolute values even inside the velocity integral. Hence it controls each species separately, all dominated tags, each measurable subregion, and each time prefix. The bound on the heat counts the full kinetic energy at the first exit of the selected particles. Constants for a finite list of selected regions can be taken uniform by taking their maximum.

For all angular species $M=O(1)$, so (G2) tends to zero whenever $a^{20}T_*^{7+10\kappa}=o(L)$. At $S=\tau L^p$ this holds for $p<1/15$ under the inverse-cube lower bound, or $p<1/12$ under a uniform positive lower bound. If an OU species is present, the available bound on $M$ suffices for fixed $S$, for $S=o(\log L)$, and even for $S=\tau\log L$ with $15\gamma_{\max}\tau<1$. More generally it suffices that $M^5 a^{20}T_*^{7+10\kappa}=o(L)$.

### Uniformity of the entropy and label inputs

The specific consequences of (20) and (T2) used here are
$$
 \begin{aligned}
 \sup_t\left(\|E(t)\|_2^2+
   \sum_s\mathcal H(f_s(t)\mid M_s^{\rm loc}\,dx\,dv)\right)
      +\sum_s\int_{\Gamma^{D_L}_S} e_s\,dF_s&\le C A,\\
 \sum_s G_s(\Gamma^{U_L}_S)&\le C A/a .
 \end{aligned}\tag{G3}
$$
The original power-law statement extends to the schedules here by the same inequalities. In (21)–(25) take the strip fraction $\alpha=K a\sigma$. When an angular species is present set the splitting speed $R'=T_*^{1/(b+2)}$. In (25) use $(R')^b$ in place of $(R')^3$, with the entropy test $c r^2\mathbf1_{r\le R'}/((R')^b\nu_s(r))$. The test is bounded above by a small multiple of $r^2$, and $e^w-1\le w e^w$ integrates against the strip reference to at most $C\alpha L^3/(R')^b$. Then both $\sqrt S(R')^{b/2}/L$ and $S/(LR')$ are bounded by $\sigma$, and the OU contribution has the same bound. In the all-OU case $\sqrt S/L\le\sigma$ alone is needed. Also $L^{-2}+(S/L)e^{-a}=O(\sigma)$ since $T_*^\kappa=o(L)$ and $\kappa\ge1/2$. Consequently (21) absorbs the strip term exactly as before, yielding (20). Repeating the strip estimate with the two label actions gives (T6), and (T7)–(T9) give the asserted $m_U$ bound. In particular there is no hidden $S$-dependent compactness constant in (G3).

## 2. Gaussian tails, bounded speeds and a first integrability check

Choose $R_0=C_0\sqrt{\log L}$ with $C_0$ sufficiently large for every species. Denote the launch by $f_s^0$. By entropy duality (5) with $w=c r^2\mathbf1_{r>R_0}$, $c>0$ smaller than every Gaussian exponent, we have
$$
 \sup_t\int_{D_L\times\{r>R_0\}}r^2 f_s(t)\,dx\,dv
      \le C(A+L^3e^{-c'R_0^2})\le C A.
 \tag{G4}
$$
Choose $C_0$ so the exponential remainder, also for the initial first and second moments, is at most one. The bulk reference is uniformly bounded. Uniform convexity of $u\log u$ on $[0,C M]$ gives
$$
 \sup_t\|f_s(t)-f_s^0\|_{L^2_{x,v}}\le C M^{1/2} A^{1/2}.
 \tag{G5}
$$
Indeed the curvature on the positive interval is at least $1/(CM)$, the inequality extends to zero by continuity, and $\|M_s^{\rm loc}-f_s^0\|_2\le C L^{-1/2}$ because the discrepancy for large $L$ is $L^{-2}P_s$ in empty components only.

The launch charge vanishes exactly after integration in velocity. The part through $R_0$ therefore satisfies
$$
 \left\|\sum_s q_s\int_{r\le R_0} f_s(t)\,dv\right\|_2
 \le C M^{1/2}R_0^{3/2} A^{1/2}+ C L^{3/2}e^{-c'R_0^2}
 \tag{G6}
$$
by Cauchy–Schwarz in velocity and the missing Maxwellian tails. For $u_{s,\rm lo}=\int_{r\le R_0} r f_s\,dv$ the analogous bound is
$$
 \|u_{s,\rm lo}(t)\|_2\le C L^{3/2}+C M^{1/2}R_0^{5/2}A^{1/2}.
 \tag{G7}
$$
Its launch contribution is nonzero because $r$ is unsigned. For the vector current at these speeds radiality eliminates that contribution entirely.

For $R\ge R_0$ put $n_{s,R}=\int_{r>R} f_s\,dv$ and $u_{s,R}=\int_{r>R} r f_s\,dv$. At every time the velocity interpolation inequalities and (G4) yield
$$
 \begin{aligned}
 \|n_{s,R}\|_1&\le C A/R^2,\qquad
 \|n_{s,R}\|_{5/3}\le C M^{2/5}A^{3/5},\\
 \|n_{s,R}\|_{6/5}&\le C M^{1/6}A^{5/6} R^{-7/6},\qquad
 \|u_{s,R}\|_{5/4}\le C M^{1/5} A^{4/5}.
 \end{aligned}\tag{G8}
$$
For the pointwise number or first moment, split at an auxiliary speed $w>0$ to bound the moment of order $j=0,1$ by $C M w^{3+j}+w^{j-2}\int_{r>R}r^2 f_s\,dv$. Optimize $w$ and integrate. The $6/5$ norm follows by interpolation with weights $7/12,5/12$ between $1$ and $5/3$.

We use the Dirichlet inverse $W^{-1,p}\to W^{1,p}_0$ on bounded $C^1$ domains, for example [Shen and Wallace, Theorem 5.1, p. 14](https://arxiv.org/pdf/2209.00192#page=14). At fixed $L,S$, all species densities lie in $L^\infty_t L^{3/2}_x$ by (G8) and the bounded-speed part. Taking $p=3$ and $W^{1,3/2}_0\hookrightarrow L^3$ shows that $\int |E|\rho_s\,dx\,dt<\infty$ without the next estimates. Taking $p=6$ on $D$ and using $W^{1,6/5}_0\hookrightarrow L^2$ gives
$$
 \|E(t)\|_{L^6(D_L)}\le C\|\rho_c(t)\|_{L^2(D_L)}
 \tag{G9}
$$
whenever the right side is finite. Indeed for $\Phi(y)=\phi(Ly)$ both $\|\nabla_y\Phi\|_6$ and $\|L^2\rho_c(L\cdot)\|_2$ gain the same factor $L^{1/2}$ over the respective physical norms. Dirichlet uniqueness identifies these solutions with the energy solution.

## 3. Space-time tensors on short intervals

Fix a species and an interval $I=[t_0,t_1]\subset[0,S]$ of length $h>0$. For $R\ge R_0$ choose $\chi_R$ smooth radial, zero through $R$, one from $2R$, taking values in $[0,1]$, with derivatives of orders $1,2$ bounded by $C/R,C/R^2$. In coordinates $z=R(t-t_0)$, set
$$
 b_R=(1,v/R)^\top,\qquad
 \mathbb T(z,x)=\int \chi_R(v) f_s(t_0+z/R,x,v)\,b_R b_R^\top\,dv
 \quad\text{on }(0,Rh)\times D_L,
$$
and extend by zero to $\mathbb R^4$. The tensor is symmetric positive semidefinite and integrable.

Its row divergence in $\mathbb R^4$ is a finite vector measure with
$$
 D_I:=\|\operatorname{Div}\mathbb T\|_{\mathcal M}
 \le C\left(\frac A{R^2}+\frac{hA}{R}
       +\frac1R\int_I\int_{D_L}|E| n_{s,R}\,dx\,dt\right).
 \tag{G10}
$$
Here are details for the zero extension. Take the difference of (3) at $t_1,t_0$, using each velocity factor $\chi_R b_{R,i}$ times $\zeta(R(t-t_0),x)$, with $\zeta$ smooth and compactly supported in the full four-dimensional space. The derivative of the last factor under free transport is $R b_R\cdot\nabla_{z,x}\zeta$, accounting exactly for $dz=R\,dt$. Temporarily add a radial outer cutoff equal to one through $N$ and zero beyond $2N$, $N>2R$. The resulting bounds are uniform in $N$.

* At both time slices and on the vessel boundary the weight is at most $C r^2/R^2$ on $r>R$. This costs $CA/R^2$ by (G3)–(G4). The wall measure has no time atoms.
* The velocity gradient of the weight is bounded by $C/R$ on $r>R$ including the outer cutoff. The electric term is integrable by the first integrability check above. The magnetic derivative acts only on $v/R$ and costs at most $ChA/R^2$.
* For an angular species the angular generator is zero on the first component and gives $-2\nu_s(r)\chi_R v/R$ on the last three, with the outer cutoff retained. By (E0) the cost is at most $ChA/R$.
* For OU species, the velocity Laplacian of the weight is bounded by $C/R^2$ and the drift derivative by $Cr/R$ on $r>R$. The combined contribution is at most $ChA/R^2$.

The streaming term uses the second moment only. Dominated convergence removes the auxiliary cutoff on every term and the resulting bound against $\|\zeta\|_\infty$ proves (G10).

In four dimensions [Serre, Theorem 2.3, inequality (11), p. 12](https://arxiv.org/pdf/1705.00331#page=12) implies
$$
 \int_{\mathbb R^4}(\det\mathbb T)^{1/3}\,dz\,dx\le C D_I^{4/3}.
 \tag{G11}
$$
Convolve the zero extension in all four coordinates with a smooth compactly supported nonnegative approximate identity. Apply (11) on a larger ball containing its support strictly inside, where the outer normal trace vanishes. The divergence norm can only decrease. Almost-everywhere convergence and Fatou imply (G11) without imposing prior $L^{4/3}$ regularity on $\mathbb T$. Convexity is used only for this larger ball.

At positive $n=\int\chi_R f_s\,dv$ the velocity covariance $C_v$ of the normalized cut distribution is positive definite, since it has a density. Centering the last three coordinates gives $\det\mathbb T=n^4 R^{-6}\det C_v$. The ellipsoid $(v-\bar v)^\top C_v^{-1}(v-\bar v)\le6$ contains at least half the mass since the mean of this quadratic form is three. Its volume is $C\sqrt{\det C_v}$, so $n\le C M\sqrt{\det C_v}$. Thus $(\det\mathbb T)^{1/3}\ge c M^{-2/3}n^2/R^2$, including at vacuum. Combining this with (G11), $n\ge n_{s,2R}$ and $dz=R\,dt$ gives
$$
 \|n_{s,2R}\|_{L^2(I\times D_L)}\le C M^{1/3}R^{1/2}D_I^{2/3}.
 \tag{G12}
$$

## 4. Balancing the interval length and the velocity threshold

Write $Y_I=h^{-1/2}\|\rho_c\|_{L^2(I\times D_L)}$. This is finite at each fixed $L,S$ by (G10)–(G12) with $R=R_0$ and the bounded phase density on the remaining speeds. We may therefore use (G9) in (G10). By (G8) and time Cauchy–Schwarz,
$$
 D_I\le C\left(A/R^2+h A/R+
        h M^{1/6}A^{5/6}R^{-13/6}Y_I\right).
 \tag{G13}
$$
For the intermediate density $n=\int_{R_0<r\le 2R} f_s\,dv$, its pointwise bound $CMR^3$ and (G8) imply $\int_{D_L}n^2\le C M A R$ by writing $n^2=n^{5/3}n^{1/3}$. When $R\ge R_0^3$ the same squared bound covers (G6). Hence
$$
 Y_I\le C M^{1/2}(A R)^{1/2}
       +C h^{-1/2}\sum_s\|n_{s,2R}\|_{L^2(I\times D_L)} .
$$
Insert (G12) and (G13) to obtain
$$
 \begin{aligned}
 Y_I\le C\big(&M^{1/2}A^{1/2}R^{1/2}
      + M^{1/3} h^{-1/2} A^{2/3}R^{-5/6}
      + M^{1/3} h^{1/6} A^{2/3}R^{-1/6}\\
      &+ M^{4/9} h^{1/6} A^{5/9}R^{-17/18}Y_I^{2/3}\big).
 \end{aligned}\tag{G14}
$$
Young absorbs the last term into $Y_I/2$ at the cost
$C M^{4/3} h^{1/2} A^{5/3}R^{-17/6}$. Choose
$$
 R=M^{1/7} A^{2/7},\qquad h_*=M^{-5/7} A^{-3/7}.
 \tag{G15}
$$
We have $R\ge R_0^3$ for sufficiently large $L$. Partition $[0,S]$ into $\lceil S/h_*\rceil$ equal intervals, whose lengths satisfy $h_*/2\le h\le h_*$ as soon as $h_*\le S_0$. The first two terms in (G14) and the cost of absorption are all of order $M^{4/7} A^{9/14}$. The third term is smaller, as its ratio to the second is $(hR)^{2/3}\le1$. Thus for every such interval
$$
 Y_I+h^{-1/2}\|E\|_{L^2(I;L^6(D_L))}
   \le C M^{4/7} A^{9/14}.
 \tag{G16}
$$
Here (G9) is used again. No time differentiability of $E$ enters. The endpoint contributions on each interval were retained in (G10).

There is a useful check on these exponents. The weighted geometric mean of the first term in (G14), the second term and the Young cost, with respective weights $11/14,3/28,3/28$, is exactly $M^{4/7} A^{9/14}$, independent of $h,R$. Thus this choice is optimal for the displayed upper-bound expression up to constants. Further improvements would have to change an estimate in the argument.

## 5. Absolute work and heat at selected exits

For the high-speed part use (G8) at $R_0$ and interpolate between $L^2_x$ and $L^6_x$ with weights $1/10,9/10$. Then (G3) and (G16) give
$$
 \begin{aligned}
 \int_I\int_{D_L}|E|\,u_{s,R_0}\,dx\,dt
 &\le C M^{1/5} A^{4/5}\int_I\|E(t)\|_5\,dt\\
 &\le C h M^{1/5} A^{4/5+1/20}
                     \big(M^{4/7}A^{9/14}\big)^{9/10}
  = C h M^{5/7} A^{10/7}.
 \end{aligned}\tag{G17}
$$
Summing these bounds costs exactly the factor $S$. For the low speeds (G3) and (G7) give
$$
 \int_0^S\int_{D_L}|E|\,u_{s,\rm lo}\,dx\,dt
 \le C S \big(L^{3/2}A^{1/2}+M^{1/2} R_0^{5/2} A\big)
 \le C S M^{5/7} A^{10/7}
$$
since $A\ge L^2$ eventually. This proves the first bound of (G1).

For the selected population $g_s$ of Theorem 3, $0\le g_s\le f_s$ on $U_L$ and the electric field is unchanged. Exits through speed $2R_0$ contribute at most $C R_0^2 L^3m_U\le C A$. Take a smooth nondecreasing radial cutoff $\zeta$ zero through one and equal to one from two, and put $w(v)=e_s(v)\zeta(r/R_0)$. Its integral against the exit measure bounds the remaining exit energy from above, since it equals $e_s$ on $r\ge 2R_0$. The gradient is bounded by $Cr\mathbf1_{r>R_0}$, and the magnetic and angular terms vanish. For OU, $-v\cdot\nabla w\le0$, and $|\Delta_v w|\le C\mathbf1_{r>R_0}$. Therefore its positive bath contribution is at most $C\gamma_s S A/R_0^2$ by (G4).

To justify the test at a fixed prefix, first multiply $w$ by a smooth radial outer cutoff at $N>2R_0$. Drop the nonnegative terminal term. The gradients of these products are uniformly bounded by $Cr\mathbf1_{r>R_0}$ and Laplacians by $C\mathbf1_{r>R_0}$. The drift derivatives are bounded by $Cr^2\mathbf1_{r>R_0}$, integrable by (G4). Hence dominated convergence for the bulk terms, (G17) for the electric term, and Fatou on the nonnegative exit measure yield
$$
 \int_{\Gamma^{U_L}_t} w\,dG_s
 \le \int_{U_L\times\mathbb R^3} w f_s^0\,dx\,dv
     + C\mathcal W+C\gamma_s S A/R_0^2.
 \tag{G18}
$$
The initial term is bounded by one after increasing $C_0$. In the drift term the sign is used only after removal of the outer cutoff. Combining the two ranges gives (G1), hence (G2). The same proof applies to each selected region independently. The exit mass input is essential here, as domination of the volume densities alone gives no comparison between outgoing measures on different surfaces.

## 6. Species inventories and scope

N-459 (26) gives
$$
 \sup_t\int_{D_L\times\mathbb R^3}(1+e_s)|f_s(t)-f_s^0|\,dx\,dv
       \le C L^{3/2}\sqrt A .
$$
On $U_L$ the mass of $f_s(t)-g_s(t)\ge0$ is bounded by $C A/a$ by (T7)–(T8) and (G3). Its energy is at most $C R_0^2 A/a+C A\le C A$ by (G4). Thus the same weighted inventory bound holds for the selected population relative to the restricted launch, since $A=o(L^3)$. In particular, for $z=f_s$ on $D_L$ or $z=g_s$ on $U_L$,
$$
 \int_0^S\int |b_s^{\rm bath}[z]|\,dx\,dt
   \le C\gamma_s S L^{3/2}\sqrt A .
$$
Indeed the equilibrium launch makes $3T\rho_s-2k_s$ vanish pointwise. This last term vanishes after volume normalization throughout the logarithmic OU regimes above.

The exact energy laws (E2)–(E3) apply at every prefix. For example, for a time-independent smooth $\xi$ on the closure of the relevant region with $\|\xi\|_\infty\le1$, the net kinetic flux of one species satisfies
$$
 \left|\int_0^t\int \mathcal P_s[z]\cdot\nabla\xi\,dx\,dt'\right|
 \le C\big((1+\gamma_s S)L^{3/2}\sqrt A
      + A+\gamma_{\max} S A/a+\mathcal W\big).
$$
This follows by moving the inventory, exit, work and bath terms in (E2) to the opposite side. The right side is uniform in these tests and prefixes. Smooth approximations to an indicator give a net transport functional defined by the other terms in that identity whenever the boundary values and interior limits converge almost everywhere for their respective measures. In particular take tests with zero wall trace for internal surfaces, as in N-463, section 6. No claim of an absolute kinetic trace through every interior surface is needed.

The argument bounds volume-normalized cumulative quantities. It gives neither an essential supremum of wall heat per area and time nor pointwise core density or temperature. The OU limitation arises from the exponential maximum principle used here. For angular species, pulses proportional to $L$ remain outside (G2). In particular, the $p$ threshold of this proof gives no counterexample to small transport at larger exponents. Reaction terms, a changing launch temperature, and orbit confinement for infinite time are outside these hypotheses.

## 7. Improvement for reacting launches at fixed duration

Apply sections 3–5 instead to [N-463](circular-reacting-poisson.md) with (D4), a fixed $S>0$ and compact reference and local reaction windows. Use
$$
 A=L^2+D_{\rm in},\qquad R_0=2r_0,\qquad M\le C_S .
$$
Now (D3) supplies the field and phase-density bounds, the wall and high-speed energies and the square discrepancy, replacing (G3)–(G5) by comparison with the evolving radial profiles. Neutrality at every time and absence of a reference tail give (G6), and the profiles have uniformly bounded first moments for (G7). The constants in (G8)–(G9) are unchanged up to fixed factors. In (G10) the added reaction term vanishes on the support of the high-speed test. No reaction entropy or uniformity in $S$ is needed. Thus (G16) and (G17) give
$$
 \|\rho_c\|_{L^2_{t,x}}+\|E\|_{L^2_t L^6_x}\le C_S A^{9/14},
 \qquad
 \mathcal W \le C_S A^{10/7}.
 \tag{G19}
$$
For bounded $A$ enlarge the constants and use (D17)–(D18). In the first-exit argument of N-463, the kinetic weight vanishes on the reaction windows, including for selected gains. Consequently each bound in (D5) holds with $A^{10/7}$ in place of $A^{583/400}$. This uses the actual heat of the absorbing selection, including its possibly nonzero initial high-speed energy for perturbed launches. The same improvement holds for the signed individual kinetic flux in section 6 there.

In particular, after normalization by $L^3$ the absolute work and first-exit heat are $O_S(L^{-1/7})$ when $D_{\rm in}=O(L^2)$, and vanish for $A=o(L^{21/10})$. The outer-wall and inventory estimates of (D3) are unchanged. The time dependence of the comparison in N-463 precludes inferring the growing duration of section 1 for a reacting burn.
