# First-exit heat, electrical work and core temperatures for a projected Poisson field

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-460` |
| Title | First-exit heat, electrical work and core temperatures for a projected Poisson field |
| Kind | proof |
| Addresses | `Q-43`, `Q-22`, `G-2`, `G-7`, `G-10` |
| Depends on | [N-459](circular-absorbing-vpfp.md), sections 1–9 |
| Dependency requirement | The split solutions of Theorems 1 and 3, their moment inequalities and convergence of the fixed finite modes. These results are informal. |
| Produces | Absolute bounds on species work, cumulative energy at internal first contact, lower density and centered temperature in an angular core, and a peak incident charged heat estimate on long pulses under additional regularity |
| Difficulty | Research. The angular current estimate loses three powers of speed and each species can exchange energy with the others. |
| Status | proof-ready for fixed smooth electric modes |
| Lean evidence | See the scope of the compiled component results in the final section. |
| Audit evidence | Independent mathematical scrutiny of the work estimate and the short-pulse corollary. A second review checked the reversed flights and identified the need to address smoothing at the wall. The approximation argument below resolves that issue. |
| Last updated | 2026-12-27 |

Follow-up [N-461](circular-reacting-kinetics.md) treats reacting profiles on a fixed finite interval.

## Purpose and scope

In [N-459](circular-absorbing-vpfp.md), small **net** energy transfer through a surface can hide individual particles crossing it with high kinetic energies. It can also hide transfers between species. Here we control the nonnegative first-exit energy and the integral of the absolute value of electrical power for each species, then derive local temperature estimates. The common electric field is computed at every time from the entire population using a prescribed finite-dimensional test space.

Throughout, a numbered equation without a letter refers to N-459, and references to sections 1–9 are to that note. Species temperatures are in energy units. The magnetic field can have jumps across the initial pressure interfaces. We require local smoothness of the magnetic field for the long-pulse core and peak estimates. These are kinetic estimates on a prescribed magnetic field. The equations do not include fusion, induction or a material response.

## Individual work and first-exit heat for a common projected Poisson field

This result addresses Q-43 for the finite-mode version of (1) with the original permittivity and no screening term. It allows the pulse $S=\tau L$, the jumps in launch pressure of Theorem 2, and an arbitrary uniformly bounded magnetic family. The constants depend on the mode space. Passing to full Poisson feedback with bounds uniform in that space remains open.

### Statement and scaling

Use the launch and collision laws of Theorem 2, with $\sup_L\|B_L\|_\infty<\infty$. No upper growth restriction at high speed is needed for angular frequencies here. Fix independent smooth grounded modes $\psi_1,\ldots,\psi_n$ on the reference vessel, extending smoothly across its boundary, and take their dilates $\psi_i(x/L)$ on $D_L$. Put $a_i(y)=-\nabla\psi_i(y)$, $a_\xi=\sum_i\xi_i a_i$ and $b_s(y)=b_{s\ell}$ on the reference cell $C_\ell$ in the launch partition. Assume
$$
 \int_D \left(\sum_s q_s^2 b_s(y)\right)|a_\xi(y)|^2\,dy>0
 \quad\text{for every }\xi\ne0.
 \tag{W1}
$$
This says that no nonzero mode combination has zero electric field throughout the initially charged-species support. A cell containing oppositely charged species can be neutral and satisfy this observation condition. For example, one can take arbitrary independent smooth modes compactly supported in a single cell containing charged species. There is no requirement that the modes vanish in the empty cells.

Write $S=\tau L^p$ with fixed $\tau>0$. Take $0<p<2$ for either collision law or a mixture. Fix $\delta=(1-p/2)/2>0$ and a velocity weight exponent $D_0>\max(10,10/\delta)$. Define
$$
 a=3\log L,\qquad \sigma=\sqrt S/L,\qquad
 \Lambda=a^2\sigma,\qquad
 \alpha=K a\sigma
$$
for a sufficiently large fixed $K$. In this argument the scales $\sigma,\alpha$ replace those in section 7. Use the normalization $d\bar x=L^{-3}dx$, including for integration over a subregion. Exit measures will be divided explicitly by $L^3$.

**Theorem.** For the joint splitting solutions of Theorems 1 and 3, and each fixed internal region $A_L=LA$ as there,
$$
 \begin{aligned}
 H_*+d+k+d_2+\int_0^S\|E(t)\|_{L^\infty(D_L)}^2\,dt
    &\le C\Lambda,\\
 m+m_A+\sup_{t\le S}L^{-3}\sum_{s,i}|N_{si}(t)-N_{si}(0)|
    &\le C a\sigma,\\
 \sum_s\int_0^S\!\int_{D_L}|q_s|\,|E|
             \big(|j_s[f_s]|+|j_s[g_s]|\big)\,d\bar x\,dt
    &\le C\Lambda,\\
 L^{-3}\sum_s\int_{\Gamma^{A_L}_S} e_s(v)\,dG_s
    &\le C\Lambda .
 \end{aligned}
 \tag{W2}
$$
The selected densities are extended by zero outside $A_L$. The notation for the energies, actions and losses is that of sections 7–8. The work bound controls the integral of the absolute value of each species' local electrical power $q_s E\cdot j_s$, and hence all signed subregion and subinterval work integrals. The velocity average defining the current precedes the absolute value. The heat bound is a nonnegative cumulative first-exit bound, so it applies to every prefix. It is fractional for each species with positive initial energy in $A_L$. For $S=\tau L$ the normalized work and first-exit heat are $O_\tau((\log L)^2/\sqrt L)$. The theorem includes a mixture of OU and angular species.

We first prove a velocity moment estimate conditional on a bound for the integrated squared electric field. We then recover this field bound from a momentum equation tested on the same finite modes. The proof uses the specific approximations of sections 3–6 only for the angular velocity estimate.

### A weighted estimate for angular scattering

Write
$$
 \phi(t,x)=L\sum_i e_i(t)\psi_i(x/L),\quad
 E(t,x)=a_{e(t)}(x/L),\quad X(t)=\int_0^t |e(t')|^2\,dt'.
$$
Here $e(t)$ is the vector of field coefficients, distinct from $e_s(v)$, the kinetic energy. The scaled Gram matrix $G_{ij}=\epsilon\int_D a_i\cdot a_j\,dy$ is positive definite. We have $\|E\|_\infty\le C|e|$ and normalized field energy $e^\top G e/2$. These facts apply also to the midpoint coefficients $\bar e_i$ during mesh flights, with the latter indexed by the time step when needed.

Fix an angular species and suppress its index. For $R\ge1$ choose the smooth radial weight
$$
 W_R(r)=\exp\left(D_0\int_0^r \frac{s}{1+s^2}\vartheta(s/R)\,ds\right),
$$
where $0\le\vartheta\le1$ equals one up to one and zero from two onwards. Thus $W_R=\langle v\rangle^{D_0}$ up to $R$, $W_R\le\langle v\rangle^{D_0}$ everywhere and $W_R$ is constant beyond $2R$. For an exponent $n_0\ge2$ put $w=W_R^{n_0}$. We claim the bound
$$
 \left(\int w f(t)^{n_0}\,d\bar x\,dv\right)^{1/n_0}
 \le C\exp(C n_0 R X(t)).
 \tag{W3}
$$
The constants here are independent of $R,n_0,L$ for the fixed mode space.

At fixed $x,r$, let $z$ be the pre-update angular density as a function of $\omega$. Use surface measure $d\omega$ and write
$$
 P=\int z^{n_0}\,d\omega,\qquad u=\int\omega z^{n_0}\,d\omega .
$$
Let $z_i$ be its six rotations, $\bar z$ their average and $a_h=(1+2\cos\beta_h)/3$ as in section 4. Set $y_i=z_i^{n_0/2}$. Jensen gives $\bar z^{n_0}\le(\frac16\sum_i y_i)^2$. Thus
$$
 P-\int\bar z^{n_0}\,d\omega
 \ge\frac1{72}\sum_{i,j}\int|y_i-y_j|^2\,d\omega
 \ge\frac{1-a_h^2}{4}\frac{|u|^2}{P}.
 \tag{W4}
$$
Indeed the squared difference of the two rotated $u$ vectors is bounded by $4P\int|y_i-y_j|^2$ by Cauchy–Schwarz on $(y_i-y_j)(y_i+y_j)$. The pairwise variance of those vectors is $(1-a_h^2)|u|^2$. At $P=0$ the quotient is zero. For $0<h\le1$ the coefficient $c_h=(1-a_h^2)/(4h)$ satisfies
$$
 c_h\ge c\min(\nu(r),1/h)\ge c'(1+r)^{-3}
$$
since $\beta_h=\min(1,\sqrt{6h\nu})$ and $1-\cos z\ge c z^2$ for $0\le z\le1$.

Let $Y^i=\int w(f^i)^{n_0}\,d\bar x\,dv$ and use a tilde for the right pre-update value. During flight the power $f^{n_0}$ is transported and killed by exactly the same flow. The loss from $Y$ on the wall is nonnegative and may be dropped. The only bulk change comes from the test
$$
 b_i(x,v)=(q/m)\bar E_i(x)\cdot\nabla_v w(v).
$$
For this species $q/m$ denotes charge divided by particle mass. The magnetic term vanishes. The time integral of $b_i$ against the transported power differs from $h$ times its integral against the pre-update power by an error $\varepsilon_i$ with $\sum_i|\varepsilon_i|=o(1)$ as $h\to0$ at fixed $L,S,R,n_0,V$. To check this, $b_i$ and its derivatives are bounded uniformly in the mesh with compact velocity support. The mode box bounds the field and its first derivatives at this fixed scale. The derivative of $b_i$ along any flight is therefore bounded by a fixed constant, using only a bound on $B_L$. Comparison to the endpoint on survivors costs at most $C h^2$ times the normalized total initial power. For trajectories exiting during this step it costs at most $C h$ times the normalized exiting power. The latter masses summed over steps are bounded by the initial power because the unweighted power decreases under (W4). Also $\widetilde Y^{i+1}\le Y^i+C h$ by the flight identity and the bound on $b_i$.

By (W4) the velocity update dissipates at least $h\int w c_h |u|^2/P\,r^2dr\,d\bar x$ at the pre-update state. In the endpoint approximation the work integrand is $(q/m)w'\bar E_i\cdot u$. Young's inequality absorbs half the dissipation, leaving at most a constant times
$$
 h |\bar e_i|^2\int w\frac{|w'/w|^2}{c_h} P\,r^2dr\,d\bar x
 \le C h |\bar e_i|^2 n_0^2 R\,\widetilde Y^{i+1}.
$$
Here $|w'/w|\le D_0 n_0\langle v\rangle^{-1}\mathbf1_{r\le2R}$. Consequently
$$
 Y^{i+1}\le (1+C h n_0^2 R|\bar e_i|^2)Y^i
                +|\varepsilon_i|+C_{L,S,R,n_0,V} h^2 .
$$
Iteration followed by the fixed-mode time limit gives (W3). In detail, the integrated squared midpoint coefficients converge on each prefix by section 5. The integral of $w f^{n_0}$ is lower semicontinuous at every limiting time by convex duality against compactly supported tests, or weak lower semicontinuity on bounded velocity balls followed by exhaustion. The initial $n_0$-th root is uniformly bounded since the launch is bounded by a fixed Gaussian in $v$ and the normalized spatial volume is fixed. These arguments also pass through the fixed-mode approximation of a bounded magnetic field in section 6. All potentially large constants in the mesh error disappear at fixed $L,S,R,n_0,V$ before the scaling argument.

The angular species also enjoy a simple propagation bound. Each flight changes speed by at most $C h|\bar e_i|$, and each angular update only averages values at the same speed. The initial Gaussian bound therefore gives
$$
 f_s(t,x,v)\le C\exp\big(-c (|v|-C\sqrt{S X(t)})_+^2\big)
 \tag{W5}
$$
for almost every $(x,v)$ at each time. Indeed at mesh times the displacement parameter is at most $C\sum_{i<k}h|\bar e_i|$. Pass by nonnegative compact tests and use Cauchy–Schwarz. This argument also needs no regularity of the limiting magnetic field.

### Conditional velocity bounds on an initial interval

Suppose for now that $X(t_*)\le M_0\Lambda$ for a fixed finite $M_0$ on an interval ending at $t_*\le S$. By monotonicity the bound holds throughout $[0,t_*]$. For angular species choose $n_0=\lceil\log L\rceil$ and $R=L^\delta$. Then $n_0 R M_0\Lambda\to0$ and $\sqrt{S M_0\Lambda}/L\to0$. By (W3) the weighted norm is bounded by a fixed constant up to $t_*$. By (W5) the density on $r>L$ is bounded by $C e^{-c' r^2}$ there. For a spatial set $Q$ of normalized volume at most $C\alpha$ we obtain
$$
 \sup_{t\le t_*}\int_Q\!\int\langle v\rangle^5 f_s(t)\,dv\,d\bar x
       \le C\alpha,\qquad
 \sup_{t\le t_*}\int_{D_L}\!\int\langle v\rangle^5 f_s(t)\,dv\,d\bar x
       \le C .
 \tag{W6}
$$
Indeed on $r\le R$ apply Hölder to $(W_R f_s)\langle v\rangle^{5-D_0}$ with exponents $n_0,n_0/(n_0-1)$. The velocity integral in the second factor is uniformly finite and $\alpha^{1-1/n_0}\le C\alpha$ because $\alpha\ge L^{-1}$ for large $L$. On the intermediate range $R<r\le L$, the capped weight is still at least $R^{D_0}$, so the normalized integral over $Q$ there is at most
$$
 C\alpha^{1-1/n_0} R^{-D_0} L^{5+3(1-1/n_0)}
 \le C\alpha L^{8-\delta D_0}.
$$
The Gaussian tail beyond $L$ gives the last part. The same estimates with one in place of $\alpha$ work on the whole vessel. The constants in (W6) can be taken independent of $M_0$ for all sufficiently large $L$ at each fixed $M_0$. When all species are OU no condition on $X$ is needed for the following estimates.

### Closing the bulk entropy and current estimates on the interval

For brevity use $H_*,d,k,Z,m$ as in section 7 with the upper time endpoint changed to $t_*$. The proofs of (21) and (22) work on every such interval, with $S$ an upper bound on its length. Include both sides of the selected surfaces among the strips $Q$ of width $\alpha L$ as in that section. For angular species (W6) and $\nu_s(r)\ge c_s(1+r)^{-3}$ give
$$
 \int_Q\!\int_0^\infty (r^2/\nu_s(r))p_s\,dr\,d\bar x\le C\alpha .
$$
For OU the normalized strip mass is bounded by $C(H_*+\alpha)$ by (6). Thus by Cauchy–Schwarz the quantity $I$ from section 7, restricted to $[0,t_*]$, satisfies
$$
 I\le C\frac{\sqrt S}{\alpha L}\sqrt{d(H_*+\alpha)}
     =\frac{C}{K a}\sqrt{d(H_*+\alpha)} .
$$
The initial strip bounds and the spatial cutoffs of section 7 now give
$$
 Z\le C\left(L^{-2}+(S/L)e^{-a}+a\alpha\right)
      +\frac{C'}{K}(Z+\alpha).
$$
The coefficient $C'$ is independent of $K\ge1$ for large $L$ at each fixed $K$. Choose $K$ large, absorb and substitute back into $I$. We have proved
$$
 Z\le C\Lambda,\qquad I+m+
 \sup_{t\le t_*} L^{-3}\sum_{s,i}|N_{si}(t)-N_{si}(0)|\le C\alpha .
 \tag{W7}
$$
The same two cutoffs give the absolute mass-change bound on each $A_L$. In particular (26) gives an $O(\sqrt{\Lambda})$ normalized weighted $L^1$ difference from launch at every such time, with a constant independent of $M_0$.

Put $\mathscr A(t)=L^{-3}\sum_s A_s(f_s(t))$. The global version of (W6) for angular species, and bounded global mass for OU, give
$$
 \sum_s\int |j_s[f_s]|\,d\bar x\le C\sqrt{\mathscr A(t)}
 \quad\text{for almost every }t\le t_* .
 \tag{W8}
$$
For angular species the estimate holds also for any velocity average of the form $\int v h_s(r) f_s\,dv$ with $|h_s|\le C$, since one can bound by the integral of $C r|u_s|$ before applying Cauchy–Schwarz. For OU only the ordinary current is used.

### A time-integrated field estimate

In the scaled coordinates (1) and (3) give
$$
 (G e(t))_i=L\int \psi_i(x/L)\rho_c(t,x)\,d\bar x,\qquad
 (G\dot e(t))_i=-\int a_i(x/L)\cdot J(t,x)\,d\bar x.
 \tag{W9}
$$
The wall term vanishes by grounding and the factor $L$ cancels the spatial derivative of the dilate. Therefore $e$ is absolutely continuous and, by (W7)–(W8),
$$
 \sup_{t\le t_*}|e(t)|^2+\int_0^{t_*}|\dot e|^2\,dt\le C\Lambda .
 \tag{W10}
$$
The supremum uses the field term of the local-reference entropy.

For angular species take a nonnegative smooth nonzero radial function $\eta_s$ supported in $1<r<2$. For OU take $\eta_s=1$. Define the modal current vector
$$
 P_i(t)=\sum_s q_s\int\!\!\int
    a_i(x/L)\cdot v\,\eta_s(r) f_s(t,x,v)\,dv\,d\bar x .
$$
It has $P(0)=0$. By (26), (W7) and (W8), $\sup_{t\le t_*}|P(t)|\le C\sqrt{\Lambda}$ and $\int_0^{t_*}|P(t)|^2dt\le C\Lambda$. Test (3) by the defining observables. Writing $a_i$ at $x/L$, this yields
$$
 \dot P(t)=R(t)e(t)+b(t),
 \qquad
 R_{ij}(t)=\sum_s\frac{q_s^2}{m_s}
     \int\!\!\int a_i\cdot D_v(v\eta_s(r))a_j\, f_s(t,x,v)\,dv\,d\bar x .
 \tag{W11}
$$
Here $b$ comprises the streaming, magnetic, collision and outer exit terms. In the identity one may initially read its last term as a finite time measure. For OU justify the unbounded test by multiplying by a smooth radial cutoff at large radius. Streaming is dominated by a constant times $|v|^2/L$, the magnetic term by $C |v|$, the electric derivative by $C|E|$ and the OU term by $C(1+|v|)$. The wall term passes by the finite second moment of $F_s$. Thus the exact equation follows by dominated convergence. All terms are time densities since $F_s$ is absolutely continuous in time.

The streaming part of $b$ is bounded by $C/L$ using the uniform normalized second moments from (W7) and (5). For magnetic terms the radial derivative drops out by skew symmetry. The remaining magnetic terms are bounded by $C\sqrt{\mathscr A(t)}$ by (W8) and the assumed uniform magnetic bound. The OU collision term uses $C_s^*v=-\gamma_s v$. The angular collision term uses $C_s^*(v\eta_s)=-2\nu_s(r)v\eta_s$ whose radial multiplier is bounded on the chosen annulus. Both obey the same bound $C\sqrt{\mathscr A(t)}$. Finally the exit part has time $L^1$ norm at most $C\sqrt{m k}$ by Cauchy–Schwarz against $F_s$. Consequently
$$
 b=b_1+b_2,\quad
 \|b_1\|_{L^2(0,t_*)}\le C(\sqrt S/L+\sqrt\Lambda),\quad
 \|b_2\|_{L^1(0,t_*)}\le C\sqrt{m k}.
 \tag{W12}
$$

The response matrix is symmetric. At launch Gaussian integration by parts gives
$$
 \xi^\top R(0)\xi=
 \sum_s\frac{q_s^2}{m_s\theta_s}
  \int_D b_s(y)\int_{\mathbb R^3}
         \eta_s(|v|)(v\cdot a_\xi(y))^2 P_s(v)\,dv\,dy ,
$$
where $P_s(v)$ is the probability Maxwellian of section 7. Each velocity integral is a strictly positive constant times $|a_\xi(y)|^2$. Hence (W1) and finite dimensionality give $R(0)\ge2\lambda I_n$ for some $\lambda>0$. By (26) and boundedness of the velocity derivative in (W11), $\|R(t)-R(0)\|\le C\sqrt{\Lambda}$, so $R(t)\ge\lambda I_n$ throughout the interval for large $L$.

Pair (W11) with $e$ and integrate by parts in time. Using (W7), (W10), (W12) and the two bounds on $P$,
$$
 \begin{aligned}
 \lambda X(t_*)&\le [e\cdot P]_0^{t_*}
    -\int_0^{t_*}\dot e\cdot P\,dt-\int_0^{t_*}e\cdot b\,dt\\
 &\le C\Lambda + C\sqrt{X(t_*)}(\sqrt S/L+\sqrt\Lambda)
                  + C\sqrt{\Lambda m k}.
 \end{aligned}
$$
Young's inequality and $S/L^2=\sigma^2\le\Lambda$ for large $L$ imply $X(t_*)\le C_0\Lambda$. The constant $C_0$ is independent of the proposed bootstrap constant $M_0$. Fix $M_0>2C_0$ and take $L$ large enough for the preceding estimates. Since $X$ is continuous and $X(0)=0$, a first time with $X=M_0\Lambda$ would contradict this estimate. Thus all the bounds hold through $S$. In the all-OU case this proof already gave the conclusion directly, without (W3)–(W6).

### Selected work and true exit heat

Use the two auxiliary densities $U_s,W_s$ of section 8. They are dominated by $f_s$, so the bounds on the weights in Cauchy–Schwarz apply to both with the same constants. In particular their combined strip current divided by $\alpha L$ and normalized as in (T6) is at most
$$
 \frac{C}{K a}\sqrt{d_2(H_*+\alpha)}.
$$
The binary cancellation (T8)–(T9), now with (W7) and the updated $A_L$ mass estimate, gives $d_2\le C(\Lambda+m_A)$. Using the inner cutoff for the selected equation and $g_s=2U_s-W_s$ leads to
$$
 m_A\le C\alpha+\frac{C}{a}\sqrt{(\Lambda+m_A)\Lambda}
     \le C'\alpha+\tfrac12m_A+C'\Lambda/a^2 .
$$
Thus $m_A\le C\alpha$ and $d_2\le C\Lambda$. The global version of (W8) now holds for $g_s$ with the sum of the auxiliary actions in place of the unlabelled action. For angular species it again holds for any uniformly bounded radial multiplier of $v$. Combining these bounds with $\int_0^S\|E\|_\infty^2dt\le C\Lambda$ by Cauchy–Schwarz proves the work estimate in (W2).

To control heat it is important to bound the fast exits themselves. For angular species choose a smooth function $0\le\zeta\le1$, zero up to one and equal to one from two onwards. Let $R_0^2=C_* a$ where $C_*$ is a sufficiently large fixed constant, and use the radial observable
$$
 w_0(v)=e_s(v)\zeta(|v|/R_0).
$$
Its gradient is $v$ times a radial multiplier bounded independently of $R_0$. Apply (3) for $g_s$ with this test, first cut off at an even larger radius by a nonincreasing radial profile, and then remove the outer cutoff monotonically. There is no spatial derivative and both the magnetic and angular terms vanish. At each fixed $L$ the electric term passes by dominated convergence since the gradients are bounded by $C|v|$, $E$ is bounded, and $g_s$ has finite first moment. The positive terminal integral may be discarded. The angular version of the just-proved work bound with the radial multiplier applies, so
$$
 L^{-3}\int_{\Gamma^{A_L}_S} w_0\,dG_s
  \le C e^{-cR_0^2}+C\Lambda .
$$
The Gaussian tail is from the launch. For the remaining part $0\le e_s-w_0\le C R_0^2$, whence its normalized exit integral is at most $C R_0^2 m_A\le C\Lambda$.

For OU species choose a fixed $0<\lambda_s<1/(2\theta_s)$ and let $V(v)=\exp(\lambda_s|v|^2)$. The operator on this velocity test is
$$
 \left(C_s^*+\frac{q_s}{m_s}(E+v\times B_L)\cdot\nabla_v\right)V
 = V\left[
  6\gamma_s\theta_s\lambda_s
  -2\gamma_s\lambda_s(1-2\theta_s\lambda_s)|v|^2
  +2\lambda_s(q_s/m_s) E\cdot v
 \right]\le C .
$$
The final upper bound is independent of $L$ for large $L$ by (W10), which bounds $\|E\|_\infty$ uniformly. Outside a fixed ball the bracket is nonpositive. Let $\Phi_N(u)=\int_0^u\vartheta(s/N)\,ds$ with $\vartheta$ as for $W_R$ and chosen nonincreasing. Then $0\le\Phi_N'\le1$, $\Phi_N''\le0$, and $\Phi_N(V)$ is constant outside a compact velocity set. This test is allowed by adding a constant to a compact test. The chain rule gives the same upper bound $C$ on the generator, since the additional second derivative term is nonpositive. Apply (3) on $A_L$ and discard the terminal integral. Monotone convergence in $N$ and the Gaussian launch give
$$
 L^{-3}\int_{\Gamma^{A_L}_S} V\,dG_s\le C(1+S).
$$
Consequently the normalized heat of exits with $|v|>R_0$ is at most $C(1+S)e^{-\lambda_s R_0^2/2}$. Increase $C_*$ to make this $O(\Lambda)$ for every OU species. The remaining exits again contribute at most $C R_0^2 m_A$. This proves the last assertion of (W2). All cutoff limits used here are at fixed $L$. In particular there is no interchange of a high-speed limit and the vessel-size limit.

### Scope of the projected result and an increasing-mode variant

The mode projection is present in (1) and the entire unlabelled population continues generating its own field after crossing the internal surface. The proof leaves $\epsilon$ fixed and uses the original unmodified collision laws. It applies to the pressure-cell data of section 7 in any bounded magnetic family satisfying the uniform bound, including families with jumps. This result alone does not establish that a prescribed sequence of coil realizations has that uniform bound.

An increasing sequence of mode spaces is possible by a diagonal choice. Suppose one charged cell has nonempty interior. Choose a ball compactly contained in that cell. Start from a sequence in $C_c^\infty(D)$ whose every tail is dense in $H^1_0(D)$. At stage $n$, perturb the $n$th function by a smooth function supported in the ball, of $H^1_0$ norm at most $1/n$, to make its gradient on the ball independent of the previously chosen gradients there. This is possible since the gradients of smooth bumps in the ball span an infinite-dimensional subspace. The resulting nested spans have dense union and satisfy (W1) at each finite stage. For each $n$ choose a threshold $L_n$ beyond which all the bounds of (W2) hold with their stage-dependent constants and right sides at most $1/n$. Take $L_n$ strictly increasing to infinity and use the $n$th space for $L_n\le L<L_{n+1}$. Then the normalized quantities still tend to zero and every fixed test in the union is eventually included. This supplies no uniform error estimate for replacing the projected field by the full field of the evolving solutions. In particular a bound on $\|E\|_\infty$ by the modal energy norm and a positive lower bound on the observed response in (W11) need not persist as the mode space grows.

For the full Poisson problem one useful weaker statement already follows from sections 7 and 9. With angular scattering satisfying (E0), (E2) on $D_L$ with spatial test one implies
$$
 L^{-3}\sup_{t\le S}\left|\int_0^t\!\int_{D_L}q_s E\cdot j_s\,dx\,dt'\right|
 \le C\left(\sqrt{H_*}+L^{-2}+k\right).
$$
Here $H_*,k$ can be taken from the original estimate (20) for the full field. This signed whole-vessel work bound allows cancellation between different regions and times. In that last observation the exponents are restricted to the range in Theorem 2 of N-459. For the full unprojected field the stronger absolute regional work and internal first-exit heat estimates in (W2) remain open.

## A short-pulse corollary for angular species

Assume (W1) and the hypotheses of (W2). Fix an angular species. Its density converges to its launch Maxwellian on the interior of every cell, uniformly in time in all polynomially weighted essential suprema, for $0<p<2/3$ and a fixed macroscopic clearance. If each populated cell of this species is separated from the wall by such a clearance, its peak incident kinetic heat flux tends to zero faster than any negative power of $L$. These conclusions use only boundedness of the prescribed magnetic field.

At fixed mode dimension and $0<p<2/3$, (W2) gives a speed error budget $\varepsilon_L=C\sqrt{S\Lambda}=O((\log L)L^{3p/4-1/2})=o(1)$. At fixed $L$ the mesh quantity $\sum_i h\|\bar E_i\|_\infty$ converges to $\int_0^S\|E\|_\infty$ in the iterated limits by uniform coefficient convergence. Include the maximum $|q_s|/m_s$ in $C$ and allow an extra $L^{-1}$ in the speed budget to handle finite approximations. No estimate uniform in the mesh size as $L$ varies is required.

At a surviving endpoint with speed $r$, every backward rotation history has speed within $\varepsilon_L$ of $r$ and length at most $S(r+\varepsilon_L)$. Use $r\le r_L=dL/(2S)$ where the point is at distance at least $dL$ from its launch cell boundary. The histories stay in the same cell and none is killed. The backward density is then an average with weights summing to one. The absolute error relative to the cell Maxwellian is bounded by $C\varepsilon_L(1+r)e^{-cr^2}$ by the radial mean-value theorem with relaxed Gaussian exponent. For $r>r_L$ use (W5) or the same mesh speed estimate, giving $Ce^{-cr^2}$. These two bounds pass to the weak limits by testing both inequalities against nonnegative compact tests on the interior, or domination by an integrable envelope. Consequently every fixed polynomial velocity weight gives uniform convergence **in essential supremum** on the trimmed cell at each time with a common bound. It also gives uniform convergence of velocity moments there and of centered temperature where the launch density is positive. No pointwise value for an arbitrarily chosen representative, lower bound in an empty cell, or control on the traces of the jumps is implied. The proof works also with a common clearance $d_L$ satisfying $d_L/S\to\infty$, using $r_L=d_L/(2S)$. The superpolynomial wall conclusion below uses a fixed macroscopic clearance.

If all populated launch sets are separated from the vessel wall by $dL$, a nonzero wall trace in (11) requires $r\ge r_L$ by the same argument, including the final partial step. Its density relative to $dt\,dS_y\,dv$ is at most $Cr e^{-cr^2}\mathbf1_{r\ge r_L}$. Measure domination passes to the limit, giving $C_k e^{-c' r_L^2}$ for each fixed polynomial incident load per area and time almost everywhere. This is an essential peak bound on kinetic particle incidence. It excludes field energy, radiation and damage mechanisms outside this model. The threshold $d$ refers to the initial empty buffer, not merely a macroscopic separation between magnetic surfaces.

## Core density and temperature from reversed angular flights

This argument uses the common projected field of (W2) and applies to each angular species, including in mixtures with OU species. All uses of pointwise bounds on densities below mean bounds almost everywhere at each prescribed time, with constants uniform over all times. No spatial continuity of a weak solution is assumed.

### Result

Fix a cell $C$ in the launch partition. Write $M_C(v)=b_C P_s(v)$ for the initial density of the selected species there and let $\theta=T/m_s$. In addition to the assumptions of (W2) suppose $\nu_s$ is $C^1$ on compact subintervals of $(0,\infty)$. Write $S=\tau L^p$, $0<p<2$, and put
$$
 \Xi= \int_0^S |e(t)|^2\,dt,\qquad
 \Lambda=(3\log L)^2\sqrt S/L .
$$
Here $e(t)$ denotes the vector of scaled electric coefficients in (W9). We use $\Xi\le C\Lambda$ and the fixed mode bounds on the field and its derivatives in the reference variable.

For $d_L>0$ set
$$
 \mathcal C_L=\{x\in LC:\operatorname{dist}(x,(LC)^c)>d_L\}.
$$
Assume $d_L/\sqrt S\to\infty$ and that $y\mapsto B_L(Ly)$ has uniformly bounded $C^1$ norm on the portion of the reference cell at distance greater than $d_L/(8L)$ from its complement. For a fixed strictly interior core one can take $d_L=cL$ and require regularity only on its buffered neighborhood. For $B_L(x)=B(x/L)$ with $B$ of bounded $C^1$ norm throughout each open cell, one can also take $d_L=\sqrt S\log L$. Jumps between cells are allowed.

For every fixed $0<r_-<r_+<\infty$ the joint splitting solutions obey
$$
 \sup_{0\le t\le S}
 \operatorname*{ess\,sup}_{x\in\mathcal C_L,\ r_-\le |v|\le r_+}
 |f_s(t,x,v)-M_C(v)|
 \le C_{r_-,r_+}\left(\sqrt{\Lambda}+\frac{1+S}{d_L^2}\right).
 \tag{P1}
$$
The bound also applies to the selected population killed at an internal boundary provided the entire buffer is inside its selection region. Constants may depend on the fixed data, the magnetic regularity bound and the mode space.

Suppose $b_C>0$. Define the mean velocity and centered kinetic temperature by
$$
 u_s(t,x)=\frac{j_s(t,x)}{\rho_s(t,x)},\qquad
 T_s^{\rm kin}(t,x)=\frac{m_s}{3\rho_s(t,x)}
      \int_{\mathbb R^3}|v-u_s(t,x)|^2 f_s(t,x,v)\,dv .
$$
For every $\varepsilon>0$, for all sufficiently large $L$ and every $t\in[0,S]$,
$$
 \rho_s(t,x)\ge b_C-\varepsilon,\qquad
 T_s^{\rm kin}(t,x)\ge T-\varepsilon
 \quad\text{for almost every }x\in\mathcal C_L .
 \tag{P2}
$$
These are essential lower bounds throughout the core, with no exceptional set of positive volume. A separate estimate below gives two-sided bounds outside a set of stretched-exponentially small normalized volume.

### Reversing one step

First work at fixed $L$ with a smooth magnetic approximation as in section 6 and a mesh of physical step $h=S/N$. For each final mesh time $t_k$ fix the deterministic midpoint fields already computed by the unlabelled evolution. Starting from $(X_0,V_0)=(x,v)$ at that time, undo step $k-1-j$ at reverse step $j=0,\ldots,k-1$. Apply an independent uniformly chosen one of the six rotations of section 4 at the current speed, then follow the reversed deterministic flight for duration $h$. Kill on a boundary hit.

For this species $f_s^k(x,v)$ is the expectation of the initial density at the final reversed state, with contribution zero on killing. Indeed the inverse rotations are the same six maps in a different order. They preserve volume by the spherical-coordinate formula even with radius-dependent angles. The killed flight pulls back the density by the backward flow on paths remaining inside and assigns zero on the other paths, by section 3. Composing these two formulas proves the expectation identity for a measurable representative. It gives the same almost-everywhere density for any choice of representatives. The selected solution uses precisely the same recursion with its own killing surface. The random choices here are a representation of the deterministic kernel.

Set $Y_j=X_j/L$, $r_j=|V_j|$, $s_j=(Y_j,r_j)$. In this paragraph and the next, $e_j$ denotes the midpoint coefficient vector in reverse order and $b_j(y)=-(q_s/m_s)a_{e_j}(y)$ the reversed electric acceleration. Put
$$
 K(y)w=-(q_s/m_s)\, w\times B_L(Ly),\qquad
 \Xi_h=\sum_{j=0}^{N-1} h |e_j|^2 ,
$$
where the sum for $\Xi_h$ uses all mesh steps in any order and includes the chosen prefix. Thus $\|b_j\|_{C^1}\le C|e_j|$. Denote the random rotation by $\mathcal R_j$. During the reversed flight after rotation,
$$
 \dot X=-V,\qquad \dot V=K(X/L)V+b_j(X/L),
 \qquad (X,V)_{\rm start}=(X_j,\mathcal R_j V_j).
$$
The skew matrix $K$ and its first reference-space derivatives are uniformly bounded on the buffer.

Let $\ell$ be the first reverse index at which either $|X_j-x|\ge d_L/2$ or $r_j\notin(r_-/2,2r_+)$, capped at $k$. A failure includes either event at index $k$. For every $j<\ell$, the entire next flight, including its endpoint, stays within distance $3d_L/4$ of $x$ and in the larger speed interval $[r_-/4,3r_+]$ for sufficiently small $h$ at fixed $L$. Indeed the speed change during a flight is bounded by $C h|e_j|$, and the coefficient box bounds every $|e_j|$ independently of the mesh at this fixed scale. In particular killing is impossible up through $\ell$. All local estimates below are on this enlarged compact range. The same estimates hold uniformly for smooth magnetic approximations obtained by mollification with sufficiently small radius, since on this buffer the convolution only uses points where the stated first derivative bound holds.

### A finite-time corrector for the time-dependent field

On the enlarged interval and for small $h$ the rotation angle is $\beta_h(r)=\sqrt{6h\nu_s(r)}$. Its mean matrix is $a_h(r) I$ with $a_h=(1+2\cos\beta_h)/3$. Thus
$$
 T_h(y,r)=a_h(r)\exp(h K(y)),\qquad
 \|T_h\|\le e^{-c h},\qquad
 \|D_{y,r}T_h\|\le C h .
 \tag{P3}
$$
Here $c>0$ follows from a positive minimum of $\nu_s$ on the interval. For the derivatives use $|\partial_r a_h|\le C h$ on the band and the integral formula for the derivative of a matrix exponential. The exponential of the skew matrix is orthogonal.

Variation of constants around the matrix frozen at $Y_j$ yields
$$
 \begin{aligned}
 V_{j+1}&=T_h(s_j)V_j+\xi_{j+1}+D_j,\\
 \xi_{j+1}&=\exp(hK(Y_j))(\mathcal R_j-a_h(r_j)I)V_j,\\
 |D_j|&\le C(h|e_j|+h^2/L).
 \end{aligned}
 \tag{P4}
$$
Indeed $K(X/L)-K(Y_j)$ is $O(h/L)$ throughout that flight. Conditional on the history preceding rotation $j$, $\xi_{j+1}$ has mean zero and $|\xi_{j+1}|\le C\sqrt h$. Also
$$
 |s_{j+1}-s_j|\le C h(L^{-1}+|e_j|).
 \tag{P5}
$$
Only the radial velocity increment is used in (P5). This is essential since the angular increment is of order $\sqrt h$.

Let $c_j(y)$ be any deterministic sequence of vector fields with $\|c_j\|_{C^1}\le M_j$ on the buffered ball. Use either a fixed unit coordinate vector or the electric vector $b_j$. To estimate the stopped sum
$$
 Z=\sum_{j<\ell} h\, c_j(Y_j)\cdot V_j
$$
define vector correctors with terminal value zero,
$$
 P_j(y,r)=\sum_{i=j}^{k-1} h\big(T_h(y,r)^\top\big)^{i-j} c_i(y),
 \qquad P_k=0 .
$$
They satisfy $P_j=h c_j+T_h^\top P_{j+1}$ with the same frozen arguments. The time dependence of $c_i$ is left inside this sum, so no time derivative of the electric field occurs. By (P3), differentiating each matrix power by the product rule,
$$
 \|P_j\|_\infty+\|D_{y,r}P_j\|_\infty\le H_j,\qquad
 H_j=C\sum_{i=j}^{k-1}h(1+(i-j)h)e^{-c(i-j)h}M_i .
$$
The kernel has uniformly bounded discrete $L^1$ and $L^2$ norms with weight $h$. In particular, with $H_k=0$ and $M_*^2=\sum_{i<k}h M_i^2$,
$$
 \max_j H_j\le C\min(\max_i M_i,M_*),\qquad
 \sum_{j=0}^k h H_j^2\le C M_*^2 .
 \tag{P6}
$$
The second inequality follows by Cauchy–Schwarz with the nonnegative kernel weights and summation in the opposite order. The case $k=0$ needs no estimate.

By (P4) and the recursion,
$$
 \begin{aligned}
 h c_j(Y_j)\cdot V_j
 &=P_j(s_j)\cdot V_j-P_{j+1}(s_{j+1})\cdot V_{j+1}\\
 &\quad+P_{j+1}(s_j)\cdot(\xi_{j+1}+D_j)\\
 &\quad+\big(P_{j+1}(s_{j+1})-P_{j+1}(s_j)\big)\cdot V_{j+1}.
 \end{aligned}
$$
Sum over $j<\ell$. The endpoint terms have absolute value at most $C\max_j H_j$. The stopped noise terms are orthogonal in expectation since $\{j<\ell\}$ and $P_{j+1}(s_j)$ are known before rotation $j$. Their sum has squared $L^2$ norm at most $C\sum_{j<k}h H_{j+1}^2$. The two remaining errors are bounded pathwise by
$$
 C\sum_{j<k}h H_{j+1}(|e_j|+1/L)
 \le C M_*(\sqrt{\Xi_h}+\sqrt S/L)
$$
by (P4)–(P6). Consequently
$$
 \|Z\|_{L^2(\mathbb P)}
 \le C\left[\max_j H_j+
             M_*(1+\sqrt{\Xi_h}+\sqrt S/L)\right].
 \tag{P7}
$$
There is no need to sum a probability of failure separately at each mesh time. The stopped endpoint itself detects a first failure.

### Displacement, speed change and evaluation of the launch

For $j<\ell$ the velocity during the next flight differs from $V_j$ by at most $C(\sqrt h+h(1+|e_j|))$. The magnetic term has zero scalar product with the velocity. Integrating the two flight equations, and noting that the rotation leaves the radius fixed, yields
$$
 X_\ell-x=-\sum_{j<\ell}h V_j+o_h(1),\qquad
 r_\ell^2-r_0^2=2\sum_{j<\ell}h b_j(Y_j)\cdot V_j+o_h(1).
 \tag{P8}
$$
For clarity the error per step in the first identity is bounded by $C h(\sqrt h+h(1+|e_j|))$. In the second it is bounded by $C h|e_j|(\sqrt h+h(1+|e_j|)+h/L)$ using the spatial derivative of $b_j$. The accumulated errors tend to zero uniformly over starting points, stopping indices and $k$ at fixed $L,S$ by the coefficient box. The limits in $h$ will always be taken first.

For coordinate vectors (P6) gives $\max H_j\le C$ and $M_*\le\sqrt S$. For $c_j=b_j$, both are at most $C\sqrt{\Xi_h}$. Hence (P7)–(P8) give
$$
 \begin{aligned}
 \|X_\ell-x\|_{L^2(\mathbb P)}
   &\le C\big(1+\sqrt S+\sqrt{S \Xi_h}+S/L\big)+o_h(1),\\
 \|r_\ell^2-r_0^2\|_{L^2(\mathbb P)}
   &\le C\sqrt{\Xi_h}(1+\sqrt{\Xi_h}+\sqrt S/L)+o_h(1).
 \end{aligned}
 \tag{P9}
$$
The speed band started a fixed positive distance in squared speed from the two stopping thresholds. Chebyshev's inequality bounds failure probability by a constant times the sum of the squared first bound divided by $d_L^2$ and the squared second bound. On success the reversed flight reaches time zero in the original cell. The launch Maxwellian is Lipschitz as a function of squared speed. On failure its contribution, including the possibility of killing later, is between zero and the global initial supremum, since this species has only angular updates. Thus
$$
 |f_s^k(x,v)-M_C(v)|
 \le C\left(
 \frac{\mathbb E|X_\ell-x|^2}{d_L^2}+
 \mathbb E|r_\ell^2-r_0^2|^2+
 \mathbb E|r_\ell^2-r_0^2|\right).
 \tag{P10}
$$
In an empty cell the last term can be omitted.

### Uniformity through the two weak limits

At fixed $L,S$ and smooth magnetic approximation, the midpoint coefficient paths converge uniformly to the continuous-time coefficients along the subsequence of section 5. In particular $\Xi_h$ converges to their integrated squared norm over $[0,S]$. For any time $t$ choose mesh endpoints tending to $t$. Apply the two inequalities in (P10) against nonnegative continuous tests compactly supported inside the open buffered core and the open speed band. The densities on the left converge narrowly to their values at $t$. The right-hand bounds from (P9) are uniform in the starting phase point and in the mesh endpoint, and the errors tend to zero. This gives both density inequalities almost everywhere on that set at the chosen time. Endpoints of the speed band are null. The path convergence in section 5 is simultaneous in time, so this argument uses the same subsequence for every $t$.

In the second limit, mollification of $B_L$ keeps the same bounds on the smaller buffered region, with constants independent of the mollification index once the radius is sufficiently small at fixed $L$. The fixed-mode charge coefficients converge uniformly in time by section 6. Repeat the nonnegative-test argument there. In (P9) the resulting scalar $\Xi_h$ is replaced by $\Xi$. Since $\Xi\le C\Lambda=o(1)$ and $\sqrt S/L=o(1)$, the bounds become $C(1+\sqrt S)$ for displacement and $C\sqrt{\Lambda}$ for the squared-speed change. Substitution in (P10) proves (P1). This passage uses the limiting electric estimate only after both weak limits. No uniform-in-mesh version of (W2) and no pointwise convergence of approximating densities are needed.

### Temperature floor with no pointwise upper tail assumption

At each time the angular density is bounded by a fixed constant $F=\|f_s^0\|_\infty$ by Theorem 1. By (P1), for every fixed $R<\infty$,
$$
 \sup_{t\le S}\operatorname*{ess\,sup}_{x\in\mathcal C_L}
 \int_{|v|\le R}(1+|v|^2)|f_s(t,x,v)-M_C(v)|\,dv
 \longrightarrow 0 .
 \tag{P11}
$$
Indeed first remove $|v|<r_-$ at cost $O(r_-^3)$ using the upper bound $F$, then use (P1), and finally let $r_-\downarrow0$. Choosing $R$ large and using nonnegativity beyond it proves the lower density estimate. In particular the velocity mass on the unit ball is at least a constant $b_0>0$ when $b_C>0$ and $L$ is large.

It suffices to consider $0<\varepsilon<T$. Put $c=3(T-\varepsilon)/m_s$. At any $x$ with finite second moment we prove simultaneously for every $u\in\mathbb R^3$ that
$$
 \int_{\mathbb R^3} (|v-u|^2-c)f_s(t,x,v)\,dv\ge0 .
 \tag{P12}
$$
The entire negative contribution has absolute value bounded by $c F |B_{\sqrt c}(0)|$, uniformly in $u$. If $|u|\ge U>1+\sqrt c$, the contribution of the unit ball is at least $b_0((U-1)^2-c)$. Choose $U$ large enough that this dominates the preceding negative bound.

For $|u|\le U$, the full Maxwellian integral in (P12) is
$$
 b_C(3\theta+|u|^2-c)\ge 3 b_C\varepsilon/m_s>0.
$$
Choose $R>U+\sqrt c$ so large that the omitted Maxwellian tail has absolute integral less than a third of this lower bound, uniformly over the same $u$ ball. Outside that radius the integrand against $f_s$ is nonnegative. On the remaining ball (P11) bounds the integral error by less than another third, simultaneously in $u$. This proves (P12). Taking $u$ equal to the true mean gives (P2). All estimates concern almost every $x$ at each time, by Fubini and the finite second moment. Thus the proof does not need to choose separate null sets indexed by $u$.

### A two-sided statement with small exceptional volume

Here is a further consequence of the velocity estimate (W3). For every fixed $\varepsilon>0$ there exist $\eta>0$ and $c_\varepsilon>0$ such that for every $t\le S$ and all sufficiently large $L$,
$$
 L^{-3}\left|\left\{x\in\mathcal C_L:
  \int(1+|v|^2)|f_s(t,x,v)-M_C(v)|\,dv>\varepsilon
              \right\}\right|
 \le e^{-c_\varepsilon L^\eta}.
 \tag{P13}
$$
The exceptional set may vary with time. For $b_C>0$ the density, mean velocity and centered temperature therefore converge to $b_C,0,T$ to arbitrary fixed tolerance outside sets satisfying (P13), by the moment formulas and (P2).

Use $R=L^\delta$ and the weight exponent $D_0$ of (W3)–(W6). Now take $n_0=\lfloor L^\eta\rfloor$ with $0<\eta<\delta$. Then $n_0 R\Lambda\to0$ still holds. For any fixed $R_1\ge1$, define the tail density
$$
 \mathcal T_{R_1}(x)=\int_{|v|>R_1}(1+|v|^2) f_s(t,x,v)\,dv .
$$
By Hölder in $v$ followed by the normalized $L^{n_0}$ norm in $x$, (W3) gives the uniform bound
$$
 \|\mathcal T_{R_1}\|_{L^{n_0}(d\bar x)}
 \le C\big(R_1^{5-D_0}+L^{5}R^{-D_0}+e^{-c L^2}\big).
 \tag{P14}
$$
For the range $R_1<r\le R$ use the $L^{n_0/(n_0-1)}$ norm of $\langle v\rangle^{2-D_0}$, bounded by $C R_1^{5-D_0}$. On $R<r\le L$ use $W_R\ge R^{D_0}$ and the velocity ball volume. On $r>L$ use (W5). First fix $R_1$ large enough that the Maxwellian tail and the first term on the right of (P14) are below $\varepsilon/8$. For large $L$ the norm in (P14) is less than $\varepsilon/4$, and (P11) controls the part up to $R_1$. Chebyshev at threshold $\varepsilon/2$ for $\mathcal T_{R_1}$ bounds the exceptional normalized volume by $2^{-n_0}$, proving (P13).

The same calculation gives uniform two-sided control of the moments after spatial averaging over any measurable portions of the buffered core having normalized volume at least $L^{-M}$, for any fixed $M>0$. Indeed Hölder bounds the average tail by $L^{M/n_0}$ times (P14), with $L^{M/n_0}\to1$. Taking $R_1$ large then using (P11) gives convergence of the averaged weighted velocity difference. This last statement concerns averages at each time. It supplies no pointwise upper bound on all high-speed tails.

## Two-sided core bounds and incident heat on the long pulse

One can remove the exceptional volume and recover the peak estimate up to $p<2$ if the electric modes avoid magnetic jumps. The key is to estimate the probability of traversing a **band of speeds**. We never need to sum a separate probability over possible entry times into the band.

### Assumptions and conclusion

Use (W2) with $0<p<2$. Fix one angular species and assume, in addition,
$$
 \nu\in C^1(0,\infty),\qquad
 \nu(r)\le C(1+r^{-3}),\qquad
 |\nu'(r)|\le C(1+r)^k\,\nu(r)^2
 \tag{H1}
$$
for some $k\ge0$. The lower bound in (W2) is still in force. Both $c r^{-3}$ and $c(1+r^2)^{-3/2}$ qualify. Suppose the scaled magnetic field $B_L(Ly)$ is uniformly $C^1$ in a fixed relative neighborhood of the union of the supports of the $a_i$ in $\overline D$. It suffices to have uniformly bounded smooth approximations there in $C^1$ and global $L^\infty$ as in (P3). For example one can use modes with gradients compactly supported in the smooth cells, leaving open neighborhoods of all the interfaces where the gradients vanish. A second example is a single smooth magnetic region with a smooth extension to the wall, with arbitrary modes satisfying (W1).

Under these hypotheses the species has uniformly integrable velocity tails of **every polynomial order**, uniformly in time and almost every spatial point. For each fixed $m\ge0$,
$$
 \lim_{A\to\infty}\limsup_{L\to\infty}
 \sup_{t\le S}\operatorname*{ess\,sup}_{x\in D_L}
 \int_{|v|>A}(1+|v|)^m f_s(t,x,v)\,dv=0 .
 \tag{H2}
$$
In the buffered core of (P1) the entire weighted velocity integral of $|f_s-M_C|$ therefore tends to zero uniformly in this sense, including the time supremum. In particular density, mean velocity, centered pressure tensor and centered temperature converge to their launch values there when $b_C>0$.

Suppose also that for this species an initially empty collar extends a distance $dL$ from the wall for a fixed $d>0$, and the prescribed magnetic field has the same scaled $C^1$ bound on a fixed relative neighborhood of the wall within this collar. Write $F_s$ for the outgoing measure in (3). Then for all fixed $m,N\ge0$,
$$
 \int_{\mathbb R^3}(1+|v|)^m\,F_s(dt\,dy\,dv)
 \ \le C_{m,N} L^{-N}\,dt\,dS_y .
 \tag{H3}
$$
In particular the peak incident charged kinetic heat flux is small throughout the long pulse. A sum over species requires the hypotheses for each contributing species. We first give the proof for approximations preserving the local regularity bounds, then remove this requirement in the next section. The empty collar and the restrictions on the modes in this result do not follow from (W1).

### An exponential bound for crossing a speed band

Use the reversed representation of (P3)–(P8). The estimates will be taken through the weak limits at fixed $L$ before any asymptotic choice of a radius. Write $\mathcal P(R)=C(1+R)^k$ for polynomial bounds whose constants and exponent can be increased finitely often. Fix $R\ge1$. Choose a smooth nondecreasing function $F_R(z)=F(z/R^2)$ equal to zero for $z\le R^2$ and one for $z\ge4R^2$, with $F$ independent of $R$. Use the observable $F_R(|V|^2)$ in (P8), so the sum to estimate has coefficients
$$
 c_j(y,r)=2 F_R'(r^2)b_j(y).
$$
It is enough to work with all steps up to the first killing, using the completed steps on surviving paths. In computing an upper bound on the density we need the change of $F_R$ only on paths surviving to the launch. A step starting on a live path can always be completed using the smooth extensions for this calculation, even if it kills. Stop before the next rotation in that case. Thus inclusion of each noise term is determined before its rotation.

The formulas for $P_j$ and $H_j$ in (P6) apply with $c_j(y,r)$ above. The correctors and their derivatives vanish off the same spatial neighborhood and speed band. In the band $\nu\ge c(1+R)^{-3}$ and $\nu,|\nu'|\le\mathcal P(R)$. In the support of the coefficients the bounds in (P3) hold with decay exponent $c(1+R)^{-3}$ and derivative constant $\mathcal P(R)$. These yield
$$
 \|P_j\|_\infty+\|D_{y,r}P_j\|_\infty\le H_j,\qquad
 \sup_j H_j^2+\sum_j hH_j^2\le\mathcal P(R)\Xi_h
 \tag{H4}
$$
by the same convolution proof, since the discrete kernel norms grow at most polynomially in the inverse decay exponent. The derivatives at the boundaries of the support are covered by the smooth cutoffs. For the estimate of a spatial increment along a flight one can integrate these derivatives along the flight itself.

Use the telescoping identity preceding (P7). In steps contributing to the corrector or its increment, the speed is at most $3R$ for sufficiently small $h$ at each fixed $L,R$. In the term with $D_j$ the frozen spatial point belongs to the support of the coefficient, so the whole short flight stays in its smooth neighborhood. There is no derivative of $B$ on a jump. If a step misses the band entirely, both the change in $F_R$ and the corrector terms vanish. Thus the total deterministic error, including both endpoints, is bounded by
$$
 \mathcal P(R)\sqrt{\Xi_h}\,(1+\sqrt{\Xi_h}+\sqrt S/L)+o_h(1).
 \tag{H5}
$$
The quadrature error follows from (P8) on the enlarged band using also the derivative of $F_R'$. For small $h$ a step from outside the enlarged band cannot reach the band, by the uniform speed increment at fixed $L$. In particular there is no dependence on the largest speed elsewhere on a path.

The remaining sum consists of the centered increments $P_{j+1}(s_j)\cdot\xi_{j+1}$, each bounded in absolute value by $\mathcal P(R)\sqrt h\,H_{j+1}$. For centered increments bounded by deterministic numbers $d_j$ the two-sided probability of a sum of magnitude at least $z$ is at most $2\exp(-z^2/(2\sum d_j^2))$. Indeed conditional convexity bounds the exponential moment by $\cosh(\lambda d_j)\le\exp(\lambda^2 d_j^2/2)$, and iteration and optimization give the assertion. This works for the stopped increments too. By (H4) their sum of squared bounds is at most $\mathcal P(R)\Xi_h$.

Choose $\eta>0$ sufficiently small and set $R_*=L^\eta$. Since $\Xi\le C\Lambda$ decays by a power up to logarithms and $\sqrt S/L=o(1)$, for $1\le R\le 2R_*$ the limiting error in (H5) is less than $1/4$ and $\mathcal P(R)\Xi\le L^{-\eta}$ for all large $L$, decreasing $\eta$ if necessary. At fixed $L,R$ the same bounds with $1/3$ and $2L^{-\eta}$ hold sufficiently far through the iterated approximations. On paths starting at speed $r\ge2R$ and ending at launch speed at most $R$, the change has magnitude one. Their contribution is at most $C e^{-cL^\eta}$. Other surviving paths have launch density bounded by $C e^{-cR^2}$. Thus
$$
 f_s(t,x,v)\le C e^{-cR^2}+C e^{-cL^\eta}
 \qquad (2R\le |v|\le L,\quad 1\le R\le R_*).
 \tag{H6}
$$
It suffices to take dyadic $R$ and test on the open speed ranges in passing to the limit. For $|v|>L$ use (W5), giving a uniform Gaussian there. On $2\le r\le L$ take the largest dyadic $R$ below $\min(r/2,R_*)$. The resulting Gaussian bound up to $2R_*$ and stretched-exponential remainder on a ball of volume $O(L^3)$ prove (H2). The small-speed argument of (P11) gives the claimed two-sided core conclusion.

The same argument bounds the outgoing density in (11), after multiplication by the normal speed. Undo the last partial flight before applying the estimates. At fixed $L$ its speed change is $o_h(1)$ and the change of the smooth observable is $o_h(1)$ uniformly for $r\le L$. Speeds above $L$ obey the same propagated Gaussian estimate including the last partial flight. Nonnegative compact tests on the boundary give the resulting measure inequalities through both limits. In particular all incident polynomial moments from speeds $r\ge 2R_*$ are $O_N(L^{-N})$ per unit time and area, even without the empty collar.

### Reaching the wall from the far side of the empty collar

Start the reverse path on the wall at speed at most $2R_*$, undoing the partial flight as above. Choose $0<d_0<d/3$ so the $2d_0 L$ collar lies in the smooth neighborhood. Stop at the first completed step with displacement at least $d_0 L$ from that wall point, speed at least $4R_*$, or killing, or upon reaching the launch. The last incomplete flight at the wall adds $o_h(1)$ to both displacement and speed. A surviving path with a nonzero launch value must cross one of the first two thresholds. For the speed threshold the stopped proof of (H5) with $R=2R_*$ already gives probability at most $C e^{-cL^\eta}$. It works for both signs of the change and with an arbitrary stopped endpoint.

For the displacement threshold we need an estimate extending to speed zero. For each unit coordinate vector $c$ use the time-independent corrector
$$
 P(y,r)=h(I-T_h(y,r)^\top)^{-1}c .
$$
For $r>0$ put $\lambda_h(r)=\min(\nu(r),h^{-1})$. The norm of $T_h$ is at most $1-c_0 h\lambda_h$ with $c_0>0$. Thus $|P|\le C/\lambda_h$ and $\|D_yP\|\le C/\lambda_h^2$ in the collar. The radial derivative is bounded by $C|\nu'|/\nu^2$ in the uncapped range, and vanishes in the capped range. The cap is continuous. More precisely $\nu^{-1}$ is Lipschitz on bounded intervals by (H1) and extends to zero. The coefficient $a_h$ is a Lipschitz function of $\nu^{-1}$ at each fixed $h$, constant below the cap threshold. Applying the resolvent difference formula or integrating the preceding derivative bounds gives a radial Lipschitz constant at most $\mathcal P(R_*)$ up to speed $5R_*$. Extend $P$ by continuity to zero, where the rotated vector vanishes regardless of angle. The same polynomial bound applies to $|P|$ and its spatial derivative there.

The corrector equation is $P=hc+T_h^\top P$. Its telescoping proof now uses the same $P$ at each index. The size of one noise increment is bounded by
$$
 C\lambda_h^{-1} r\sqrt{h\lambda_h}\le\mathcal P(R_*)\sqrt h.
$$
By (P4)–(P5), with the constants for the enlarged speed range, the deterministic endpoint and accumulated error terms in the displacement are at most
$$
 \mathcal P(R_*)\big(1+\sqrt{S\Xi_h}+S/L\big)+o_h(1).
 \tag{H7}
$$
To justify the displacement quadrature down to zero, the rotation increment is bounded by $C r\min(1,\sqrt{h\nu(r)})$. Its supremum up to $5R_*$ tends to zero as $h\to0$ at fixed $L$, by first separating a small interval next to zero. This proves the required uniform accumulated $o_h(1)$ over the finite pulse at that $L$.

Decrease $\eta>0$ once more. Since $p<2$, (H7) is $o(L)$ in the iterated limit and $L^2/(\mathcal P(R_*) S)\ge L^\eta$ for large $L$. At a displacement of $d_0 L$ some coordinate has absolute value at least $d_0 L/\sqrt3$. The centered-increment bound, summed over three coordinates, gives probability at most $C e^{-c L^\eta}$. These estimates apply to the contribution of surviving paths, so a crossing used only on a killed path has no effect. In (11) multiply the initial supremum times the probability bound by the normal speed. Integration over the ball up to $2R_*$ costs only a polynomial in $L$. Combining with the high-speed boundary estimate proves (H3).

This proof uses the fully absorbing boundary. It estimates what reaches the wall before any material interaction. It says nothing about a reaction product born outside the initial support, a radiative flux, a neutral particle, or a particle emitted by a wall.

## Dependence on the choice of magnetic approximations

N-459 allows approximating $B_L$ by convolution after zero extension. Such approximations need not have uniformly bounded derivatives at the wall even if $B_L$ is a nonzero constant in the entire vessel. Smoothing a jump from a nonzero constant to zero on a width tending to zero creates an unbounded derivative there. Smooth $L^1$ approximation with a common $L^\infty$ bound also allows steep oscillatory layers inside the open cells. One cannot deduce the uniform derivative bound on those approximations from the hypotheses on $B_L$ alone.

For existence of a suitable splitting solution it suffices to prescribe the approximations. Near a wall in a smooth patch, extend the scaled field by reflection across the $C^2$ wall in a normal collar and mollify. Bounded first derivatives in the open patch give a Lipschitz extension on smaller patches, and hence a uniform first derivative bound after smoothing. Reflection need not preserve a classical normal derivative at the wall. The resulting local Lipschitz bound is sufficient. Use zero extension elsewhere and a cutoff outside the smaller patches if needed. Interior smooth patches need only local convolution. Uniform bounds are needed in a fixed relative neighborhood of the union of the mode-gradient supports for (H2). For (H3) also require a fixed relative width $2d_0>0$, independent of $L$, on the interior side of the entire wall, with $2d_0<d$. Merely having some smooth neighborhood for each $L$ could allow its relative width to vanish. The mesh is sent to zero at fixed $L$ before the large-size estimates.

The following alternative avoids any selection of locally regular approximants. It gives the estimates for every joint splitting limit built with the approximations allowed by N-459. It also removes the need to discuss the magnetic extension outside the wall in the last, killing step.

### Testing the accumulated magnetic error

At fixed $L$ denote the actual smooth magnetic approximation by $B^{(l)}$ and the prescribed field by $B$. Put $b_l=|B^{(l)}-B|$ in physical variables. Assume $b_l\to0$ in $L^1(D_L)$ and a common supremum bound as in N-459. Choose the regular representative of $B$ on the patches in question. Use the actual smooth field on deterministic flights, but construct $K,T_h,P_j$ and the centered rotation term in (P4) with the **prescribed** field $B$. Outside the required smooth patches in (H4) the corrector is identically zero. In (P1) and (H7) stop before leaving the specified buffered range as in the proof. Conditional centering is unaffected, since the frozen matrices at the beginning of each step are known before its rotation and are orthogonal after removing the scalar damping factor.

On every complete flight inside the domain that uses the velocity recursion, the new estimate in place of (P4) is
$$
 |D_j|\le C(h|e_j|+h^2 M^2/L)
       + C M\int_{\text{step }j} b_l(X(u))\,du ,
$$
where $M$ bounds the speed on the contributing flight. This follows by freezing the prescribed skew matrix at the starting point, adding and subtracting $B(X(u))$, and integrating variation of constants. On a contributing speed band use $M=3R$. For (H7) use $5R_*$. If a step starts outside the support of the frozen coefficient and the corresponding $P_{j+1}(s_j)=0$, the term $P_{j+1}(s_j)\cdot D_j$ vanishes, so no estimate on a magnetic derivative at that point is required. The increment of $P_{j+1}$ is bounded by integrating its spatial and radial derivatives along the flight. These derivatives vanish on the open zero-coefficient neighborhoods of the jumps. Only the speed and the position enter this increment, not the direction of the rotated velocity.

The martingale always includes a rotation if the trajectory was alive and not stopped just before drawing it. A step that later kills can be completed for the purpose of defining the stopped noise. The deterministic comparison for (H6) and for the wall-crossing event only needs to hold on trajectories that survive to launch, since the others contribute zero to the density. Apply the unconditional exponential bound to the noise, without conditioning on survival. For (P1), the step ending at the stopping index lies inside the buffered cell and all terms of the stopped comparison are evaluated before any possible killing.

At fixed $L$ and bounded terminal velocities the speed bound over any reverse history is a finite $M_L$ independent of the mesh and of $l$. This follows from the finite-mode coefficient box and skew symmetry, without using (W2) at the mesh level. The preceding change therefore adds at most $C_L Z_l$ to the deterministic error in the relevant comparison, where
$$
 Z_l=\int_{\text{live reverse portion}} b_l(X(u))\,du .
$$
The constant can depend on the fixed thresholds. One needs only finitely many dyadic bands, the stopping band $2R_*$ and the initial compact velocity range at this $L$. The extra error can be removed in integrated tests as follows.

* For a fixed terminal mesh time and terminal velocities in the bounded set, integrate $\mathbb E Z_l$ against terminal phase volume. For each earlier time, on every fixed realization of the intervening rotation choices the reverse map on live points is injective and volume preserving. The rotations preserve volume in spherical coordinates even when their angles depend on the radius. Hence this integral is at most $S|\mathbb B_{M_L}(0)|\|b_l\|_{L^1(D_L)}$, uniformly in terminal time.
* For the wall integrate against $d\sigma=(v\cdot n)_+dt\,dS_y\,dv$ on the bounded terminal velocity range. The same upper bound holds. To see it, sample one independent choice for every absolute mesh update index. For each wall endpoint this has the prescribed law after retaining only earlier choices. Fix all choices and an earlier time $u$ off the mesh. Map wall points $(t,y,v)$ with $t>u$ for which the reverse path is still live at $u$ to their phase point at $u$. Within each interval containing $t$ the first partial flight has precisely the Jacobian of (10) relative to $d\sigma$. The other inverse flights and inverse angular updates preserve volume on their surviving sets. The images for different terminal hits are disjoint up to null sets, because the forward trajectory starting at $u$ with these fixed choices has just one first exit. This argument uses no derivative of the rotations. Integrating $b_l$ over the images, and then in $u$ and the choices, gives the bound.

Thus on either terminal measure the integral of the probability of $C_L Z_l>\varepsilon$ is at most $C'_L\|b_l\|_1/\varepsilon$ for each fixed $\varepsilon>0$. Use the ordinary corrected inequality with its threshold reduced by $\varepsilon$ on the complementary event and bound the exceptional contribution by the initial supremum. For (H5) one may take $\varepsilon=1/12$, and for (H7) one may take $d_0 L/(4\sqrt 3)$. For (P9) the error also tends to zero in integrated second moment since $Z_l\le S\|b_l\|_\infty$ uniformly in $l$ at fixed $L$. Equivalently use the probability estimate with arbitrary fixed $\varepsilon$, then let $\varepsilon$ decrease to zero. First send $h\to0$ in the nonnegative terminal tests at fixed $L,l$, with the displayed bound on the exceptional contribution. Then $l\to\infty$ removes that contribution. Finally use the limiting coefficient estimates and send $L\to\infty$. This proves the same almost-everywhere bulk and wall inequalities without presuming pointwise convergence of the approximate fields or solutions.

## Consequences for the nested pressure domains

Fix one corrected equilibrium with two nested smooth pressure boundaries and a bounded vessel in the current-free neighborhood, including an exterior collar if an incident estimate is wanted. Dilate this **fixed** geometry by $L$ and evaluate its magnetic field at $x/L$. This keeps its essential supremum fixed and preserves the one-sided smoothness on compact subsets of each region. The static equations are preserved by scaling a current density as $L^{-1}J(x/L)$, pressure as $p(x/L)$ and magnetic field as $B(x/L)$. Indeed curl and stress divergence acquire the factor $L^{-1}$, also distributionally. The Biot–Savart integral has the same scaling by change of variables. This argument imposes no fixed machine-size or total-current budget. For (H2) and (H3) choose gradients supported in smooth cells and a wall separated from the pressure surfaces and the conductors in the smooth exterior. The gradients can overlap both pressure cells in one mode, so the projected interaction can couple the cells.

Use the neutral D, T and electron launch of section 12 of N-459. Take all three collision operators angular, with (H1) if needed. For any family of nested control volumes, suppose each volume either lies in a buffered positive-density core of (P2) or contains a volume at least $cL^3$ of such a core for one fixed $c>0$. Then the lower bounds on particle number and centered thermal energy hold **simultaneously at every radius**, as fractions $1-o(1)$ of the respective initial inventories. For the small cuts integrate (P2) and use the product of the two lower bounds. For the others apply (26) and the mean-flow estimate following it, dividing by an initial inventory bounded below by a constant times $L^3$. This proof does not divide by an infimum of all the cut volumes, which could be zero. With (H2) one gets two-sided estimates by the same argument. These bounds on volume integrals require no surface traces of the solution.

For a fixed smooth internal control volume, the particle and **raw** kinetic energy inventories are Lipschitz in time at each fixed $L$. To see this, (W5) bounds all local polynomial velocity moments at that $L$ uniformly in space and time. Use smooth spatial cutoffs tending to the indicator with uniformly bounded $L^1$ gradient and values in $[0,1]$. In (3) with velocity tests $1,e_s$, first use radial velocity cutoffs and remove them by dominated convergence. The angular and magnetic terms vanish. Each streaming term is bounded in time by the spatial gradient norm times the first or third absolute moment bound, and the electric work term by the spatial volume times a bounded field and first moment. Pass the resulting uniform Lipschitz estimates to the indicator at each time. Thus the cumulative net particle flux and cumulative net kinetic flux, the latter after accounting for electrical work, have integrable rates on each fixed control volume. This argument does not differentiate the centered energy or identify its extra mean-flow term with any prescribed transport model.

## Sources, claims and evidence

Equations (W2), (P1), (P2), (P13), (H2) and (H3) are claimed as complete mathematical proofs under the stated hypotheses. Their continuum proofs are informal. The named declarations below are compiled Lean results in the default library. The finite-duration criterion comes from the user’s question about small thermal transport over a useful pulse. The analytic inputs are the splitting construction, entropy identities and compactness arguments of [N-459, including its sources](circular-absorbing-vpfp.md). The new estimates use elementary convexity, Gaussian integration by parts, finite-dimensional linear algebra and the conditional exponential moment bound proved above. Reversing the angular steps is a finite product probability calculation. No regular stochastic flow for the discontinuous limiting field is assumed.

* [MeshDomain.pitch](../../PlasmaLean/Design/CircularMovingGraphGasPitch.lean) establishes exact discrete free-energy accounting for the speed-dependent six-rotation mixture. [GraphMetric.coil_equilibrium_mesh](../../PlasmaLean/Design/CircularMovingGraphCoilMesh.lean) connects the domains to the corrected coil equilibrium. The outer field is approximated in $L^1$ with a common bound. The inner field has an extension agreeing exactly in the domain.
* [Bath.ModalWork.integrated](../../PlasmaLean/Design/CircularMovingGraphModalWork.lean), [Bath.work_bootstrap](../../PlasmaLean/Design/CircularMovingGraphModalWorkBootstrap.lean) and [Bath.response_lower](../../PlasmaLean/Design/CircularMovingGraphModalWorkGram.lean) check the abstract integration, continuity and matrix estimates under their stated hypotheses. The kinetic derivations of those hypotheses, the angular power estimate and the weak limits are informal. [Bath.angular_floor_limit](../../PlasmaLean/Design/CircularMovingGraphGasFloorLimit.lean) checks (P11) to (P2) with a uniform density cap and finite moments. The reverse flights and peak bounds remain informal.
* For Q-43 the result is affirmative for observable fixed mode spaces. The diagonal extension concerns the estimates in (W2) alone. It does not assert density of modes avoiding a fixed jump neighborhood. The full Dirichlet problem, self-consistent magnetic evolution, collisional momentum exchange, fusion products, wall response and a complete finite-pulse gain calculation remain separate questions. Angular scattering preserves kinetic energy but transfers momentum to an implicit background. The pressure agrees exactly at launch only. The present small-loss mechanism does not require a stellarator field and does not show any advantage over other magnetic geometries.
