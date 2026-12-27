# Reacting transport with the full Dirichlet field and discontinuous launch pressures

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-463` |
| Title | Reacting transport with the full Dirichlet field and discontinuous launch pressures |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `G-10`, `Q-26`, `Q-27`, `Q-28`, `Q-43` |
| Depends on | [N-459](circular-absorbing-vpfp.md) for the absorbing vessel. [N-461](circular-reacting-kinetics.md) for the equations and local laws. [N-462](circular-isobaric-burn.md) only for the application. |
| Dependency requirement | A fixed finite time, angular scattering, fixed bounded magnetic data and compact velocity windows on local rates |
| Produces | Full-field existence, stability relative to reacting cells, work, cumulative heat and a conditional burn application |
| Difficulty | Research. Uniformity as the number of electric modes tends to infinity and control of high-speed current |
| Status | Informal theorem for the stated model. The continuum limit and analytic work estimates are outside Lean. |
| Lean evidence | [Bath.Serre.tensor_lower](../../PlasmaLean/Design/CircularMovingGraphSerreTensor.lean) and scalar estimates in the formalization record. [Burn.Cell.performance](../../PlasmaLean/Design/CircularMovingGraphBurnPerformance.lean) for implications of the local hypotheses. |
| Audit evidence | Independent review checked the tensor, compactness, scaling and reaction hypotheses. Section 6 specifies zero wall trace in the definition of internal flux. |
| Last updated | 2026-12-27 |

[N-464, section 7](circular-poisson-work.md) improves the normalized power in (D5) from $-17/200$ to $-1/7$ for exact launch by localizing the tensor argument in time.

[N-465](circular-buffered-core.md) obtains essential temperature estimates on buffered cores and controls kinetic wall incidence, with additional assumptions on the launch or on speed continuation.

## Purpose

The electric field reacts to charge down to arbitrarily small spatial scales. We want control that survives removal of the projection in [N-461](circular-reacting-kinetics.md), including on data with pressure jumps. The two estimates play different roles. An energy comparison controls the total cost of the interface layers. A positive space-time tensor then bounds the absolute work of the individual species, which does not follow from the signed total work. Section 8 applies both estimates to a specified burn with prescribed cooling.

## 1. Model and conclusions

Use the vessel $D_L=LD$, the fixed finite launch partition $LC_i$, the absorbing Green identity (R4), and the local sources of sections 1–2 of [N-461](circular-reacting-kinetics.md). Assume $L\ge1$, a fixed physical duration $0<S<\infty$, and $\sup_L\|B_L\|_\infty<\infty$. Magnetic jumps are allowed. The constants below can depend on $S$, the fixed domains, the species and collision parameters, the local source bounds, the initial density bound, the reference profiles, the window and cutoff data, and the common magnetic bound. In (R8) use the larger of the perturbed and reference launch bounds for gain-free species. The constants are independent of $L$, of the finite-dimensional electric approximation, and of the scattering approximation.

The reference profiles $F_{si}(t,v)$ are the exact radial solutions of the cell reaction equations (R3). Take nonnegative compactly supported radial launches as there, neutral in each cell. Assume the local reaction terms are supported in one fixed compact velocity ball and depend only on densities there. This is a hypothesis on the actual laws, including any exhaust or relaxation term. The compact product and fuel windows in the two-body example satisfy it. The support of the evolving plasma need not remain in that ball. We do not use the cut-off removal argument for a fixed mode space to remove this hypothesis in the full Dirichlet problem.

Here are the source hypotheses used below. The local law has the form $\mathcal Q_s=P_s-\ell_s f_s$ with nonnegative gain and loss rate, vanishing in vacuum, and is charge conserving at each point. It has the bounded-box $L^1,L^\infty$ Lipschitz bounds, the gain growth condition (R8), the number inequality (R9), the tested velocity-moment continuity, and the radial reference regularity from section 2 of N-461. In particular the reference and its first velocity derivatives are bounded, with a common compact support. It suffices to work with Lipschitz reference profiles. For selected populations we specify one additional condition below. The angular frequency for each species is nonnegative, continuous off zero and bounded by $C(1+r^{-3})$ near zero. Ballistic neutral species are allowed.

The electric problem is now
$$
 -\epsilon\Delta\phi=\rho_c=\sum_s q_s\int f_s\,dv,\qquad
 \phi\in H^1_0(D_L),\qquad E=-\nabla\phi .
 \tag{D1}
$$
The current is $J=\sum_s q_s\int v f_s\,dv$. All integrals and norms in the proof use **physical volume** $dx$ unless normalization by $L^3$ is explicit. Write $F_{L,s}(t,x,v)=F_{si}(t,v)$ on $LC_i$ and $k_s(v)=m_s|v|^2/2$. Choose a fixed $r_0\ge2$ such that the reaction windows and reference supports lie strictly inside $|v|<r_0$. Take smooth nonnegative radial $\kappa_s$ equal to zero through $r_0$ and equal to $k_s$ from $2r_0$ onwards, with $0\le\kappa_s\le k_s$.

Allow initial data $f_s^0\ge0$ of finite mass and second moment with a common $L^\infty$ bound. The initial field $E^0$ solves (D1) with the actual data. Define
$$
 D_{\rm in}=\sum_s\left(\frac12\|f_s^0-F^0_{L,s}\|_{L^2_{x,v}}^2+
                     \int\kappa_s f_s^0\,dx\,dv\right)
                   +\frac{\epsilon}{2}\|E^0\|_2^2,\qquad
 A=L^2+D_{\rm in}.
 \tag{D2}
$$
In (D2) the scale $L^2$ is an area. For exact cell launch $D_{\rm in}=0$, including across discontinuous pressure jumps. The field term in a perturbed launch is essential because the inverse Poisson operator changes scale with the domain.

**Theorem.** There exists a nonnegative solution of (R2), (R4), (D1) with narrowly continuous phase measures, $\phi\in C([0,S];H^1_0(D_L))$, and outgoing densities $h_s$ against $d\sigma=(v\cdot n)_+dt\,dS_y\,dv$. Both $f_s$ and the outgoing densities are bounded by $C_S$. For every $t$,
$$
 \begin{aligned}
 \sum_s\left(\|f_s(t)-F_{L,s}(t)\|_2^2+
       \int_{|v|\ge2r_0}|v|^2 f_s(t)\,dx\,dv\right)
       +\|E(t)\|_2^2
       +\sum_s\int_{\Gamma_t}(1+|v|^2)h_s\,d\sigma
       &\le C_S A,\\
 \sum_s\int (1+|v|^2)|f_s(t)-F_{L,s}(t)|\,dx\,dv
       &\le C_S\big(L^{3/2}\sqrt A+A\big).
 \end{aligned}
 \tag{D3}
$$
Here $\Gamma_t=[0,t]\times\partial D_L\times\mathbb R^3$. The constants apply to every time, with almost-everywhere representatives at that time. For the exact launch the first line divided by $L^3$ is $O_S(L^{-1})$ and the second is $O_S(L^{-1/2})$. This is stability relative to the moving reaction profiles. No uniqueness or continuous dependence between arbitrary weak solutions is asserted.

For the work and energy conclusions assume additionally
$$
 \nu_s(r)\le C(1+r),\qquad r\ge1 .
 \tag{D4}
$$
This includes bounded high-speed frequencies and inverse-cube scattering. Then
$$
 \begin{aligned}
 \sum_s\int_0^S\int_{D_L}|E|\,\big|j_s[f_s]\big|\,dx\,dt
       &\le C_S(A+A^{583/400}),\\
 \sum_s\int_0^S\int_{D_L}|E|
                      \int |v| f_s\,dv\,dx\,dt
       &\le C_S(L^{3/2}\sqrt A+A^{583/400}),\\
 \sum_s\int_{\Gamma_S^U}(1+|v|^2)\,dG_s
       &\le C_{S,U}(A+A^{583/400}).
 \end{aligned}
 \tag{D5}
$$
Here $j_s[z]=\int v z\,dv$. The first-exit bound in the last line concerns any fixed smooth internal $U\Subset D$ dilated to $U_L=LU$, with $\Gamma_S^U=[0,S]\times\partial U_L\times\mathbb R^3$ and the selected law described in section 7 below. Its extra hypothesis holds for the two-body channels in N-461. The field in every estimate is generated by the full population on $D_L$. Multiplication by fixed charges and masses gives the physical work and heat bounds. At exact cell launch the three bounds in (D5) divided by $L^3$ are $O_S(L^{-17/200})$. This also holds for perturbations with $D_{\rm in}=O(L^2)$. More generally they vanish if $A=o(L^{1200/583})$.

## 2. The moving reference and the modulated estimate

For each cell choose a smooth cutoff $\chi_{i,L}$ supported inside $LC_i$, between zero and one, equal to one at distance at least two from the cell complement, and vanishing within distance $1/2$ of it. One construction convolves the indicator of the set of points at distance greater than one with a smooth nonnegative kernel supported in the ball of radius $1/4$. The gradients are uniformly bounded. The union of the transition and discarded strips has physical volume $O(L^2)$ by the reference tubular-volume bound. Let
$$
 H_s(t,x,v)=\sum_i\chi_{i,L}(x)F_{si}(t,v).
$$
This smooths only a comparison function. The cell launch in (D2) and the initial data of the actual kinetic equation retain their jumps. The comparison is radial in velocity and zero near the wall. Uniformly in time,
$$
 \sum_s\left(\|H_s-F_{L,s}\|_2^2+
       \|\mathcal Q_s(t,H)-\partial_tH_s-v\cdot\nabla_x H_s\|_2^2\right)
 \le C_S L^2 .
 \tag{D6}
$$
Indeed the residual is bounded, compactly supported in velocity, and vanishes off the strips by (R3).

We will use an $L^2_v$ Lipschitz estimate for $\mathcal Q$ on the bounded nonnegative density box. It can equivalently be added as a hypothesis. It follows here from the two stated Lipschitz bounds. For input tuples $u,w$, let $u_b$ equal $u$ where $|u-w|\le b$ and $w$ elsewhere, using the Euclidean norm on species. The $L^\infty$ norm of $\mathcal Q(u_b)-\mathcal Q(w)$ is at most $C b$, while the $L^1$ norm of $\mathcal Q(u)-\mathcal Q(u_b)$ is at most $C\int_{|u-w|>b}|u-w|$. Thus the size of the set where $|\mathcal Q(u)-\mathcal Q(w)|>2Cb$ is bounded by $C' b^{-1}\int_{|u-w|>b}|u-w|$. Integrate the distribution function with weight $b\,db$ and use Fubini. This yields the asserted square-norm estimate with constant independent of $x,L$.

### Approximating solutions

At fixed $L$ choose nested finite spans $V_j$ of smooth compactly supported potentials with dense union in $H^1_0(D_L)$. Approximate $B_L$ by smooth fields $B_j$ converging in $L^1$ with a common supremum bound. Use the bounded jump operator $\mathcal A_{s,\delta_j}=\delta_j^{-1}(\mathcal P_{s,\delta_j}-I)$ from N-461 with $\delta_j\downarrow0$. Here $\mathcal P$ averages the six rotations about the three coordinate axes by angles of both signs with magnitude $\min(1,\sqrt{6\delta_j\nu_s(r)})$. It is a volume-preserving Markov average, self-adjoint on $L^2_v$, and it fixes every radial function. For ballistic species use the identity average.

Initially take the given data truncated to $|v|\le j$ for $j$ above the reference radius. For each finite approximation construct the continuous-time solution as in section 3 of N-461. For nonneutral perturbed launch add the projected initial field coefficients to the right side of (R12). This is the only change in the fixed point. In fact (R13) now holds with the initial charge vector subtracted on the left, by (R9). The invariant coefficient bound can depend on the finite mode space, on $L$ and on the initial data. To recall the construction, for a continuous trial field the smooth killed flights give positive $L^1$ and $L^\infty$ contractions. The bounded jump and reaction terms give a local positive mild solution by adding a constant to the loss on each bounded box. The jump propagator is an average over ordered rotations separated by those flights. Discard reaction losses and use (R8) to get $\|f_{s,j}\|_\infty\le C_S$ uniformly, including the outgoing trace along characteristics. This also bounds the gain-free species by their initial suprema. At this fixed approximation all velocities lie within the larger of the initial and gain supports enlarged by the time integral of the maximum electric acceleration. The current map is continuous by strong $L^1$ dependence of the killed flow on the trial coefficients and Gronwall. Its image is equicontinuous on a coefficient envelope obtained by integrating the first-moment bound. Schauder gives the fixed point. Those steps use only finite-dimensional bounds and no regularity estimates for the growing projections.

For this paragraph drop $j$ on the approximating solution and projected field. Since charge is locally conserved, the projected continuity equation tested against the grounded basis gives
$$
 \frac{d}{dt}\frac{\epsilon}{2}\|E(t)\|_2^2
     =-\int_{D_L} E\cdot J\,dx .
 \tag{D7}
$$
Indeed if $\phi=\sum_i c_i(t)\psi_i$ in a physical basis with Gram matrix $G_{ik}=\epsilon\int\nabla\psi_i\cdot\nabla\psi_k$, then $(G\dot c)_i=\int\nabla\psi_i\cdot J$. The wall term is zero since the basis functions vanish there.

Put $d_s=f_s-H_s$ and
$$
 \mathscr D(t)=\sum_s\left(\tfrac12\|d_s(t)\|_2^2+\int\kappa_s f_s(t)\,dx\,dv\right)
                  +\tfrac{\epsilon}{2}\|E(t)\|_2^2 .
$$
The bulk density is absolutely continuous along almost every deterministic flight between hits, even with the bounded jump generator and the discontinuous launch. Its derivative there is the sum of the jump and reaction sources. This follows directly from (R11) by pullback and Fubini. Applying the ordinary chain rule on the live intervals and the first-exit area formula gives the identity for its squared difference from $H_s$. The outgoing square is $h_s^2$ since $H_s$ vanishes on the wall. The incoming square is zero. This argument uses neither differentiability of $f_s^0$ nor a renormalization claim about the limiting solution.

The jump term is $\int d_s\mathcal A_{s,\delta_j}d_s\le0$ since $\mathcal A H_s=0$. Angular and magnetic terms annihilate the radial cutoff observable $\kappa_s$, and $\kappa_s\mathcal Q_s=0$ on the reaction window. Combine the square estimate, the identity for $\kappa_s$ and (D7). With $R_s=\mathcal Q_s(t,H)-\partial_tH_s-v\cdot\nabla_xH_s$ the resulting inequality is
$$
 \begin{aligned}
 \mathscr D'(t)
 &+\sum_s\int_{\partial D_L\times\mathbb R^3}
   (\tfrac12 h_s^2+\kappa_s h_s)(v\cdot n)_+\,dS_y\,dv\\
 &\le\sum_s\int d_s\big(\mathcal Q_s(t,f)-\mathcal Q_s(t,H)+R_s\big)\,dx\,dv\\
 &\quad+\sum_s\frac{q_s}{m_s}\int d_s E\cdot
     (\nabla_v\kappa_s-m_s v-\nabla_v H_s)\,dx\,dv .
 \end{aligned}
 \tag{D8}
$$
The first two terms in the electric bracket arise by subtracting the full work in (D7) from the cutoff work. Since $\nabla_v\kappa_s-m_sv$ is compactly supported and odd, its integral against the radial $H_s$ vanishes. That is why $d_s$ replaces $f_s$ there. The third term is the force in the equation for $d_s$. All terms in the bracket have a uniformly bounded $L^2_v$ norm at every $(t,x)$. Cauchy–Schwarz in $v$ and then $x$, the local $L^2$ Lipschitz estimate and (D6) bound the right side by $C_S(\mathscr D+L^2)$.

The projected initial electric energy is at most the full energy of the truncated data. At fixed $L$ their densities converge in $L^{5/3}_x$ by the bounded-density moment interpolation (7) of N-459 applied to the discarded tail. Thus the full initial fields converge strongly in $L^2$, and the initial discrepancies have limsup at most $C A$. Gronwall in (D8) gives uniformly for all sufficiently large approximation indices
$$
 \sup_{t\le S}\mathscr D(t)
       +\sum_s\int_{\Gamma_S}(\tfrac12 h_s^2+\kappa_s h_s)\,d\sigma
 \le C_S A .
 \tag{D9}
$$
The low-speed wall mass and kinetic energy are also $O_S(A)$. On $|v|\le2r_0$ use Cauchy–Schwarz and $\sigma(\Gamma_S\cap\{|v|\le2r_0\})\le C_S L^2$. This costs $C_S L\sqrt A\le C_S A$. Larger speeds are controlled by $\kappa_s$. In the volume, comparison to $F_L$ follows from (D6), and on bounded speeds the $L^1$ cost is at most $C L^{3/2}\sqrt A$ by Cauchy–Schwarz. On the complement (D9) controls the weighted first power directly. These are the estimates in (D3) for the approximations.

## 3. Passage to the full field

Work first at one fixed size $L$. The bounds above give uniform-in-index bulk density bounds, total second moments, spatial densities in $L^\infty_t L^{5/3}_x$, and electric fields in $L^\infty_t L^2_x$. The wall measures are tight by their second moments. They are uniformly small on short time intervals by the $L^2(d\sigma)$ estimate on each velocity ball and the tail bound on its complement. They converge along a subsequence with domination by $C_S d\sigma$ and no atom in time.

In (R4) tested on a fixed compact velocity set the electric integral over a time interval is bounded by its length times a fixed constant by the density bound and the $L^2$ estimate. The magnetic and reaction integrals have the same property. Near $v=0$ the angular difference quotients on smooth tests are bounded by $C\nu_s(r)r$ by the centered second-difference formula. This is uniformly integrable against the densities there. On all other compact speed bands the quotients converge uniformly to $\nu_s\Delta_{\mathbb S^2}$ on smooth tests. Arzelà–Ascoli on a countable dense set of test functions and the uniform second moments now yield narrow convergence of paths uniformly in time, as in N-459. All times along the same subsequence have the stated supremum bounds on phase density. The first velocity moments converge on continuous tests by their uniform tails. Every time prefix of the exit measures converges.

The unit ball of $H^1_0(D_L)$ for the gradient norm is precompact in $L^{5/2}$ by Rellich and Sobolev. Its finite smooth nets in $L^{5/2}$ and the uniform $L^{5/3}$ charge bound turn uniform convergence on continuous spatial tests into convergence of the charge paths in $C_tH^{-1}$. They also give continuity of the limit in this space. If $\mathcal K$ is the full Dirichlet solution operator and $\Pi_j$ denotes energy-orthogonal projection onto $V_j$, then $\phi_j=\Pi_j\mathcal K\rho_{c,j}$. The projections converge strongly to the identity, uniformly on the compact set $\{\mathcal K\rho_c(t):0\le t\le S\}$. Hence $E_j\to E$ in $C_tL^2_x$ and (D1) holds at every time. Strong $L^1$ convergence of the fields permits passage in the force terms on bounded velocity sets by approximating the limiting coefficients by continuous functions there and using the common density bound.

Local reaction products require an additional step. As in the Fourier argument of section 4 of N-461, localize $f_{s,j}$ by a smooth compact cutoff in the open time-space cylinder and a smooth radial cutoff away from zero and infinity. The localized transport derivative is bounded in $L^2_{t,x}H^{-2}_v$. In the present argument the electric coefficient is only bounded in $L^2_{t,x}$, which suffices since the localized force is a velocity divergence of $E_j f_{s,j}$ and $f_{s,j}$ is uniformly bounded. For the angular part, centered rotation differences divided by the step parameter map $H^2_v$ to $L^2_v$ on this band with a uniform bound, by the integral difference formula and preservation of volume under rotation through a radius-dependent angle. The radial localization commutes with them. The reaction terms are bounded locally.

For clarity, if the localized unknown and derivative are $u_j,g_j$, then $i(\tau+v\cdot\xi)\widehat u_j=\widehat g_j$ after Fourier transform in time and space. With a smooth velocity test and frequencies of norm above $R$, the region $|\tau+v\cdot\xi|\le2\eta|(\tau,\xi)|$ has velocity volume at most $C\eta$ on the test support. Outside it use a smooth complementary cutoff and divide the test by the transport symbol. Its $H^2_v$ norm is bounded by $C/(\eta^3 R)$. Plancherel bounds the squared Fourier tail of the moment by $C(\eta+\eta^{-6}R^{-2})$. Compact support and the translation criterion give strong $L^2_{t,x}$ compactness. Restore the velocity origin and strips near the time and space boundaries using the density bound. An exhaustion and a countable determining set give convergence of all continuous velocity moments on the reaction window for almost every $(t,x)$. The tested continuity assumption and dominated convergence pass the reaction source in (R4), without requiring strong convergence of the kinetic densities.

The limiting Green identity follows at all prefixes. For velocity-independent spatial tests, first pass to the full field on compact velocity sets. Then take radial outer cutoffs tending to one in the limiting equation. First moment tails handle streaming. The angular and magnetic terms vanish on each cutoff. The electric error is bounded by $C R^{-1}\int_0^S\int |E|\rho_s$, finite before multiplication by $R^{-1}$ by the fixed-size $p=3$ estimate in section 4. This requires neither (D4) nor a corresponding bound uniform in the Galerkin index. The squared discrepancy in (D9) is lower semicontinuous at each time by the dual formula for the $L^2$ norm against compact tests. Nonnegative weighted moments pass by truncation. The exit squares are lower semicontinuous by the same dual formula against $d\sigma$, and the field energies converge. This proves (D3) in the limit. No passage through $\int E_j\cdot J_j$ was used.

## 4. A positive tensor on high speeds

The rest of the argument is on the full limiting equation, assuming (D4). Put $r=|v|$, $\rho_s=\int f_s\,dv$ and
$$
 n_{s,R}=\int_{r>R} f_s\,dv,\qquad
 u_{s,R}=\int_{r>R} r f_s\,dv,\qquad R\ge 2r_0.
$$
We shall use the following immediate bounds at every time,
$$
 \|n_{s,R}\|_1\le C_S A/R^2,\qquad
 \|n_{s,R}\|_{5/3}\le C_S A^{3/5},\qquad
 \|u_{s,R}\|_{5/4}\le C_S A^{4/5}.
 \tag{D10}
$$
The last two are (7) of N-459 applied to the cut density and (D3).

For the Dirichlet Laplacian we use the bounded inverse $W^{-1,p}\to W^{1,p}_0$ on a bounded $C^1$ domain, as stated in [Shen and Wallace, Theorem 5.1, p. 14](https://arxiv.org/pdf/2209.00192#page=14). Applied first at $p=3$ and fixed $L$ it gives $E\in L^\infty_t L^3_x$ from $\rho_c\in L^\infty_t L^{3/2}_x$ using $W^{1,3/2}_0\hookrightarrow L^3$. Thus $\int_0^S\int |E|\rho_s<\infty$ already, without a kinetic power estimate. This observation will avoid circularity below. For $p=6$ the same theorem on $D$ and $W^{1,6/5}_0\hookrightarrow L^2$ give the scale-independent estimate
$$
 \|E(t)\|_{L^6(D_L)}\le C\|\rho_c(t)\|_{L^2(D_L)}
 \tag{D11}
$$
whenever the right side is finite. To see the scaling, write $\Phi(y)=\phi(Ly)$. The estimate for $\nabla_y\Phi$ on $D$ has source $L^2\rho_c(Ly)/\epsilon$. Both sides have the same scaling factor $L^{1/2}$ relative to the physical norms. Uniqueness identifies the solutions at these exponents with (D1).

We use [Serre, *Divergence-free positive symmetric tensors and fluid dynamics*, Theorem 2.3, inequality (11), p. 12](https://arxiv.org/pdf/1705.00331#page=12). In four dimensions it implies
$$
 \int_{\mathbb R^4}(\det \mathbb T)^{1/3}\le C
      \|\operatorname{Div}\mathbb T\|_{\mathcal M(\mathbb R^4)}^{4/3}
 \tag{D12}
$$
for compactly supported integrable positive semidefinite symmetric tensors whose row divergence is a finite vector measure. Indeed convolve the zero-extended tensor in all four variables with a nonnegative smooth compactly supported approximate identity. Apply (11) to the resulting smooth positive tensor in a larger ball where the outer normal trace is zero. Convolution does not increase the total variation of the divergence measure. Almost-everywhere convergence and Fatou give (D12). This avoids any prior $L^{4/3}$ assumption on the tensor. The convex domain used here is the larger ball, and there is no convexity assumption on the vessel.

Fix a species and a smooth radial cutoff $0\le\chi_R\le1$ vanishing through speed $R$, equal to one from $2R$, with $|\nabla_v\chi_R|\le C/R$. In the space-time coordinate $z=Rt$ put
$$
 b_R(v)=(1,v/R)^\top,\qquad
 \mathbb T_R(z,x)=\int\chi_R(v) f_s(z/R,x,v)\,
                                    b_R(v)b_R(v)^\top\,dv
 \tag{D13}
$$
on $(0,RS)\times D_L$ and extend by zero. It is positive semidefinite, symmetric and integrable by the second moments. Write $n=\int\chi_R f_s\,dv$. At positive $n$ let $C_v$ denote the covariance of the probability law $\chi_R f_s\,dv/n$ in the original velocity variable. This covariance is positive definite since the law has a density. Centering the lower three coordinates of the matrix gives
$$
 \det\mathbb T_R=\frac{n^4}{R^6}\det C_v .
$$
At least half the law lies in the ellipsoid $(v-\bar v)^\top C_v^{-1}(v-\bar v)\le6$ by Markov's inequality, since the mean of this quadratic form is three. Its volume is a constant times $\sqrt{\det C_v}$. The uniform phase density bound thus gives $n\le C_S\sqrt{\det C_v}$. Consequently $(\det\mathbb T_R)^{1/3}\ge c_S n^2/R^2$, also at vacuum. Combining with $dz=R\,dt$ gives
$$
 \|n_{s,2R}\|_{L^2_{t,x}}
 \le C_S R^{1/2}\|\operatorname{Div}\mathbb T_R\|_{\mathcal M}^{2/3}.
 \tag{D14}
$$

### The divergence includes the wall and both time slices

To compute it, test (R4) by $\chi_R(v)b_{R,i}(v)\zeta(Rt,x)$ for each row $i$ and arbitrary smooth compactly supported $\zeta$ on $\mathbb R^4$. Initially add an outer radial cutoff tending to one. The streaming terms need at most the second moment. Derivatives of the velocity factors, including those from the outer cutoff, are bounded by $C/R$ on $r>R$. The electric term is integrable by $\int |E|\rho_s<\infty$, and (D4) controls the angular term. Thus removal of the outer cutoff is justified, including at the wall and endpoints by (D3). The transport derivative of $\zeta(Rt,x)$ is exactly $R\,b_R\cdot\nabla_{z,x}\zeta$, absorbing the factor from $dz=R\,dt$. The resulting bound is
$$
 \|\operatorname{Div}\mathbb T_R\|_{\mathcal M}
 \le C_S\left(\frac{A}{R}+\frac1R\int_0^S\!\int_{D_L}|E|n_{s,R}\,dx\,dt\right).
 \tag{D15}
$$
The terms are as follows.

* At either time endpoint and at the wall the weight is bounded by $C r^2/R^2$ on $r>R$. Together these contributions are at most $C_S A/R^2$. The wall contribution is required by the zero extension.
* The magnetic derivative of a radial function vanishes. Acting on the lower three entries of $b_R$ it costs $C r/R$, giving $C_S A/R^2$.
* The angular action vanishes on the first entry and is $-2\nu_s(r)\chi_R v/R$ on the others. Its integrated absolute value is at most $C_S A/R$ using (D4). The reaction support is disjoint from the cutoff.
* The electric derivative of $\chi_R b_{R,i}$ costs $C/R$ on $r>R$, producing the last term of (D15).

In particular the divergence is a finite measure even before (D11) is used. The distributional estimate and mollification in (D12) now justify (D14) for the actual tensor.

## 5. Closing the density and work bounds

Define
$$
 Y=\|\rho_c\|_{L^2_{t,x}}+\sum_s\|n_{s,2r_0}\|_{L^2_{t,x}} .
$$
This is finite at fixed $L$ by (D14)–(D15) at $R=2r_0$ and bounded phase density at the remaining bounded speeds. We next obtain an estimate with constants independent of $L$. In the low-speed part of $\rho_c$ through $2r_0$ the reference cancels exactly by cell neutrality and compact support. By (D3) its $L^2_{t,x}$ norm is bounded by $C_S\sqrt A$. For speeds $2r_0<r\le2R$ the mass density is bounded pointwise by $C_S R^3$ and has $L^{5/3}_x$ norm at most $C_S A^{3/5}$ by (D10). Its $L^2_{t,x}$ norm is therefore bounded by $C_S(AR)^{1/2}$, using $n^2=n^{5/3}n^{1/3}$. Summing gives
$$
 Y\le C_S(AR)^{1/2}+C\sum_s\|n_{s,2R}\|_{L^2_{t,x}} .
 \tag{D16}
$$
Interpolating the first two inequalities of (D10) with weights $7/12,5/12$ yields
$$
 \|n_{s,R}\|_{L^\infty_t L^{6/5}_x}
 \le C_S A^{5/6} R^{-7/6}.
$$
Thus (D11), Cauchy–Schwarz in time and (D15) give
$$
 \|\operatorname{Div}\mathbb T_R\|_{\mathcal M}
 \le C_S\left(A/R+Y A^{5/6} R^{-13/6}\right).
$$
Use (D14) and (D16) to obtain
$$
 Y\le C_S\left((AR)^{1/2}+A^{2/3}R^{-1/6}
                + A^{5/9}R^{-17/18} Y^{2/3}\right).
$$
Young's inequality absorbs half of $Y$ at a cost $C_S A^{5/3}R^{-17/6}$. Choose $R=2r_0 A^{7/20}$. The first and last powers of $A$ are both $27/40$ and the middle one is smaller. This proves
$$
 Y+\|E\|_{L^2_t L^6_x}\le C_S A^{27/40}.
 \tag{D17}
$$

For the actual high-speed work, interpolate the field between its $L^\infty_t L^2_x$ bound from (D3) and (D17) with spatial weights $1/10,9/10$. By (D10),
$$
 \begin{aligned}
 W&:=\sum_s\int_0^S\!\int_{D_L}|E|\, u_{s,2r_0}\,dx\,dt\\
 &\le C_S A^{4/5} \|E\|_{L^1_t L^5_x}
 \le C_S A^{4/5+1/20+(9/10)(27/40)}
 = C_S A^{583/400}.
 \end{aligned}
 \tag{D18}
$$
The compact-speed current of each species equals the corresponding integral of $v(f_s-F_{L,s})$ by radiality. Its $L^\infty_t L^2_x$ norm is bounded by $C_S\sqrt A$ by (D3), so its product with $|E|$ costs only $C_S A$. If the absolute value is taken inside the velocity integral, use instead the pointwise bound on the compact-speed first moment and $\|E\|_{L^1_{t,x}}\le C_S L^{3/2}\sqrt A$. These are the first two bounds in (D5). No exchange of an unbounded work integral with the approximation limit occurs.

## 6. Energy identities and local inventory consequences

Assume (D4). Let
$$
 K_s=\int k_s f_s\,dv,\quad Q_s^{\rm kin}=\int v k_s f_s\,dv,\quad
 B_s^{\rm kin}=\int k_s\mathcal Q_s(t,f)\,dv .
$$
The global kinetic energy identity for each species follows from (R4) by radial cutoffs of $k_s$. All velocity gradients are bounded by $C|v|$ and the angular and magnetic terms vanish. The electric term passes by the second estimate in (D5). The other terms pass by (D3) and reaction support. The identity holds for each prescribed endpoint.

For localization it suffices to know $\int_0^S\int |v|^3 f_s<\infty$ at the fixed size, without a uniform size estimate. This also follows as in section 9 of N-459. Set $y=x-x_0$, $r=|v|$ and use a smooth radial nonincreasing outer cutoff $\eta_R$ equal to one through $R$ and zero beyond $2R$. Test with
$$
 \Psi_R=e^{\gamma |y|^2}(y\cdot v)\langle v\rangle\,\eta_R .
$$
For $r\ge1$ the combined streaming and collision derivative is
$$
 e^{\gamma |y|^2}\langle v\rangle\eta_R
 \big[r^2+2\gamma(y\cdot v)^2-2\nu_s(r)y\cdot v\big]
 \ \ge\ \tfrac12 r^3\eta_R
$$
if $\gamma\ge 1+\sup_{r\ge1}(\nu_s(r)/r)^2$. The small-speed contribution is bounded by $C_L(1+r^{-2})$ against bounded phase density. Endpoint, exit, magnetic and reaction terms are bounded by (D3), fixed-size boundedness of $B_L$, and the source bounds. The electric term is integrable uniformly in $R$ at this fixed size since $|\nabla_v\Psi_R|\le C_L\langle v\rangle$, by (D5) and $\int |E|\rho_s<\infty$. Rearranging and taking $R\to\infty$ proves the assertion. The possibly very large factor depending on $L$ in this argument is not used in (D17) or (D18).

Consequently the individual local equation
$$
 \partial_t K_s+\nabla\cdot Q_s^{\rm kin}=q_s E\cdot j_s+B_s^{\rm kin}
 \tag{D19}
$$
holds with the Green identity on the closed vessel, including outgoing weight $k_s h_s\,d\sigma$. Indeed spatially dependent tests times radial cutoffs of $k_s$ now pass as well. For the total energy set
$$
 \mathcal U=\sum_s K_s+\frac{\epsilon}{2}|E|^2,\qquad
 \mathcal P=\sum_s Q_s^{\rm kin}+\phi(J+\epsilon\partial_t E).
$$
The third moment and bounded phase densities give $J\in L^{3/2}_{t,x}$ by velocity splitting. At a point with local third moment $M_3$, the absolute first moment is bounded by $C\|f_s\|_\infty^{1/3}M_3^{2/3}$. The continuity equation for charge holds by (R9). Applying the inverse Dirichlet operator at exponent $3/2$ to $\partial_t\rho_c=-\nabla\cdot J$ yields $\partial_t E\in L^{3/2}_{t,x}$. Also $\phi\in L^\infty_t W^{1,3}_0$ at fixed size as in section 4. Thus $C=J+\epsilon\partial_t E$ has vanishing divergence and can be tested against $\chi\phi$ for smooth $\chi$ even at the wall, by density in $W^{1,3}_0$. This gives
$$
 \int\phi C\cdot\nabla\chi=\int\chi E\cdot J+\epsilon\int\chi E\cdot\partial_t E.
$$
The time product rule for $|E|^2$ follows by mollification in time with the conjugate exponents $3,3/2$, using $E\in C_tL^2_x$ to identify all endpoint values. Adding to (D19) gives, on every prefix,
$$
 \left[\int\chi\mathcal U\,dx\right]_0^t+
 \sum_s\int_{\Gamma_t}\chi k_s h_s\,d\sigma
 =\int_0^t\!\int_{D_L}
  \left(\mathcal U\partial_{t'}\chi+\mathcal P\cdot\nabla\chi+
                         \chi\sum_s B_s^{\rm kin}\right)dx\,dt' .
 \tag{D20}
$$
In the two-body model of (R19)–(R21) the summed source is $Q_f\mathcal R_f(f)$. Alpha–electron transfer has opposite signs in the two individual laws. Other models must include their actual source moments.

Write $M_L=C_S(L^{3/2}\sqrt A+A)$. By (D3), all individual number and kinetic energy inventories differ from their evolving reference inventories by at most $M_L$, uniformly over times and measurable subregions. The same estimate, with altered constant, holds after time integration for differences of the number and kinetic source terms, by compact reaction support and local $L^1$ Lipschitz continuity. It holds also for any actual scalar event rate that is Lipschitz on these boxes in $L^1$.

For a smooth subregion strictly inside the vessel, define signed outward flux over $[t_0,t_1]$ by the limit of minus the space-time integral of flux dotted with $\nabla\chi_n$ where $\chi_n\in C_c^\infty(D_L)$, $0\le\chi_n\le1$, tend almost everywhere to its indicator. The zero wall trace matters. Adding a shrinking strip with trace one on the wall would preserve almost-everywhere convergence but subtract the outgoing wall contribution. The time-integrated divergence is in $L^1$ by the identities above, proving existence and independence of that limit. The cell reference exactly satisfies the number and kinetic inventory equations without spatial transport. Subtracting those reference identities gives the following uniform estimates on any such region and interval.
* Signed particle flux is bounded in absolute value by $C M_L$, with the reaction number change included in computing the flux.
* Signed individual kinetic flux has absolute value at most $C M_L+C_S A^{583/400}$ by (D19) and (D5).
* Signed total kinetic plus electric flux has absolute value at most $C M_L$ by (D20), including the endpoint field energy from (D3).

These are estimates of signed integrals and make no assertion about a pointwise normal trace of an $L^1$ vector field. For a positive-temperature reference with fixed positive inventory in a reference cell, the discrepancy also controls the loss in centered thermal energy after integration. In fact the bulk-flow debit satisfies
$$
 \frac{|j_s|^2}{\rho_s}\le C\int(1+|v|^2)|f_s-F_{L,s}|\,dv .
$$
To check this, let $\rho_*=\int F_{L,s}\,dv$. When $\rho_s\ge\rho_*/2$, use $j_s=\int v(f_s-F_{L,s})\,dv$ and Cauchy–Schwarz, since $\int|f_s-F_{L,s}|\le3\rho_s$. Otherwise the low-speed second moment is at most $4r_0^2\rho_s\le4r_0^2\int|f_s-F_{L,s}|$, and the high-speed second moment is already part of the difference. Apply $|j_s|^2/\rho_s\le\int |v|^2 f_s$ in this latter case. Vacuum contributes zero.

## 7. First exits without changing the reacting field

Fix a bounded smooth $U\Subset D$ and let $U_L=LU$. For this statement assume in addition that for tuples $0\le z\le f$ on the velocity window the tested moments of $P_s(t,f)$ and $\ell_s(t,f) z_s$ are continuous under simultaneous convergence of continuous velocity moments of $f,z$ on bounded density boxes. For the two-body models this follows by the same separated-kernel argument as in N-461, with the density in the lost species position replaced by $z_s$. It also holds for compact moment-dependent loss coefficients continuous in those moments and in velocity.

At every approximation keep the previously constructed full solution and its common field. Define $g_s$ on $U_L$ by the same angular and flight operators, the actual initial population there, and zero incoming data on $\partial U_L$. Use the linear source
$$
 \beta P_s(t,f)-\ell_s(t,f)g_s,\qquad \beta\in\{0,1\}.
 \tag{D21}
$$
The choice $\beta=0$ counts first exits of the original particles still present in this species without a loss event. The choice $\beta=1$ also admits gains created inside the region, treating each gain as a new entry into the selected population at birth. For a velocity-reset law this convention starts a new selection on each gain. No particle is removed from the actual field calculation by crossing $\partial U_L$. The first-exit assertion concerns these absorbing identities. It does not track individual ancestry across arbitrary reactions.

Existence and comparison for this linear equation follow from the positive propagator in (R11) with bounded nonnegative attenuation. Equivalently, on each reverse history use the attenuated launch value and integrated nonnegative gains, with the history stopped at the first backward hit of the new boundary. The same history in the full vessel has additional nonnegative contributions before the stop. Thus $0\le g_s\le f_s$ after zero extension, and the first-exit density on $\partial U_L$ is at most $C_S$ with respect to $(v\cdot n_U)_+dt\,dS_y\,dv$. Denote its measure by $G_s$.

The passage to the limit needs tightness of $G_s$ **before** the high-speed bound in (D18) is available. At fixed $L$, test the selected Green identity on any prefix by $\langle v\rangle^{1/2}\eta_R(v)$ with a nonnegative smooth radial nonincreasing outer cutoff. The magnetic and angular terms vanish. The velocity gradient is bounded by $C\langle v\rangle^{-1/2}$ uniformly in $R$. For each approximating solution write $K(x)=\int |v|^2 f_s\,dv$. Splitting at a radius $b>0$ and then taking the infimum gives
$$
 \int\langle v\rangle^{-1/2}g_s\,dv
 \le \inf_{b>0}\big(C\|f_s\|_\infty b^{5/2}+b^{-5/2}K(x)\big)
 \le C\|f_s\|_\infty^{1/2}K(x)^{1/2}
$$
with zero cases by limits. The left side is uniformly in $L^2_x$ at fixed $L$ by (D3). Use the $L^2_x$ field estimate, discard the terminal nonnegative contribution, bound the compact gain by its uniform supremum and discard the loss. Monotone convergence gives a uniform fixed-size bound on $\int\langle v\rangle^{1/2}\,dG_s$. This gives tightness, and together with the local wall density bound gives uniform smallness on short time intervals. As in section 3 we obtain convergence of paths and exit measures jointly with the unlabelled equation. Apply the same Fourier averaging argument on the interior of $U_L$ to $g_s$ as well as $f_s$, since the selected source is uniformly bounded on the common reaction window. The additional tested continuity assumption then gives (D21) in the limit. Domination and the first-exit wall density bound pass by nonnegative compact tests. A fixed finite family of selections can be made simultaneously. For any other fixed region extract the selections along a further subsequence of the same unlabelled approximation, leaving its limiting $f,E$ unchanged.

Now work on the limit. The wall integral of $1+|v|^2$ over $|v|\le 4r_0$ is $O_{S,U}(L^2)$ by the selected wall density bound and area scaling. To treat larger speeds use a smooth radial test
$$
 w_s(v)=k_s(v)\zeta(|v|/(2r_0)),
$$
where $\zeta$ takes values in $[0,1]$, vanishes through one and equals one from two onwards. Its gradient is bounded by $C|v|\mathbf1_{|v|>2r_0}$. Apply it through any prescribed time, first with a nonincreasing outer radial cutoff and then without that cutoff. The magnetic and angular terms vanish. There is no contribution from (D21). The electric term passes by domination by the actual high-speed work (D18). The initial integral is at most $C A$ and the terminal bulk contribution is nonnegative. Monotone convergence on the wall proves the final bound of (D5). The particle number at high speed is smaller by a fixed factor than the corresponding kinetic moment. Each selected work integral with absolute velocity inside is also bounded by the second line of (D5), since $g_s\le f_s$. The exact selected energy identity follows by the same radial cutoff on $k_s$ without the inner cutoff, adding the actual kinetic moment of (D21).

### Limits of the estimates

These estimates keep the true jumps in the launch and the full grounded Dirichlet field. They supply cumulative particle and kinetic losses, including first exits under (D21), and integrated work and inventory bounds. They do not yield the pointwise interior approximation or the peak wall density estimate obtained for fixed electrostatic projections. A normalized $O(L^{-1})$ discrepancy in the first line of (D3) is compatible with order-one errors on a fixed-width layer around an interface. The theorem is for fixed physical time with compact velocity windows for the nonlinear reactions. It leaves the behavior of reactions outside these windows, magnetic evolution, equilibrium response and quantitative gain at an engineering size as separate questions.

## 8. The controlled burn with the full field

Take the two populated pressure cells and vacuum of [N-462](circular-isobaric-burn.md), with its exact launch and the common controller in global density units. Fix $9.75\le S\le10$ seconds. Keep (D4) and prescribe the magnetic field as in section 1. The following is an application for one definite extension of the local source law.

Let $a_s(v)$ be smooth radial functions in $[0,1]$ equal to one on a neighbourhood of all reference and gain supports and zero outside a larger ball. In the entire local recipe of N-462, including the availability checks, cutoff factor, schedule selection and all ledger rates, use inputs $u_s=a_s f_s$. In particular the loss term at velocity $v$ is $-\ell_s(t,u)a_s(v) f_s(v)$, the removed ash energy uses $\int K_A a_A f_A\,dv$, and the two electron exhaust losses per ash use this same restricted state. Evaluate the common factor of N-462 only once. The actual populations, their charge in (D1), their currents, pressures, kinetic inventories and their wall contributions are **unrestricted**. Particles above the local interaction windows still drift, scatter and create electric fields.

This defines the compact-window law used here. The homogeneous solutions and all their power accounts are unchanged. Charge and kinetic source identities hold pointwise because they hold for every input tuple $u$, and all the outputs are retained. The hypotheses in section 1 follow from the box estimates in N-462, including the two-body change of variables on convex incoming sections at fixed relative velocity. For (D21), test the gains as in that note. In the loss terms one of the inputs is now $a_s g_s$. The continuity proof for continuous kernels by separated functions still applies to this mixed product. The other coefficients depend continuously on compact velocity moments with the prescribed positive denominator extensions. The same reasoning and the $L^1$ bound for changes of products on bounded boxes give the required $L^1$ Lipschitz estimates for the scalar ledger rates.

For precision let $\langle r\rangle_L=L^{-3}\int_0^S\int_{D_L} r\,dx\,dt$ in the global units of N-462, and $\mathcal N=\sum_i |C_i|N_i>0$ for the two populated cells. In the rest of this section $R,D,L_f,H,Q$ are the reaction count rate, deposited electron heat rate, incident fuel cost rate, absorbed auxiliary power and fusion energy from that note. The common rate factor is included. Put
$$
 I_L=50\mathcal N+\langle H\rangle_L.
$$
The charge for startup includes the same preparation allowance. By (D3) and the Lipschitz bounds, for $r=R,D,L_f,H$,
$$
 \left|\langle r\rangle_L-
       \sum_i |C_i|\int_0^S r(t,F_i(t))\,dt\right|
    \le C_S L^{-1/2}.
 \tag{D22}
$$
Both denominators are at least $50\mathcal N$. The two limiting ratios exceed $13.08$ and $2.33$ by N-462, since the cell inequalities add with the respective positive absorbed energies as weights. Thus for all sufficiently large $L$,
$$
 \frac{Q\langle R\rangle_L}{I_L}>13,\qquad
 \frac{\langle D-L_f\rangle_L}{I_L}>2.3 .
 \tag{D23}
$$
The constants can be taken for the whole ten-second interval. The same error estimates and the uniform lower margins in N-462 therefore work simultaneously for every indicated end time. These are two accounts of one burn. They cannot be added.

To check availability even away from the homogeneous profile, denote the local fast-to-slow transfer rate by $J_{\rm tr}$. At each time $D+\epsilon_{\rm ash} J_{\rm tr}\le3422.5 J_{\rm tr}$ with $\epsilon_{\rm ash}=22.5$ keV. Integrate the actual fast-number equation on the entire vessel, initially free of fast alphas. Both the terminal fast inventory and outward fast flux are nonnegative. Thus at each prefix $\langle J_{\rm tr}\rangle_L\le\langle R\rangle_L$ with the brackets taken on that prefix. The kinetic account, including neutron birth and all prescribed sinks, is exactly (D20) with the source from N-462. There is no credit for instantaneous neutron collection. The work and first-exit comparison uses the actual solution of (D1).

For the charged pressure tensor the uncentred discrepancy in $L^1(dx/L^3)$ is at most $C_S L^{-1/2}$ uniformly in time, by (D3) and $|v_i v_j|\le |v|^2$. The estimate for the bulk-flow debit in section 6 gives the same bound after centering. On a populated cell the number and energy errors also control its spatially averaged inventories and hence the temperature computed from their ratio. This gives no pointwise temperature floor. Prescribing a constant magnetic equilibrium and proving proximity of kinetic pressure in an integral norm leaves its dynamical response open. The heat and ash sinks, the microscopic acceptance law, and the choice of startup and auxiliary costs are assumptions of this application. Neither a practical value of $L$ nor a net electrical output follows.
