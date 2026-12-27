# Absorbing multispecies kinetic evolution with grounded electric feedback

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-459` |
| Title | Absorbing magnetic Vlasov–Poisson–Fokker–Planck evolution and finite-time loss |
| Kind | proof |
| Addresses | `G-7`, `G-10`, `G-2`, `Q-22`, `Q-43`, finite-time transport in `N-457` |
| Depends on | Standard analysis results listed below. `N-457` and the circular construction motivate the scaling only. |
| Dependency requirement | The vessel is bounded with compact $C^2$ boundary. The magnetic field is prescribed and bounded. There is no equilibrium existence hypothesis. |
| Produces | Distributional solutions, an outgoing flux density, a current dissipation inequality, internal first-exit bounds and a local total energy identity |
| Difficulty | research, particularly the open boundary and passage from finite modes to Poisson feedback |
| Status | proof-ready, with several verified steps |
| Lean evidence | Default library in PlasmaLean.Circular.Construction.Flow.Persist.Bath, including [grounded_flight](../../PlasmaLean/Design/CircularMovingGraphGroundedFlight.lean), [ouKick_dual](../../PlasmaLean/Design/CircularMovingGraphOUKickDual.lean) and [sphere_drop](../../PlasmaLean/Design/CircularMovingGraphAngularSphere.lean). See section 11 for scope. |
| Audit evidence | Independent mathematical check of the initial existence argument. Local Lean axiom audit at 0a269b2f covers the named components. |
| Last updated | 2026-12-27, pressure cells, selected populations and local energy |

Follow-up [N-460](circular-projected-work.md) bounds absolute electrical work and first-exit heat in the fixed-mode model and derives local core and incident heat estimates for angular species.

## Purpose and scope

Can thermal particles interact through their own electric field and still have small loss to an absorbing wall on a long, finite pulse? We answer this question for two specified collision laws. We count all particles lost from the vessel and their kinetic energy at exit. A particle need not stay on its original magnetic surface. For particles launched inside an internal torus, we also estimate first exits while allowing all particles to continue generating the field. A separate local energy identity controls the net transport of kinetic plus electric energy when collisions preserve speed.

The proof couples all species at each flight by solving one finite-dimensional fixed point problem. An exact field energy identity survives the implicit step even when a particle leaves. A separate velocity update dissipates a quantity controlling particle current. We pass to the limit using the outgoing entropy as part of the estimate. The proof also treats the unprojected Dirichlet Poisson problem.

The finite-duration question comes from the request to study small thermal transport on a useful time interval. [The circular formalization](circular-formalization.md) supplies the surrounding design context. Theorems 1–4 are mathematical arguments. Section 11 lists the parts checked in Lean.

## 1. Model, definitions and statement

Use nonrelativistic units with Boltzmann's constant one. Fix a bounded open $D\subset\mathbb R^3$ with compact $C^2$ boundary, outward unit normal $n$, time interval $[0,S]$ with $0<S<\infty$, permittivity $\epsilon>0$, and a prescribed time-independent $B\in L^\infty(D;\mathbb R^3)$. No derivative of the limiting magnetic field is required. There are finitely many species with masses $m_s>0$, charges $q_s\in\mathbb R$, and reference number densities $b_s>0$. Set

$$
 T>0,\qquad \theta_s=T/m_s,\qquad
 e_s(v)=m_s|v|^2/2,\qquad
 M_s(v)=b_s(2\pi\theta_s)^{-3/2}\exp(-e_s(v)/T).
$$

The common temperature is essential for one cancellation below. At each time write

$$
 \rho_s=\int f_s\,dv,\qquad j_s=\int vf_s\,dv,\qquad
 \rho_c=\sum_s q_s\rho_s,\qquad J=\sum_s q_s j_s .
$$

The grounded electric field is $E=-\nabla\phi$, where $\phi\in H^1_0(D)$ satisfies

$$
 \epsilon\int_D\nabla\phi\cdot\nabla\psi\,dx=\int_D\rho_c\psi\,dx .
 \tag{1}
$$

Use either all tests $\psi\in H^1_0(D)$, or a fixed finite-dimensional space $V$ spanned by independent $C^\infty_c(D)$ functions with both $\phi,\psi\in V$. Smooth grounded modes extending smoothly across the wall work as well. Grounding permits a net charge after unequal losses. The model prescribes the compensating exterior conductor and has no imposed wall voltage or incoming particle flux.

The equations in the interior are

$$
 \partial_t f_s+v\cdot\nabla_x f_s+
 \frac{q_s}{m_s}(E+v\times B)\cdot\nabla_v f_s=C_s f_s .
 \tag{2}
$$

Choose one of the following for each species.

* **OU.** $C_s f=\gamma_s\nabla_v\cdot(vf+\theta_s\nabla_v f)$ for a constant $\gamma_s>0$. This is a bath model. Its test operator is $C_s^*g=\gamma_s(\theta_s\Delta_vg-v\cdot\nabla_vg)$.
* **Angular.** In $v=r\omega$, $r>0$, $\omega\in\mathbb S^2$, set $C_s=C_s^*=\nu_s(r)\Delta_{\mathbb S^2}$ with the nonpositive Laplacian. Assume $\nu_s$ continuous and strictly positive on $(0,\infty)$ and $\nu_s(r)\le C_s'(1+r^{-3})$ for $0<r\le1$. At $v=0$ set the test operator to zero. For smooth tests with bounded velocity support it is locally integrable against bounded densities since $\Delta_{\mathbb S^2}g(r\omega)=O(r)$ near zero.

Write $\Gamma$ for $[0,S]\times\partial D\times\mathbb R^3$. Define the finite reference measures

$$
 d\mu_s=M_s\,dx\,dv,\qquad
 d\lambda_s=M_s(v)(v\cdot n(y))_+\,dt\,dS_y\,dv .
$$

On $\bar D$ the first measure gives zero mass to $\partial D$. For finite nonnegative measures set

$$
 {\cal H}(\eta\mid\mu)=\int (u\log u-u+1)\,d\mu,\qquad u=d\eta/d\mu ,
$$

with $0\log0=0$ and value $+\infty$ without absolute continuity. Put

$$
 {\cal F}(t)=\sum_s{\cal H}(f_s(t)\,dx\,dv\mid\mu_s)
               +\frac{\epsilon}{2T}\int_D|\nabla\phi(t)|^2\,dx .
$$

For an OU species define $A_s(f)=\frac{\gamma_s}{\theta_s}\int_D |j_s|^2/\rho_s\,dx$. For an angular species use the radial mass and first angular moment

$$
 p_s(x,r)=r^2\int_{\mathbb S^2} f_s(x,r\omega)\,d\omega,\qquad
 u_s(x,r)=r^2\int_{\mathbb S^2}\omega f_s(x,r\omega)\,d\omega,
 \qquad A_s(f)=\int_D\!\int_0^\infty 2\nu_s(r)\frac{|u_s|^2}{p_s}\,dr\,dx .
$$

Thus $j_s=\int_0^\infty r u_s\,dr$. Quotients with zero numerator and denominator are zero, with positive numerator and zero denominator infinite.

**Theorem 1 (existence and current control).** Suppose $0\le f_s^0\in L^\infty(D\times\mathbb R^3)$ with finite mass and second velocity moment. For either version of (1) there exist nonnegative densities $f_s(t)$, narrowly continuous as finite measures on $\bar D\times\mathbb R^3$, electric potentials $\phi\in C([0,S];H^1_0(D))$, and finite nonnegative exit measures $F_s\ll\lambda_s$ with the following properties.

1. $f_s(0)=f_s^0$, second moments are uniformly bounded, and $\|f_s(t)\|_\infty\le e^{3\gamma_s t}\|f_s^0\|_\infty$ for OU, with factor one for angular diffusion.
2. Equation (1) holds at every time. For every test $g$ smooth on a neighborhood of $[0,S]\times\bar D\times\mathbb R^3$ with compact velocity support, every $t\in[0,S]$, and each species,

$$
 \begin{aligned}
 \int g(t) f_s(t)-\int g(0) f_s^0+\int_{\Gamma_t}g\,dF_s
 &=\int_0^t\!\int f_s\left(\partial_tg+v\cdot\nabla_xg\right)dx\,dv\,ds' \\
 &\quad+\int_0^t\!\int f_s\left(
 \frac{q_s}{m_s}(E+v\times B)\cdot\nabla_vg+C_s^*g\right)dx\,dv\,ds' .
 \end{aligned}\tag{3}
$$

In (3) the interior integrals without a domain are over $D\times\mathbb R^3$ and the quantities on the right are evaluated at time $s'$. Here $\Gamma_t$ restricts the time coordinate to $[0,t]$, and $s'$ denotes time. The identity also holds for smooth tests independent of velocity with the velocity derivatives set to zero.
3. At every such $t$,

$$
 {\cal F}(t)+\sum_s\int_0^t A_s(f(s'))\,ds'
 +\sum_s {\cal H}(F_s|_{\Gamma_t}\mid \lambda_s|_{\Gamma_t})
 \ \le\ {\cal F}(0)+\sum_s\lambda_s(\Gamma_t).
 \tag{4}
$$

This specifies the absorbing boundary in a Green identity. The flux density with respect to $(v\cdot n)_+\,dt\,dS\,dv$ is $M_s\,dF_s/d\lambda_s$. There is no incoming or grazing measure. We do not assert pointwise convergence to the boundary of interior values, uniqueness, or an entropy equality for arbitrary weak solutions. The dissipation in (4) controls currents and is weaker than a full Fisher information estimate.

## 2. Preliminaries

We use the elementary duality

$$
 {\cal H}(\eta\mid\mu)=
 \sup_{w\in C_b}\left(\int w\,d\eta-\int(e^w-1)\,d\mu\right).
 \tag{5}
$$

All underlying spaces here are locally compact separable metric spaces with finite Radon measures. For bounded measurable tests, pointwise convex duality and clipping $\log u$ to $[-k,k]$ give the formula by monotone convergence of the optimized integrand. A singular part is detected by tests arbitrarily large on a $\mu$-null carrier. Approximation in $L^1(\eta+\mu)$ by continuous functions with the same bounds gives (5). Thus entropy is lower semicontinuous for narrow convergence. We can use nonnegative unbounded tests by truncation when the exponential integral is finite, and tests bounded below by applying the same argument after translation. For every Borel set $A$ and $a>0$,

$$
 a\eta(A)\le{\cal H}(\eta\mid\mu)+(e^a-1)\mu(A).
 \tag{6}
$$

In particular, bounded entropy implies uniform absolute continuity with respect to a fixed reference. Testing with a small positive multiple of $|v|^2$ controls the second moment for both Maxwellian references. Initial entropy is finite by boundedness, mass and second moment, since the positive part of $f\log(f/M_s)$ is bounded by $C f(1+|v|^2)$.

For a bounded nonnegative density $f$ put $K(x)=\int |v|^2f(x,v)\,dv$. Splitting at a radius $R$ bounds density by $C\|f\|_\infty R^3+R^{-2}K(x)$ and absolute first moment by $C\|f\|_\infty R^4+R^{-1}K(x)$. Balancing terms gives

$$
 \rho\le C\|f\|_\infty^{2/5}K^{3/5},\qquad
 \int |v| f\,dv\le C\|f\|_\infty^{1/5}K^{4/5}.
 \tag{7}
$$

Zero cases follow by taking limits. In particular $\rho\in L^{5/3}$ and $j\in L^{5/4}$. Sobolev embedding on the bounded domain gives $H^1_0\hookrightarrow L^{5/2}$, so (1) is well-defined initially by the Hilbert representation theorem. Projection decreases the initial field energy.

For nonnegative mass measure $P$ and vector measure $U$ with density $dU/dP$, we also use

$$
 \int |dU/dP|^2\,dP=
 \sup_{w\in C_c}\left(2\int w\cdot dU-\int |w|^2dP\right).
 \tag{8}
$$

Complete the square, clip the maximizing vector on compact sets, and approximate the clipped vector in $L^1(P+|U|)$ with the same uniform bound. This proves the formula also when the left side is infinite. Continuous positive weights can be inserted on both sides using compact tests. Formula (8) gives lower semicontinuity in space-time, including on the open radial interval $(0,\infty)$.

## 3. The finite-mode flight and its boundary

First take smooth bounded $B$ extended to all space, a fixed finite basis $(\psi_i)$ as in section 1, and a uniform mesh of step $h=S/N$. Let

$$
 G_{ij}=\epsilon\int_D\nabla\psi_i\cdot\nabla\psi_j,\qquad
 z_i(f)=\int_D\rho_c\psi_i,\qquad
 W(z)=\tfrac12 z^\top G^{-1}z .
$$

The Gram matrix is positive definite by independence and zero trace. In (1) the potential coefficients are $G^{-1}z$, and $W$ is electric energy in physical units. Write $f^k$ for the densities just after the previous velocity update and $z^k=z(f^k)$.

For a trial endpoint $b$ use during the flight the fixed potential and field

$$
 \bar\phi=\sum_i [G^{-1}(z^k+b)/2]_i\psi_i,\qquad \bar E=-\nabla\bar\phi .
$$

The motion of each species up to first exit from $D$ satisfies

$$
 \dot X=V,\qquad m_s\dot V=q_s(\bar E(X)+V\times B(X)).
 \tag{9}
$$

Use smooth bounded extensions for the modes and their gradients. The unabsorbed flow $\Phi_t$ is globally defined in both time directions by local smoothness and linear growth. Indeed $|V(t)|\le |V(0)|+|q_s/m_s|\|\bar E\|_\infty |t|$ by skew symmetry, with the inequality at speed zero obtained by regularizing the norm. Phase divergence vanishes since the magnetic linear map on velocities is skew. Liouville's formula gives $\det D\Phi_t=1$.

### First-exit change of variables

Let $\tau$ be the first boundary hit from an interior phase point, with value infinity if there is none. For any fixed time, points hitting the boundary at that time form a Lebesgue null set because $\Phi_t$ is a volume preserving diffeomorphism. To exclude grazing over a continuum of times, parameterize past states by

$$
 (a,y,v)\longmapsto\Phi_{-a}(y,v),\qquad
 0<a<h,\quad y\in\partial D,\quad v\in\mathbb R^3.
 \tag{10}
$$

Its absolute Jacobian relative to $da\,dS_y\,dv$ is $|v\cdot n(y)|$. Indeed, the derivative in $a$ is $D\Phi_{-a}$ applied to the negative phase vector field at $(y,v)$. The other five columns are the images of two tangent columns and three velocity columns. Factoring out $D\Phi_{-a}$ leaves the normal velocity times the surface area element in absolute value. In each surface chart (10) is locally Lipschitz. The area formula on a countable compact exhaustion shows that the image of the grazing set has zero six-dimensional measure. A first transverse hit from inside necessarily has $v\cdot n>0$ by differentiating a local defining function.

Restrict (10) to the measurable set of parameters with $v\cdot n>0$ and with backward positions in $D$ for all backward times in $(0,a]$. This condition can be checked by positive minimum distance to $D^c$ on each nonempty compact subinterval $[1/j,a]$. The restriction is injective since it recovers the first hit of its initial point. It covers the initial points lost in the step up to null sets. Consequently the exit measure is

$$
 dF_s^k=g_s^k(a,y,v)(v\cdot n)_+\,da\,dS_y\,dv,\qquad
 g_s^k=\mathbf1_{\text{restricted set}} f_s^k(\Phi_{-a}(y,v)).
 \tag{11}
$$

Translate $a$ by the mesh start time when assembling the measures. Survivors at any time in the step have the transported initial density on the image of the surviving set and zero elsewhere. These statements use the first exit even if the extended orbit would later reenter. They imply preservation of the density upper bound, nonincrease of mass and the weak flight identity by integrating the chain rule up to $\min(\tau,h)$.

### Solving the endpoint condition

Denote the density of survivors before the velocity update by $\tilde f^{k+1}(b)$. The map $b\mapsto z(\tilde f^{k+1}(b))$ takes the closed box with component bounds $\|\psi_i\|_\infty\sum_s |q_s|\int f_s^0$ into itself. For any convergent sequence of endpoints, the extended paths from a fixed initial point converge uniformly through time $h$ by continuous dependence in (9). At the limiting parameter, almost every initial point either stays inside with positive minimum distance on the closed interval, or exits transversely before $h$ and has an exterior point before $h$. The exceptional sets were handled above. Thus survivor observables converge almost everywhere. Boundedness of the modes and dominated convergence give continuity. Brouwer yields a fixed point. Use any such endpoint $b=z^{k+1}$. The velocity update will preserve spatial density, justifying the superscript.

### Exact energy and entropy accounting

For every trajectory the kinetic energy gain up to exit or the end equals $q_s(\bar\phi(X_0)-\bar\phi(X_{\min(\tau,h)}))$. The wall value is zero. Summing over the initial measures gives

$$
 \sum_s\left(\int e_s\tilde f_s^{k+1}+\int e_s\,dF_s^k-\int e_s f_s^k\right)
 =\tfrac12(z^k+z^{k+1})^\top G^{-1}(z^k-z^{k+1})
 = W(z^k)-W(z^{k+1}).
 \tag{12}
$$

This proof requires neither an electric work integral for a rough limiting field nor a boundary condition for the current.

The sum of the integrals of $f\log f-f$ for the final density and the exit density in (11), the latter relative to $(v\cdot n)_+\,da\,dS\,dv$, equals the corresponding initial integral. This follows by splitting initial phase volume into lost and surviving sets. All terms are integrable by the initial moment bound, the bounded speed increase per flight and the change of variables. In particular the negative part of $f\log f$ is bounded in integral by a Gaussian integral plus a constant times $\int (1+|v|^2)f$, using $-u\log u\le c|v|^2u+\exp(-1-c|v|^2)$. In $-\log M_s$ the constant part cancels by conservation of mass including exits. The kinetic part cancels against (12) divided by $T$. Writing $\lambda_s^k$ for the reference restricted to the step yields

$$
 {\cal F}(\tilde f^{k+1})+\sum_s{\cal H}(F_s^k\mid\lambda_s^k)
 ={\cal F}(f^k)+\sum_s\lambda_s^k(\Gamma).
 \tag{13}
$$

The extra constant on the right is indispensable. A vacuum incoming trace has relative entropy density $M_s$, and its inward Maxwellian flux equals the outward Maxwellian flux. Formula (13) obtains that constant without assigning incoming particles.

## 4. Velocity updates

All operations in this section occur at fixed position. They leave species masses there unchanged, preserve the reference, and are applied to the pre-update density $\tilde f^{k+1}$. This completes a time step of physical duration $h$, not two time steps.

### Gaussian update

Suppress the species index. Let $d=e^{-\gamma h}$ and take the law of

$$
 v'=dv+\sqrt{\theta(1-d^2)}\,\xi,\qquad \xi\sim{\cal N}(0,I_3).
$$

This denotes an integral kernel applied to a density. No sampling is involved. Dilation followed by convolution bounds the new density by $d^{-3}$ times its old upper bound. Where $\rho>0$ use conditional velocity probability $P$ with mean $u=j/\rho$, and write $G_u$ for the Gaussian of covariance $\theta I_3$ centered at $u$. Then

$$
 {\cal H}(P\mid G_0)={\cal H}(P\mid G_u)+|u|^2/(2\theta).
$$

The updated mean is $du$, and the same kernel sends $G_u$ to $G_{du}$. Entropy contracts for two measures under a common Markov kernel by applying Jensen to the conditional expectation of the density ratio under the joint reference. Multiplying by $\rho$ cancels the common spatial entropy terms in the before and after comparison. Thus the entropy drop integrated over $x$ is at least

$$
 \frac{1-d^2}{2\theta}\int_D \frac{|j|^2}{\rho}\,dx .
 \tag{14}
$$

At zero mass both sides contribute zero. This argument is independent of velocity regularity.

### Six rotations

At radius $r$ average the pushforwards by rotations through both signs of
$\beta=\min(1,\sqrt{6h\nu(r)})$ around the three coordinate axes with weights $1/6$. This preserves the radial law, the reference and the upper bound. The average of the six rotation matrices equals $aI$, $a=(1+2\cos\beta)/3$. For the angular measure of mass $p$ at $(x,r)$ denote the rotated measures by $P_i$ and their average by $\bar P$. The entropy drop relative to the angularly constant reference equals $\frac16\sum_i{\cal H}(P_i\mid\bar P)$ by expanding the logarithms. Each term is bounded below by $|R_i u-au|^2/(2p)$ for $p>0$. Indeed, for equal probability masses Pinsker in the convention $\|P-Q\|_1\le\sqrt{2{\cal H}(P\mid Q)}$ bounds the difference of the means of a vector of norm one. One proof projects to a positive set for $P-Q$ by Jensen, then uses the binary relative entropy with second derivative in its first probability at least four. Rescaling gives the stated inequality. Averaging the squared differences gives $(1-a^2)|u|^2$. Hence the drop is at least

$$
 \int_D\!\int_0^\infty \frac{1-a^2}{2}\frac{|u|^2}{p}\,dr\,dx .
 \tag{15}
$$

On each compact radial interval in $(0,\infty)$, $(1-a^2)/(2h)\to 2\nu(r)$ uniformly.

### Prefix estimate

Let $A_{s,h}$ denote (14) or (15) divided by $h$, with the species parameters restored. Let $F_{s,h}$ be the sum of the step exit measures. By adding (13) and the velocity inequalities through any mesh time $t_k$,

$$
 {\cal F}(f^k)+\sum_{i<k}h\sum_s A_{s,h}(\tilde f^{i+1})
 +\sum_s{\cal H}(F_{s,h}|_{\Gamma_{t_k}}\mid\lambda_s|_{\Gamma_{t_k}})
 \le {\cal F}(0)+\sum_s\lambda_s(\Gamma_{t_k}).
 \tag{16}
$$

The same bound for the final pre-update density holds on dropping the last dissipation. These bounds are uniform in the mesh, mode dimension, and smooth magnetic approximation. For fixed $D,S$ they control second moments at the mesh times, including pre-update values, and of the exit measures. They also bound the integrals of the approximate actions. Intermediate flight control will first be used only with a fixed mode space, for which the box bound on $z^k$ gives a uniform bound on $\bar E$. The speed estimate after (9) then gives the intermediate second moments.

## 5. Passage to continuous time at fixed modes

Keep $V$ and the smooth magnetic field fixed for this section. In each mesh interval let $f_h$ follow the flight, with the post-update value at the right endpoint. Also use the step functions equal throughout each interval to its left endpoint state and to its right pre-update state, respectively.

### Consistency of one velocity step

Let $P_h$ act on tests by the velocity kernel. For OU and smooth tests with common compact velocity support,

$$
 (P_hg-g)/h\longrightarrow C^*g
 \quad\text{uniformly in }(t,x,v).
 \tag{17}
$$

On bounded velocities this follows by Taylor expansion to second order. The mean increment is $-\gamma h v+O(h^2|v|)$, its second moment matrix is $2\gamma\theta h I+O(h^2(1+|v|^2))$, and its third absolute moment is $O(h^{3/2})$ there. Outside twice a fixed ball of radius at least one containing the support, for small $h$ the probability of landing in the support is at most $C\exp(-c|v|^2/h)$. This proves the uniform assertion.

For angular diffusion use the rotation derivatives $L_i=(e_i\times v)\cdot\nabla_v$ with $e_i$ the standard unit vectors. Here $e_i$ in $L_i$ is a vector, distinct from the species energy $e_s(v)$. Centered differences give $(P_h-I)g/h\to\nu\sum_i L_i^2g$ uniformly on compact radial bands away from zero. Indeed the coefficient of each $L_i^2$ is $\beta^2/(6h)$, eventually $\nu$. The identity $\sum_i L_i^2=|v|^2\Delta_v-(v\cdot\nabla_v)^2-v\cdot\nabla_v=\Delta_{\mathbb S^2}$ follows by expanding the products. For $0<r<1$ the centered differences divided by $h$ are bounded by $C_g\nu(r)r$ because each second derivative along a rotation is $O_g(r)$ and $\beta^2\le6h\nu(r)$. The same applies to the limit. The integral on $r<\delta$ against any of the uniformly bounded densities is $O_{D,S,g}(\delta)$ by the upper bound on $\nu$. Outside the velocity support ball both terms vanish. Thus (17) in the integrated sense needed below still holds. For velocity-independent tests the update is exactly the identity.

### Compactness in time and at the wall

The density bounds from section 4 hold at every step, including flights. By (6) and (16) the exit measures are uniformly absolutely continuous with respect to $\lambda_s$, in particular uniformly tight and uniformly small on short time intervals. Their weakly convergent subsequences have finite relative entropy by (5). The limit has no atoms in time and no grazing or incoming mass. We take weak convergence on the whole closed wall-time space $\Gamma$, including the zero-flux portion.

For a fixed smooth compact-velocity time-independent test $g$, integrate the flight identity on any subinterval and add the jumps at enclosed mesh times. The force is bounded on the velocity support, and each jump of the tested integral is bounded by $C_g h$ by (17) or its angular integral bound. Consequently for $0\le u\le t\le S$,

$$
 \left|\int g(f_{s,h}(t)-f_{s,h}(u))\right|
 \le C_g(t-u+2h)+\|g\|_\infty F_{s,h}([u,t]\times\partial D\times\mathbb R^3).
 \tag{18}
$$

The analogous estimate with one-sided mesh values holds with the same extra step allowance. Use a countable dense family of smooth restrictions in $C_0(\bar D\times\mathbb R^3)$, with the sup norm. For each test the linear interpolation of mesh values differs from the tested flights and the two step functions by $o(1)$ uniformly by (18). These interpolations are asymptotically equicontinuous, so Ascoli and a diagonal subsequence give common uniform convergence of all tested values. Bounded mass extends the result to $C_0$. Moment bounds ensure tightness uniformly in time, giving a narrowly continuous finite measure path and uniform convergence for every fixed bounded continuous test by cutting off large velocities. The convergence also holds for continuous tests on space-time with compact velocity support, uniformly in the evaluation time, by uniform approximation by finite sums of time and phase factors.

All limit measures have densities with the asserted bounds, by testing against nonnegative continuous functions and taking limits. In particular no interior mass is on the wall. One can use measurable densities by taking ball averages and then a limsup of these averages in shrinking radii, using differentiation of Lebesgue integrals separately at each time. The second moment bound passes by truncation. Uniform first moment tails $\int_{|v|>R}|v| f\,dx\,dv\le C/R$ now give the corresponding convergence for continuous tests of at most linear growth. Thus the charge vectors converge uniformly in time. In particular both endpoints in any interval approximate the limiting charge there, so the midpoint fields converge uniformly on $[0,S]\times\bar D$ to the field of (1) for this $V$.

### Weak equation and dissipation

Up to a mesh time the exact weak identity is the flight identity (3) with the collision integral replaced on its right by

$$
 \sum_{i<k}\int \tilde f_s^{i+1}(x,v)
 \big(P_hg(t_{i+1},x,v)-g(t_{i+1},x,v)\big)\,dx\,dv .
$$

This follows by adding each jump to the flight endpoint. Equation (17), the common pre-update limit, and continuity of the test derivatives in time identify the integral of $C_s^*g$. For angular diffusion first cut off $r<\delta$ smoothly, then use the uniform small-radius estimate. The other terms pass by the flight convergence and convergence of the midpoint fields. For tests independent of velocity use the uniform first moment tail for the spatial derivative term. Restriction of exit measures to any sequence of prefixes ending at times tending to $t$ converges to the restriction ending at $t$, by the zero mass of the limiting time slice. This proves (3) at every time, using mesh times approaching it.

For (4) use (16) through mesh times tending to $t$. Densities at these times converge narrowly. Apply (5) to the endpoint and to the restricted exit and reference measures, which both converge. The electric energy converges by the coefficient formula. For the action, regard the pre-update densities as step functions in time. Their spatial masses and currents converge weakly in space-time by the moment bounds. The OU coefficient in (14) divided by $h$ tends to $\gamma/\theta$, so (8) applies. For the angular version the radial pairs $(p,u)$ converge against continuous tests supported away from zero in radius by their defining integrals. The weights in (15) divided by $h$ converge uniformly there and (8) again applies. Tests in (8) may be supported strictly inside the limiting time prefix. Taking the supremum recovers the whole action integral since the limiting mass and moment measures have densities in time. The case $t=0$ is immediate. This proves (4) for the fixed modes and smooth field.

## 6. Full Poisson feedback and bounded magnetic fields

Let $V_l$ be nested finite spans of smooth compactly supported functions with dense union in $H^1_0(D)$, using the energy norm $\|\nabla\cdot\|_2$. Choose smooth bounded $B_l$ tending to $B$ in $L^1(D)$ with common $L^\infty$ bound, for example by convolution after zero extension. Apply the preceding construction to each pair. To obtain the fixed-mode theorem for bounded $B$, keep the mode space fixed in what follows.

Use a subscript $l$ on these continuous-time solutions. Section 2 and (4) give uniformly in $l,t$, for fixed $D,S$,

$$
 \|f_{s,l}\|_\infty+\int(1+|v|^2)f_{s,l}
 +\|\rho_{s,l}\|_{5/3}+\|j_{s,l}\|_{5/4}+\|E_l\|_2\le C .
 \tag{19}
$$

Indeed the initial field energy is bounded by that of the full Dirichlet solution. The constant may grow with $S$. It will not enter the scale-independent estimates of section 7. In (18) the electric term can now be bounded for a compact-velocity test by
$\|\nabla_v g\|_\infty |B_R(0)|\|f_{s,l}\|_\infty |D|^{1/2}\|E_l\|_2$
times the fixed species factor, where $B_R(0)$ contains the velocity support. The magnetic and collision terms have uniform integral bounds as before. Thus (18) holds with no mesh error. The argument of section 5 gives a subsequence with uniform narrow convergence of the densities, weak convergence of the exit measures and convergence of moment pairs on the same test classes.

**Strong convergence of the fields.** The unit ball for $\|\nabla\cdot\|_2$ in $H^1_0(D)$ is precompact in $L^{5/2}(D)$ by Rellich in $L^2$ and interpolation with the bounded $L^6$ embedding. It therefore admits finite nets there with centers in $C^\infty_c(D)$. Charge pairings against each center converge uniformly in time by narrow convergence. By Hölder and the common $L^{5/3}$ bound (also true for the limit), the error on replacing a unit test by a net point is at most $C$ times the mesh of the net. Hence

$$
 \sup_t\|\rho_{c,l}(t)-\rho_c(t)\|_{H^{-1}(D)}\longrightarrow 0 .
$$

The same finite-net argument proves continuity in $H^{-1}$ of the charge paths. Write $K$ for the solution operator of (1) with full tests. It is bounded from $H^{-1}$ to $H^1_0$ by coercivity. For the energy-orthogonal projections $\Pi_l$,

$$
 \phi_l=\Pi_l K\rho_{c,l},\qquad
 \|\phi_l-K\rho_c\|_{C_t H^1_0}
 \le \|K\|\,\|\rho_{c,l}-\rho_c\|_{C_t H^{-1}}
       +\sup_t\|(I-\Pi_l)K\rho_c(t)\|_{H^1_0}.
$$

The second term vanishes by strong convergence of the projections to the identity, uniform on the compact image of the continuous limiting potential. In the fixed-mode case replace the target by $\Pi_V K\rho_c$ and omit the second term. This proves the claimed strong convergence including at time zero.

**Products in the equation.** On a fixed velocity ball, replacing $E_l,B_l$ in (3) by $E,B$ costs at most a test-dependent constant times $\|E_l-E\|_{L^1_{t,x}}+\|B_l-B\|_{L^1_{t,x}}$ by (19). The remaining fixed coefficients can be approximated in the same norms by continuous ones for which the narrow convergence suffices. This also allows magnetic jumps. Velocity-independent tests have no force term. All other terms pass as in section 5, including the small-radius angular integral. Lower semicontinuity gives (4) at every prefix, using convergence of the initial energies as well as of the endpoint field energies. This completes Theorem 1.

A direct passage through the physical power $\int E_l\cdot J_l$ would have a gap. Bounds in $L^2$ and $L^{5/4}$ alone do not justify this product in $L^1$. The argument uses (12) before either limit and lower semicontinuity of the combined inequality afterwards. Section 9 derives the extra integrability for a class of collision frequencies from the limiting equation.

## 7. Finite pulses and a discontinuous pressure profile

**Theorem 2 (loss and inventory).** Take $D_L=LD$ in fixed reference units, $L>1$ dimensionless, $\tau>0$ fixed. Let $D$ have a finite partition up to null sets into open cells $C_i$ with compact $C^2$ boundaries. For $x\in LC_i$ launch

$$
 f_s^0(x,v)=b_{si}P_s(v),\qquad P_s(v)=M_s(v)/b_s,\qquad
 b_{si}\ge0,\qquad\sum_s q_s b_{si}=0 .
$$

Keep the temperature, densities, species parameters and collision laws fixed. For angular species assume additionally $\nu_s(r)\ge c_s(1+r)^{-3}$ with $c_s>0$. For each $L$ use either version of (1) and any prescribed bounded magnetic field, with no uniform magnetic norm constraint. Set $S=\tau L^p$, with $0<p<2$ in the all-OU case and $0<p<5/4$ otherwise. Let $\kappa=1/2$ for all OU and $\kappa=4/5$ otherwise. Define

$$
 \sigma=S^\kappa/L,\qquad a=3\log L,\qquad
 M^{\rm loc}_s(x,v)=\max(b_{si},L^{-2})P_s(v)\quad (x\in LC_i).
$$

Use $\mathcal F_{\rm loc}$ for the bulk and field entropy in (4) with the bulk reference changed to $M^{\rm loc}_s$. Keep the global wall references of Theorem 1. Put

$$
 \begin{split}
 H_* &= L^{-3}\sup_{0\le t\le S}\mathcal F_{\rm loc}(t),\qquad
 d=L^{-3}\sum_s\int_0^{S} A_s(f(t))\,dt,\\
 m &= L^{-3}\sum_s F_s(\Gamma_{S}),\qquad
 k=L^{-3}\sum_s\int_{\Gamma_{S}} e_s(v)/(2T)\,dF_s,\qquad
 Z=H_*+d+k .
 \end{split}
$$

For the solutions above, or any solutions satisfying (3) including its spatial tests and (4), as $L\to\infty$,

$$
 Z=O(a^2\sigma),\qquad m=O(a\sigma),\qquad
 \sup_{0\le t\le S}L^{-3}\sum_{s,i}|N_{si}(t)-N_{si}(0)|=O(a\sigma),
 \quad N_{si}(t)=\int_{LC_i}\rho_s(t)\,dx .
 \tag{20}
$$

On a pulse proportional to size, $\sigma$ is a constant times $L^{-1/2}$ for OU or $L^{-1/5}$ with angular scattering. Constants can depend on the reference cells, duration parameters, thermal data and collision laws. Number and kinetic energy at the wall are cumulative and nonnegative, so every prefix obeys the same upper bounds. The assertion permits fixed initial pressure jumps and empty cells.

### Changing the reference from cell to cell

Cellwise neutrality gives zero initial field. The local-reference entropy at launch is at most $CL^{-2}$ after normalization, since at positive density the reference eventually agrees with the launch and an empty cell contributes its small reference mass. Let $N_{si}(t)=\int_{LC_i}\rho_s(t)$ and $\ell_{si}=\log(\max(b_{si},L^{-2})/b_s)$, so $|\ell_{si}|\le C a$. Subtracting initial and terminal entropies gives exactly

$$
 \mathcal F_{\rm loc}(t)-\mathcal F_{\rm loc}(0)
 =\mathcal F(t)-\mathcal F(0)-\sum_{s,i}\ell_{si}(N_{si}(t)-N_{si}(0)).
$$

No derivative of a discontinuous reference occurs.

Test the exit entropy in (4) by $w=e_s(v)/(2T)-a$ for $a\ge1$. Formula (5), with truncation, gives the lower bound

$$
 \int_{\Gamma_t} w\,dF_s+\lambda_s(\Gamma_t)
        -e^{-a}\int_{\Gamma_t}\exp(e_s/(2T))\,d\lambda_s .
$$

The last integral without $e^{-a}$ is at most $CSL^2$ by the Gaussian and area scaling. The reference constant cancels the right side of (4). Apply the resulting inequality at each prefix for $H_*$ and at the final time for $d+k$. Thus

$$
 Z\le C\left(L^{-2}+(S/L)e^{-a}+a m+
  a\sup_{0\le t\le S}L^{-3}\sum_{s,i}|N_{si}(t)-N_{si}(0)|\right).
 \tag{21}
$$

### Currents in boundary strips

Choose $\alpha=K a\sigma$ with $K\ge1$ fixed later. This tends to zero. Let $Q$ be the union inside $D_L$ of strips of width $\alpha L$ along all cell boundaries, the vessel boundary and any selected internal boundaries. Its volume is at most $C\alpha L^3$. Put

$$
 I=\frac{L^{-3}}{\alpha L}\sum_s\int_0^S\int_Q |j_s|\,dx\,dt.
$$

The normal collars of the reference boundaries give the volume bound after dilation. A smooth profile of signed distance, constant near each end, gives a $C^1$ test equal to one at the wall, zero off the inner wall strip, between zero and one elsewhere, with gradient bounded by $C/(\alpha L)$. Such tests are allowed by uniform approximation of values and first derivatives since mass, integrated first moment and exit mass are finite. Apply (3) to this test and drop the final nonnegative integral. Only the initial strip mass and the integrated current remain, so

$$
 m\le C(\alpha+I).
 \tag{22}
$$

For the upper bound on $N_{si}(t)$ use a spatial cutoff equal to one on $LC_i$ and zero outside its enlarged outer collar. Discard any nonnegative wall loss. For the lower bound use a cutoff supported inside $LC_i$, equal to one away from its inner collar. This cutoff vanishes on $\partial D_L$ even for a cell touching the vessel wall. Both gradients are bounded by $C/(\alpha L)$ and the discrepancy of either initial integral from the cell mass is $O(\alpha L^3)$. The spatial identity therefore bounds every absolute normalized cell mass change by $C(\alpha+I)$.

Use (6) with the local reference to bound normalized mass on $Q$ by $C(H_*+\alpha)$. Cauchy–Schwarz with the OU action bounds the OU contribution to $I$ by

$$
 \frac{C\sqrt S}{\alpha L}\sqrt{d(H_*+\alpha)} .
 \tag{23}
$$

For angular species the two speed ranges give, for $R\ge1$ at every time,

$$
 L^{-3}\int_Q\int_{|v|>R}|v|f_s\,dv\,dx\le C R^{-1}(H_*+\alpha e^{-cR^2}),\tag{24}
$$

$$
 L^{-3}\int_Q\int_0^R (r^2/\nu_s)p_s\,dr\,dx\le C(\alpha+R^3H_*).\tag{25}
$$

Use (5) with $w=c_0 r^2\mathbf1_{r>R}$ on $Q$ and zero elsewhere for (24), with $c_0$ less than the Gaussian exponent. The speed is at most $r^2/R$ on that tail. For (25) use $w=c_1 r^2\mathbf1_{r\le R}/(R^3\nu_s(r))$ on $Q$. For $c_1$ small this is at most $c_0r^2$ and also at most $C R^{-3}r^2(1+r)^3$. Thus $L^{-3}$ times the integral of $e^w-1\le w e^w$ against the local reference is at most $C\alpha/R^3$. Both estimates use the uniform upper bound on $M_s^{\rm loc}/P_s$.

Set $R=1$ if all species are OU. Otherwise set $R=S^{1/5}$ for sufficiently large $L$. For angular species use $j_s=\int r u_s\,dr$. On the lower speed range apply Cauchy–Schwarz with the angular action and (25), and on the remaining range use (24). Together with (23) this gives

$$
 I\le C\frac{\sqrt S}{\alpha L}\sqrt{d(\alpha+R^3H_*)}
       + C\frac{S}{\alpha L R}(H_*+\alpha e^{-cR^2}),
$$

where the second term is omitted in the all-OU case. Since $\sqrt S R^{3/2}/L=\sigma$ and $S/(LR)=\sigma$ when the second term is present,

$$
 a I\le \frac{C}{K}\big(\sqrt{d(\alpha+H_*)}+H_*+\alpha\big)
      \le \frac{C'}{K}(Z+\alpha).
$$

All constants here are independent of $K$ for sufficiently large $L$ at each fixed $K$. Insert this estimate in (21) and choose $K$ large enough to absorb the term in $Z$. Since $L^{-2}+(S/L)e^{-a}=O(\sigma)$, one gets $Z=O(a^2\sigma)$, hence $I=O(a\sigma)$, proving the outer and cell bounds.

### Integrated inventories

Uniformly over the pulse,

$$
 L^{-3}\sum_s\int(1+e_s)|f_s-f_s^0|\,dx\,dv
 \le C(\sqrt{H_*}+L^{-2})=O(a\sqrt\sigma).
 \tag{26}
$$

Indeed the launch differs from the local reference by $O(L^{-2})$ in this normalized norm. For the remaining difference use in (5) the test $w=\delta(1+e_s)\operatorname{sgn}(f_s-M_s^{\rm loc})$ clipped at both ends. Move the linear term of the exponential to the left. The integral of $e^w-1-w$ against the reference is at most $C\delta^2 L^3$ by the Taylor bound $w^2 e^{|w|}/2$ and the Maxwellian exponential moment for small $\delta>0$. Remove clipping by dominated convergence, using finite kinetic energies. Divide by $\delta L^3$ and take $\delta=\sqrt{H_*}$, with the zero case immediate. Further, Gaussian recentering as in (14) gives

$$
 \int_{D_L}\frac{|j_s|^2}{2\theta_s\rho_s}\,dx
 \le {\cal H}(f_s\mid M_s^{\rm loc}\,dx\,dv).
$$

Hence the normalized spatial $L^1$ differences from the initial number density and from the initial centered thermal energy density tend to zero, the latter using
$\int e_s f_s\,dv-m_s|j_s|^2/(2\rho_s)$ with the quotient zero at vacuum. The same bounds hold for inventories on every region since the estimates use absolute differences. Fractional loss requires an initial inventory bounded below by a positive constant times $L^3$. Pointwise temperature and the number of repeated crossings of internal interfaces remain uncontrolled.

## 8. First exits from an internal region of the interacting plasma

The following result concerns a population selected by its initial position. Its members continue to contribute to the electric field after leaving the selection region. Only their eligibility to be counted as first exits changes.

**Theorem 3 (internal first-exit mass).** Under the hypotheses of Theorem 1 fix a bounded open set $A\Subset D$ with compact $C^2$ boundary and outward normal $n_A$. One can construct the solution of Theorem 1 together with densities $g_s$ on $A$ and finite nonnegative measures $G_s$ on $\Gamma^A=[0,S]\times\partial A\times\mathbb R^3$ with the following properties.

* The initial datum is $g_s^0=f_s^0|_A$. The zero extension of $g_s$ satisfies $0\le g_s(t)\le f_s(t)$ at each time. Its path is narrowly continuous, with the same upper bounds on density and second moment as $f_s$.
* Equation (3) holds with $D,f_s,F_s$ replaced by $A,g_s,G_s$, including the spatial tests. The electric field is still the one in (1) on $D$ generated by **all** of $f$. In particular, with $\gamma_s=0$ for angular species,

$$
 0\le dG_s\le e^{3\gamma_s t}\|f_s^0\|_\infty
              (v\cdot n_A)_+\,dt\,dS_y\,dv,\qquad
 G_s(\Gamma^A_t)=\int_A\rho_s(0)-\int_A\rho_s[g_s](t).
 \tag{T1}
$$

Here $\rho_s[z]=\int z\,dv$ and $j_s[z]=\int vz\,dv$. Integrals of densities over $A$ use $dx$.
* The construction is a joint limit of the splitting in sections 3–6 with the selected population killed at its first exit from $A$. The same $f,E$ may be used for every such region, without a measurability claim for dependence on the region.

Under Theorem 2 take $A_L=LA\Subset D_L$. Then

$$
 m_A:=L^{-3}\sum_s G_s(\Gamma^{A_L}_{S})=O_A(a\sigma).
 \tag{T2}
$$

This gives a fractional first-loss bound at every prefix for each species with positive initial inventory in $A_L$. First loss here means the absorbing Green identity (T1) obtained by the stated approximation. No uniqueness of killed solutions or pathwise representation of a limiting particle process is required. This estimate does not count repeated crossings or control kinetic energy at an internal crossing.

### Transport and two auxiliary densities

At each mesh step first choose the implicit field using exactly the unlabelled densities $f_s$ in section 3. For $g_s$ apply the same flight stopped on first exit from $A$, then the same velocity kernel on $A$. Particles removed from $g_s$ remain in $f_s$ until they leave $D$. The mesh exit measure $G_{s,h}$ is given by (11) on $A$. Positivity of the kernel and inclusion of the surviving trajectories give $0\le g_s\le f_s$ throughout, including before and after the update. Formula (11) gives the first bound of (T1) for $G_{s,h}$, since the density at the beginning $t_i$ of a flight is bounded by $e^{3\gamma_s t_i}\|f_s^0\|_\infty$. Conservation of mass for $g_s$ with its exits gives the second identity.

Suppress the species index when unambiguous. Extend $g$ by zero to $D$ and define

$$
 U=(f+g)/3,\qquad W=(2f-g)/3 .
$$

Then $U+W=f$, $2U-W=g$, and both densities lie between $f/3$ and $2f/3$. They undergo the same linear velocity update at the end of each flight. Take the references $\mu_s/2$ for each of them. For

$$
 b(p)=p\log(2p)+(1-p)\log(2(1-p)),\qquad
 c_0=b(1/3)=b(2/3),\qquad c_1=(\log 2)/3
$$

the entropy identity is

$$
 {\cal H}(U\mid\mu_s/2)+{\cal H}(W\mid\mu_s/2)
 ={\cal H}(f\mid\mu_s)+\int f b(p),\qquad p=U/f .
 \tag{T3}
$$

Here measures associated to densities use $dx\,dv$ and $p$ may be set to $1/3$ at vacuum. On $[1/3,2/3]$, $0\le b\le c_0$ and $|b'|\le\log 2$.

During a flight the only change in $p$ along an unlabelled characteristic before it leaves $D$ is a possible reset to $1/3$ on first exit of its still selected part from $A$. The increase in $f b(p)$ is at most $c_1 g$ evaluated just before that reset. To integrate this statement, split the initial phase points into trajectories surviving in $D$ and trajectories exiting $D$, as for (13). On either part the reset cost is bounded by $c_1$ times the initial selected density on points that hit $\partial A$ during that flight. By (11) on $A$ its integral over both parts is at most $c_1$ times the mass of $G_s^i$ in the step. There is no cost from later passages. Since $\bar A\subset D$, every outer exit has $p=1/3$ and the two outer exit measures are $F_s^i/3$ and $2F_s^i/3$. Their entropies relative to $\lambda_s^i/2$ add up to $\mathcal H(F_s^i\mid\lambda_s^i)+c_0 F_s^i(\Gamma)$ by (T3) on the wall. This calculation uses only the two first-hit formulas and avoids any estimate on the total number of transverse crossings.

Write $\mathcal F_2$ for the sum of the two bulk entropies per species plus the **single** electric energy from (1) divided by $T$. The kinetic terms in their combined entropy still use $U+W=f$, so (12) is unchanged. Add the preceding binary entropy comparison to (13) and apply (14) or (15) to each of $U,W$. At every mesh time $t=t_k$ one obtains

$$
 \begin{split}
 \mathcal F_2(t)&+\sum_{i<k}h\sum_s
       \left[A_{s,h}(\widetilde U_s^{i+1})+A_{s,h}(\widetilde W_s^{i+1})\right]\\
 &+\sum_s\left[{\cal H}(F_{s,h}|_{\Gamma_t}\mid\lambda_s|_{\Gamma_t})
                  +c_0 F_{s,h}(\Gamma_t)\right]\\
 &\le \mathcal F_2(0)+\sum_s\lambda_s(\Gamma_t)
                         +c_1\sum_s G_{s,h}(\Gamma^A_t).
 \end{split}
 \tag{T4}
$$

Here tildes indicate values before the velocity update. Although a selected particle can become unselected, the two auxiliary densities stay a positive fraction of $f$ wherever $f>0$. This is what gives the bounded derivative in the reset estimate.

### Passing the selected population to the limit

At fixed smooth magnetic approximation and fixed potential space, the electric field on every flight is bounded uniformly in $h$ by the coefficient box in section 3. We first control the tails of $G_{s,h}$. For one flight integrate the change of $|v|^2$ along the selected trajectories up to first exit or the endpoint. Its absolute rate is bounded by $2|q_s/m_s|\|\bar E\|_\infty |v|$. The OU update increases the integrated second moment by at most $3\theta_s(1-e^{-2\gamma_s h})\int g_s^0$ and the angular update preserves it. Telescoping over steps and using $g_{s,h}\le f_{s,h}$ and the intermediate moment bound in section 4 gives

$$
 \int_{\Gamma^A}|v|^2\,dG_{s,h}\le C_{V,S,D}.
$$

The constant here may depend on the species and data. In particular there is no need for a bound independent of $V$ at this stage.

The density bound in (T1) gives a uniform bound on $G_{s,h}$ over a time interval of length $\delta$ restricted to $|v|\le R$ by $C_{R,S,A}\delta$. The tail beyond $R$ is at most $C_{V,S,D}R^{-2}$. Consequently the measures are tight and uniformly small on short time intervals. The proof of (18) on $A$ applies with $G_{s,h}$ in place of $F_{s,h}$. All velocity update estimates hold by $g_{s,h}\le f_{s,h}$ and the common kernels. Thus, after simultaneous extraction with the unlabelled solution, the flights, left mesh values and right pre-update values converge on the test classes of section 5 to a common narrowly continuous $g_s$. The inequality $0\le g_s(t)\le f_s(t)$ follows by nonnegative continuous tests after zero extension. In particular $g_s(t)$ gives $\partial A$ no mass. The exit measures converge narrowly on $\Gamma^A$. The pointwise-in-time density multiplier in (T1) passes against nonnegative compactly supported continuous wall tests, giving the same domination as measures. There is no time atom. Hence the restrictions to all time prefixes converge, also for mesh endpoints tending to the chosen time. Applying the weak equation argument of section 5 on $A$ gives (T1) and the selected Green identity, including tests independent of $v$. In that argument the force is the already converging midpoint force of the unlabelled problem.

For the passage to the full Poisson field or bounded $B$, write $l$ for the index of the continuous-time approximations. The preceding exit second-moment argument used an electric supremum bound depending on the modes. We replace it by a fractional moment bound with constants uniform in $l$ at fixed $D,S$. For $R\ge1$ let

$$
 \langle v\rangle=(1+|v|^2)^{1/2},\qquad
 w_R(v)=\langle v\rangle^{1/2}\eta(v/R),
$$

where $\eta$ is a smooth radial cutoff, nonincreasing in radius, equal to one on the unit ball and zero outside the ball of radius two. Differentiating on the cutoff annulus as well as the region where $\eta=1$ gives

$$
 0\le w_R\le \langle v\rangle^{1/2},\qquad
 |\nabla_v w_R|\le C\langle v\rangle^{-1/2},\qquad
 |D_v^2 w_R|\le C\langle v\rangle^{-3/2}.
$$

Both the angular collision term and the magnetic term vanish by radiality. For OU, $|C_s^*w_R|\le C_s\langle v\rangle^{1/2}$. To estimate the electric term let $K_l(t,x)=\int |v|^2 f_{s,l}(t,x,v)\,dv$ and $M=\sup_{l,t}\|f_{s,l}(t)\|_\infty$, finite by (19). For every $r>0$,

$$
 \int\langle v\rangle^{-1/2}g_{s,l}\,dv
 \le C M r^{5/2}+r^{-5/2}K_l(t,x).
$$

Indeed the first term integrates $|v|^{-1/2}$ on $|v|\le r$ and the second uses $|v|^{-1/2}\le r^{-5/2}|v|^2$ on the complement. Optimizing in $r$, with zero cases obtained by limits, bounds the left side by $C M^{1/2}K_l(t,x)^{1/2}$. Its $L_x^2$ norm is uniformly bounded in $l,t$ by (19).

Fix any $t\in[0,S]$. Apply the selected Green identity up to this time to the compactly supported test $w_R$, discard the nonnegative terminal integral and use Cauchy–Schwarz in $x$. This gives

$$
 \begin{split}
 \int_{\Gamma^A_t}w_R\,dG_{s,l}
 &\le\int_{A\times\mathbb R^3}\langle v\rangle^{1/2}g_s^0\,dx\,dv
 +C_s\int_0^t\!\int_{A\times\mathbb R^3}\langle v\rangle^{1/2}g_{s,l}\,dx\,dv\,dt'\\
 &\quad+C_s M^{1/2}\int_0^t\|E_l\|_{L^2(D)}
                           \|K_l\|_{L^1(D)}^{1/2}\,dt'
 \le C_{D,S}.
 \end{split}
 \tag{T5}
$$

The constant is independent of $R,l,t$ and can depend on the fixed data. Monotone convergence as $R\to\infty$ yields the $\langle v\rangle^{1/2}$ moment bound at each time. In particular the total tail of $G_{s,l}$ is $O_{D,S}(R^{-1/2})$ by taking $t=S$. This estimate does not require a limiting integral of $E\cdot j_s[g_s]$.

Together with (T1), (T5) yields tightness and uniform smallness on short time intervals just as for the mesh measures. The uniform integral estimates in section 6 for compact velocity tests hold on $A$ by domination by $f_{s,l}$. We extract the selected paths and wall measures simultaneously with the unlabelled paths as before. The force products pass using the same strong convergence of $E_l$ and $B_l$ in $L^1_{t,x}$ and the uniform density bound on each velocity ball. The potentials are determined solely by $f_l$ throughout. The spatial tests pass by the uniform first-moment tail of $g_{s,l}$ in the volume. The selected Green identity and (T1) follow at every time.

At both limits the auxiliary densities converge by linearity on all the bulk test classes of sections 5 and 6. Their first moments have uniform tails since $U,W\le f$. Hence (5) gives lower semicontinuity of their bulk entropies, and (8) gives lower semicontinuity of their actions as in section 5, including the angular weights by first restricting to compact radial bands. The electric energies converge as in section 6. The exit entropies are lower semicontinuous on each prefix and both exit masses converge there. In particular the positive term involving $G_{s,h}$ on the right of (T4) converges. Thus (T4) holds for every $t$ in the limit with the mesh action replaced by

$$
 D_2(t)=\sum_s\int_0^t\left[A_s(U_s(t'))+A_s(W_s(t'))\right]\,dt' .
$$

One may first fix the unlabelled approximations and all their convergent subsequences in sections 5 and 6. For each $A$ extract further subsequences at each fixed mode dimension and then along the mode limit. The unlabelled limits do not change. This proves the assertion about a common $f,E$. For any finite or countable list of regions diagonal extraction also yields simultaneous convergence.

### Quantitative first-exit estimate

Use Theorem 2 with $P_L=a^2\sigma$, $\alpha=K a\sigma$ and $d_2=L^{-3}D_2(S)$. Include both strips of $\partial A_L$ in $Q$. By (20), $H_*+d\le C P_L$. Put $\mathcal Z=\{U_s,W_s\}_s$. Repeating (23)–(25) with $d_2$ for the action and bounding the other factors by the unlabelled moments since $U_s,W_s\le f_s$ gives

$$
 \frac{L^{-3}}{\alpha L}\sum_{z\in\mathcal Z}
      \int_0^S\!\int_Q |j[z]|\,dx\,dt
 \le \frac{C}{K a}\big(\sqrt{d_2(\alpha+H_*)}+H_*+\alpha\big)
 \le C\left(\alpha+\frac{\sqrt{d_2 P_L}}{a}\right).
 \tag{T6}
$$

Here $j[z]$ uses the species of $z$. For $N_s(t)=\int_{A_L}\rho_s(t)$ the very same upper and lower cutoffs as in the cell argument yield

$$
 L^{-3}\sum_s |N_s(t)-N_s(0)|\le C\alpha
 \qquad(0\le t\le S).
 \tag{T7}
$$

We next exploit the binary entropy at both endpoints of (T4). Initially $p$ is one of $1/3,2/3$ everywhere of positive density, so $\mathcal F_2(0)=\mathcal F(0)+c_0\sum_s\int f_s^0$. Outside $A_L$ the binary entropy stays at $c_0$ per unit mass. Inside $A_L$, comparing $p$ to $2/3$ and using the bound on $b'$ gives

$$
 0\le c_0 f_s-f_s b(p)\le c_1(f_s-g_s).
$$

Consequently the terminal entropy deficit satisfies

$$
 \begin{split}
 \mathcal F_2(t)&\ge\mathcal F(t)+c_0\sum_s\int f_s(t)
              -c_1\sum_s\int_{A_L}\big(\rho_s(t)-\rho_s[g_s](t)\big),\\
 \int_{A_L}\big(\rho_s(t)-\rho_s[g_s](t)\big)
              &=N_s(t)-N_s(0)+G_s(\Gamma^{A_L}_t).
 \end{split}
 \tag{T8}
$$

The second line follows from (T1). The sign of the change in $N_s$ is important, since only an upper bound is used in (T7).

Insert (T8) into the limiting (T4) at $S$. The terms with $c_0$ cancel exactly by unlabelled mass conservation including the outer exits. In the wall entropy use the constant test $-a$ from (5), which gives $\mathcal H(F_s\mid\lambda_s)\ge -a F_s(\Gamma)+(1-e^{-a})\lambda_s(\Gamma)$. By the change of reference in section 7 and (20),
$L^{-3}(\mathcal F(0)-\mathcal F(S))\le C(L^{-2}+a^2\sigma)$.
Dividing by $L^3$ and using (T7) now gives

$$
 d_2\le a m+C(S/L)e^{-a}+C P_L+2c_1 m_A+C\alpha
       \le C(P_L+m_A).
 \tag{T9}
$$

The two occurrences of $c_1 m_A$ come from the reset cost and the terminal deficit. In particular the order-one initial binary entropy has disappeared.

Finally test the selected equation on $A_L$ by a cutoff equal to one on $\partial A_L$, supported within the inner strip and with gradient bounded by $C/(\alpha L)$. Discard the nonnegative terminal integral as in (22). The initial strip mass is $O(\alpha L^3)$ and $j[g_s]=2j[U_s]-j[W_s]$. Thus (T6) and (T9) imply

$$
 m_A\le C\alpha+\frac{C}{a}\sqrt{d_2 P_L}
 \le C\alpha+\frac{C}{a}\sqrt{m_A P_L}
 \le C\alpha+\tfrac12m_A+C P_L/a^2.
$$

Since $P_L/a^2\le\alpha$, absorption proves (T2). This also gives $d_2=O(P_L)$. The density and moment constants used for compactness at fixed $D_L,S$ do not occur in these scale estimates.

## 9. Exact kinetic energy at internal exits and a local total energy law

The argument below works directly on the continuous-time solutions of Theorems 1 and 3. It uses no uniform elliptic regularity of the finite-dimensional projections. In this section assume in addition that every angular collision frequency satisfies

$$
 Q_s:=\sup_{r\ge1}\frac{\nu_s(r)}{r}<\infty .
 \tag{E0}
$$

This includes bounded high-speed frequencies and the inverse-cube law. The small-speed hypothesis remains the one in Theorem 1. An example below explains the need for some restriction if the only initial velocity moment assumed is the second.

**Theorem 4 (energy balances).** For either version of the grounded potential and each fixed finite vessel and time interval,

$$
 \sum_s\int_0^S\!\int_{D\times\mathbb R^3}|v|^3 f_s\,dx\,dv\,dt<\infty,\qquad
 \sum_s\int_0^S\!\int_{D\times\mathbb R^3}|E|\,|v| f_s\,dx\,dv\,dt<\infty .
 \tag{E1}
$$

For $z=f_s$ on $\Omega=D$ use the exit measure $H=F_s$, and for $z=g_s$ on $\Omega=A$ use $H=G_s$ of Theorem 3. Define

$$
 k_s[z]=\int e_s z\,dv,\qquad \mathcal P_s[z]=\int v e_s z\,dv,\qquad
 b_s^{\rm bath}[z]=\gamma_s(3T\rho_s[z]-2k_s[z]),
$$

where $\gamma_s=0$ for angular scattering. Write $\Gamma^\Omega_t=[0,t]\times\partial\Omega\times\mathbb R^3$. In both cases $\int_{\Gamma^\Omega_S}e_s\,dH<\infty$. For every smooth scalar test $\chi$ on a neighborhood of $[0,S]\times\bar\Omega$ and every $t\in[0,S]$,

$$
 \begin{aligned}
 \left[\int_\Omega\chi k_s[z]\,dx\right]_0^t
      +\int_{\Gamma^\Omega_t}\chi e_s\,dH
  =\int_0^t\!\int_\Omega
   \left(k_s[z]\partial_{t'}\chi+P_s[z]\cdot\nabla\chi
   +\chi\big(q_s E\cdot j_s[z]+b_s^{\rm bath}[z]\big)\right)dx\,dt' .
 \end{aligned}
 \tag{E2}
$$

In particular for the selected population this gives the exact first-exit energy identity

$$
 \int_{\Gamma^A_t} e_s\,dG_s
  =\int_A\big(k_s[g_s](0)-k_s[g_s](t)\big)\,dx
    +\int_0^t\!\int_A\big(q_s E\cdot j_s[g_s]+b_s^{\rm bath}[g_s]\big)\,dx\,dt'.
 \tag{E3}
$$

The field throughout is generated by the entire population.

For the **full** Dirichlet Poisson problem, set

$$
 \mathcal U=\sum_s k_s[f_s]+\frac{\epsilon}{2}|E|^2,\qquad
 \mathcal P=\sum_s \mathcal P_s[f_s]+\phi(J+\epsilon\partial_t E),\qquad
 \mathcal B=\sum_s b_s^{\rm bath}[f_s].
$$

All three are integrable in space-time. The following identity holds for every $\chi$ as above on $D$ and at every time,

$$
 \left[\int_D\chi\mathcal U\,dx\right]_0^t
    +\sum_s\int_{\Gamma_t}\chi e_s\,dF_s
   =\int_0^t\!\int_D\big(\mathcal U\partial_{t'}\chi+
               \mathcal P\cdot\nabla\chi+\chi\mathcal B\big)\,dx\,dt'.
 \tag{E4}
$$

In particular the interior equation is $\partial_t\mathcal U+\nabla\cdot\mathcal P=\mathcal B$. With only angular scattering the source $\mathcal B$ is zero.

### The electric estimate used in the proof

We use the bounded inverse of the Dirichlet Laplacian

$$
 (-\Delta_D)^{-1}:W^{-1,p}(D)\longrightarrow W^{1,p}_0(D)
 \qquad(p=3,\ 3/2),
 \tag{E5}
$$

where $W^{-1,p}$ is the dual of $W^{1,p'}_0$. This is the ordinary bounded-domain estimate in [Shen and Wallace, Theorem 5.1, p. 14](https://arxiv.org/pdf/2209.00192#page=14). It applies for all $1<p<\infty$ on a bounded $C^1$ domain. The solution operators at these two exponents agree on common data by inclusion of spaces and uniqueness.

By (7), $\rho_c$ is bounded in $L^\infty_t L^{5/3}_x$, hence in $L^\infty_t L^{3/2}_x$. The embedding $W^{1,3/2}_0\hookrightarrow L^3$ puts this last spatial space in $W^{-1,3}$. Thus (E5) gives

$$
 \phi\in L^\infty_t W^{1,3}_0(D),\qquad E\in L^\infty_t L^3_x .
 \tag{E6}
$$

The $p=3$ solution is the one in (1) by uniqueness in $H^1_0$. For a fixed finite space (E6) follows instead from the bounded charge coefficients and smooth modes. The estimates used here can depend on the fixed vessel, time, initial data and, in the finite-space case, the chosen modes.

### A multiplier for the third moment

Fix one species, write $r=|v|$, $\langle v\rangle=(1+r^2)^{1/2}$ and $y=x-x_0$ for a fixed point $x_0$. Let $\eta$ be a smooth radial cutoff, nonincreasing in radius, equal to one on the unit ball, zero outside the ball of radius two, and between zero and one. Write $\eta_R(v)=\eta(v/R)$, $R\ge1$. Choose $\kappa\ge1+Q_s^2$ for angular scattering and $\kappa=1$ for OU. Use in (3) the smooth compact-velocity test

$$
 \Psi_R(x,v)=e^{\kappa |y|^2}(y\cdot v)\langle v\rangle\,\eta_R^4.
$$

The spatial exponential allows even linear growth of $\nu_s$ at high speed. It has a fixed bound on $D$ and is used only in this fixed-domain argument. The streaming derivative equals

$$
 v\cdot\nabla_x\Psi_R
 =e^{\kappa |y|^2}\langle v\rangle\,\eta_R^4
     \big(r^2+2\kappa(y\cdot v)^2\big).
$$

For angular scattering $C_s^*\Psi_R=-2\nu_s(r)\Psi_R$, by the first spherical harmonics. For $r\ge1$ their combined bracket is bounded below by

$$
 r^2+2\kappa(y\cdot v)^2-2\nu_s(r)y\cdot v
 \ge r^2-\nu_s(r)^2/(2\kappa)\ge r^2/2.
$$

For $0<r<1$ the negative contribution is bounded in absolute value by $C(1+r^{-2})$, which is integrable against the uniformly bounded $f_s$ on this velocity ball. For OU the streaming derivative alone gives the lower bound and $|C_s^*\Psi_R|\le C\langle v\rangle^2$ uniformly. Indeed

$$
 |\Psi_R|\le C\langle v\rangle^2,\qquad
 |\nabla_v\Psi_R|\le C\langle v\rangle\,\eta_R^3,\qquad
 |D_v^2\Psi_R|\le C ,
$$

using $R\le r\le2R$ on the support of cutoff derivatives. The magnetic term is bounded by $C\|B\|_\infty\langle v\rangle^2$. Both endpoint integrals and the outer wall integral of $|\Psi_R|$ are bounded uniformly in $R$ by Theorem 1 and the exit second moment from (4)–(5).

It remains to estimate the electric term while the third moment is still unknown. For $M=\sup_t\|f_s(t)\|_\infty$ let

$$
 m_R(t,x)=\int r^3 \eta_R^4 f_s\,dv,\qquad
 X_R=\int_0^S\!\int_D m_R\,dx\,dt.
$$

The key interpolation retains enough of the cutoff after differentiation. For any $b>0$, split at $r=b$. On the inner ball the first moment is bounded by $C M b^4$. On the complement write $r\eta_R^3=(r^3\eta_R^4)^{3/4} r^{-5/4}$ and apply Hölder with respect to $f_s\,dv$. This gives

$$
 \int r\eta_R^3 f_s\,dv
 \le C M b^4
   +m_R^{3/4}\left(\int_{r>b}r^{-5}f_s\,dv\right)^{1/4}
 \le C M b^4 + C m_R^{3/4} M^{1/4}b^{-1/2}.
$$

Taking $b=(m_R/M)^{1/6}$, with zero cases by limits, gives the bound $C M^{1/3}m_R^{2/3}$. The integral with $\langle v\rangle$ in place of $r$ costs at most an additional $C M$ on $r<1$. Thus (E6) and Hölder on space-time bound the electric contribution by $C(1+X_R^{2/3})$.

Rearrange (3) at $t=S$ to put streaming, together with the angular term if applicable, on one side. By the preceding bounds and the bounded small-speed contribution to $X_R$,

$$
 X_R/2\le C(1+X_R^{2/3}).
$$

Each $X_R$ is finite before this estimate by compact velocity support. Hence they are uniformly bounded. Monotone convergence proves the third-moment assertion of (E1). The same interpolation gives

$$
 \int_{\mathbb R^3} |v|f_s\,dv\ \in L^{3/2}((0,S)\times D).
 \tag{E7}
$$

In view of (E6) this proves the second assertion of (E1). Domination by $f_s$ gives the corresponding statements for every selected density $g_s$ without requiring an internal exit energy bound in advance.

### Passing the radial kinetic energy test

For $z,\Omega,H$ as in the statement, first fix any $t\in[0,S]$ and test the Green identity by $e_s\eta_R$ with no spatial factor. The magnetic and angular terms vanish exactly. The derivatives satisfy

$$
 |\nabla_v(e_s\eta_R)|\le C_s r,\qquad
 |D_v^2(e_s\eta_R)|\le C_s .
$$

The electric contribution is dominated by an integrable multiple of $|E| r z$ by (E1). The OU term is bounded by $C_s(1+r^2)z$ in the integral and converges to $\gamma_s(3T-2e_s)z$. The endpoint integrals converge by the second-moment bounds at these particular times. The exit integral increases to $\int_{\Gamma^\Omega_t}e_s\,dH$ by monotone convergence, and all other terms have finite limits. This proves its finiteness, including at $t=S$, and proves (E3).

Now test by $\chi e_s\eta_R$. The streaming term is dominated by $C_{\chi,s}|v|^3 z$, integrable by (E1), and the wall term is dominated by $\|\chi\|_\infty e_s$ with respect to $H$. All other limits are as for the radial test. This proves (E2) at every time. In particular no convergence of unbounded kinetic energies of the approximating exit measures has been assumed.

### Local field energy and boundary terms

Return to the full potential. The spatial tests in (3) with support in $D$ give $\partial_t\rho_c=-\nabla\cdot J$ there. By (E7), $J\in L^{3/2}_{t,x}$. It follows that $\rho_c\in W^{1,3/2}(0,S;W^{-1,3/2}(D))$, since $\rho_c$ itself belongs to this time-integrability class with values in $W^{-1,3/2}$ and the distributional derivative is represented there by $-\nabla\cdot J$. To see the derivative identity in this space, first test by products of a smooth scalar function of time and a compactly supported smooth function of space, then use density in $W^{1,3}_0$. Applying the bounded time-independent inverse (E5) to this identity gives

$$
 \partial_t\phi\in L^{3/2}_t W^{1,3/2}_0(D),\qquad
 \partial_tE\in L^{3/2}_{t,x},\qquad
 \nabla\cdot C=0,\qquad C=J+\epsilon\partial_t E .
$$

The last identity uses $\epsilon\nabla\cdot E=\rho_c$. It holds in space for almost every time. In particular $\phi C$ and $E\cdot C$ are integrable by (E6).

The product rule $\partial_t(\epsilon|E|^2/2)=\epsilon E\cdot\partial_t E$ holds in distributions with an integrable right side. For instance mollify in time on compact subintervals. The fields converge in $L^3$ and their derivatives in $L^{3/2}$ on space-time, so both the squares and the products converge in $L^1$. The field energy has a continuous $L^1_x$ representative because $E\in C_tL^2_x$ from Theorem 1. Thus the integrated rule uses its given values at every pair of times, including the endpoints.

For almost every time $\chi\phi\in W^{1,3}_0(D)$ by grounding. It is a valid test of $\nabla\cdot C=0$ by density, even for $\chi$ nonzero on the wall. Hence

$$
 \int_D\phi C\cdot\nabla\chi\,dx
 =\int_D\chi E\cdot C\,dx
 =\int_D\chi E\cdot J\,dx+\epsilon\int_D\chi E\cdot\partial_t E\,dx .
$$

After integration in time this gives

$$
 \left[\int_D \chi\frac{\epsilon |E|^2}{2}\,dx\right]_0^t
 =\int_0^t\!\int_D\left(
 \frac{\epsilon |E|^2}{2}\partial_{t'}\chi
   +\phi C\cdot\nabla\chi-\chi E\cdot J\right)dx\,dt' .
$$

Adding the species identities (E2) on $D$ cancels the electric work and proves (E4). No normal trace of $C$ is needed. The proof of the local field identity uses the full Poisson equation, since a projected equation in general supplies no divergence identity on arbitrary interior tests.

### Signed flux through an internal surface

For $0\le t_0\le t_1\le S$ let $\overline{\mathcal P}=\int_{t_0}^{t_1}\mathcal P(t)\,dt\in L^1(D)$. Equation (E4) gives

$$
 \nabla\cdot\overline{\mathcal P}
 =\mathcal U(t_0)-\mathcal U(t_1)+\int_{t_0}^{t_1}\mathcal B(t)\,dt
 \quad\hbox{in }D .
$$

The right side belongs to $L^1(D)$. For an internal region $A\Subset D$ as above, choose smooth compactly supported $\chi_n$ bounded between zero and one tending almost everywhere to $\mathbf 1_A$. The total signed outward flux over the interval is well-defined by

$$
 \begin{aligned}
 \mathfrak F_A(t_0,t_1)
 &=-\lim_{n\to\infty}\int_D\overline{\mathcal P}\cdot\nabla\chi_n\,dx\\
 &=\int_A\big(\mathcal U(t_0)-\mathcal U(t_1)\big)\,dx
       +\int_{t_0}^{t_1}\!\int_A\mathcal B\,dx\,dt .
 \end{aligned}
 \tag{E8}
$$

The distributional divergence and dominated convergence prove independence of the cutoffs. For smooth fluxes this is the usual outward surface integral by the divergence theorem. No pointwise surface value of an arbitrary $L^1$ vector field is asserted.

In the scaling of Theorem 2 with only angular species the signed flux is small uniformly over internal regions and subintervals. By (26) the kinetic inventories at both endpoints differ from launch by $O(L^3 a\sqrt\sigma)$, and the field energy divided by $L^3$ is at most $T H_*$. Since $\mathcal B=0$,

$$
 L^{-3}\sup_{A\Subset D_L,\ 0\le t_0\le t_1\le S}
          |\mathfrak F_A(t_0,t_1)|
 \le C\big(\sqrt{H_*}+L^{-2}+H_*\big)
 =O(a\sqrt\sigma),
$$

which is $O_\tau((\log L)L^{-1/10})$ for $S=\tau L$. This statement concerns signed **total** flux, including the electrostatic flux. Oppositely directed transfers can cancel. Formula (E3) proves finiteness and an exact balance of first-exit energy but gives no corresponding smallness estimate by itself. With OU species (E8) includes the integrated energy exchange with the bath.

### Why unrestricted high-speed angular rates present an obstruction

The original assumptions on angular frequencies impose only a small-speed upper bound. For every $\delta>0$, take $\nu(r)=1+r^{1+\delta}$, one species with $q=0$, $B=0$, and initial data

$$
 f^0(x,v)=h(x)\langle v\rangle^{-5-b},\qquad
 0<b<\min(1,\delta),
$$

where $h$ is nonnegative, smooth, compactly supported inside $D$ and has positive integral. These data meet Theorem 1, including the finite initial second moment. Every solution of its Green identity has infinite time-integrated third moment on every interval $[0,S]$ with $S>0$.

Indeed, take a fixed smooth nonnegative radial function $\omega$ supported in $1<|v|<2$, bounded by one and positive on some subannulus. Write $\omega_R(v)=\omega(v/R)$ and $N_R(t)=\int\omega_R f(t)\,dx\,dv$. The radial test gives $N_R(t)\le N_R(0)$ by nonnegative exits and $N_R(0)$ is bounded above and below by positive multiples of $R^{-2-b}$ for large $R$. Choose $0\le\zeta\le1$ smooth, supported strictly inside $D$ and equal to one near the support of $h$. Test by

$$
 \omega_R(v)\left(\zeta(x)+\frac{v\cdot\nabla\zeta(x)}{2\nu(r)}\right).
$$

The wall term is zero and the initial integral is $N_R(0)$. Angular diffusion on the correction cancels streaming on $\zeta$ exactly. The remaining derivative is
$\omega_R v^\top D^2\zeta\,v/(2\nu(r))$,
bounded in absolute value by $C R^{1-\delta}\omega_R$. The correction in the test itself is bounded by $C R^{-\delta}\omega_R$. Hence

$$
 (1+C R^{-\delta})N_R(t)
   \ge (1-C t R^{1-\delta})N_R(0).
$$

For $0\le t\le T_R=\min(S,c R^{\delta-1})$ with fixed sufficiently small $c>0$, the shell mass is at least a fixed positive fraction of its initial value. Thus the integrated third moment is bounded below by a positive constant times $R^3 T_R N_R(0)$, which diverges as $R\to\infty$. This obstruction concerns (E1) under the general initial-data hypotheses. It gives no counterexample for Maxwellian launch or to Theorems 1–3.

## 10. Dependencies, sources and prior work

The mathematical dependencies are classical finite-dimensional ODE theory, Liouville's Jacobian formula, the equal-dimensional area formula for locally Lipschitz maps in charts, Brouwer, compactness of tight finite measures on Polish spaces, Ascoli, the Hilbert representation theorem, and Sobolev and Rellich compactness on a bounded smooth domain. The proof uses the area formula only for smooth fields on finite steps, on bounded chart pieces before countable exhaustion. The compact embedding used for the electric field is strictly subcritical in three dimensions. The uniform boundedness of the initial densities is an actual hypothesis in that argument.

These primary sources give related results and specify the context. We do not use a published theorem about a different wall law as an existence theorem for (2).

* [Ben Abdallah and Dolbeault, *Relative entropies for kinetic equations in bounded domains*, section 3.2, pp. 14–15](https://www.ceremade.dauphine.fr/~dolbeaul/Preprints/Fichiers/article-17-11-01.pdf#page=14) give the electrostatic relative entropy, boundary contribution and linear Fokker–Planck dissipation for equilibrium-compatible data. Here the reference Maxwellian is positive at an absorbing boundary, which is why the reference flux in (13) and its cancellation in (21) matter.
* [Wu, Lin and Liu, *Diffusion limit of kinetic equations for multiple species charged particles*, Proposition 3.1 and Theorem 3.1](https://arxiv.org/pdf/1306.3053#page=10) treat multispecies VPFP in a bounded domain with reflection, a Neumann potential and neutrality. Our different boundary conditions permit unequal species losses.
* [Herda, *On massless electron limit for a multispecies kinetic system with external magnetic field*, equations (3.8)–(3.9)](https://arxiv.org/pdf/1504.08139#page=11) estimates electron current by Fokker–Planck dissipation in a whole-space magnetic system. We obtain a space-time current estimate from the entropy drop of a Gaussian kernel.
* [Adams, Duong and dos Reis, *Operator-splitting schemes for degenerate, non-local, conservative-dissipative systems*, Theorem 2.4 and section 5.3](https://arxiv.org/pdf/2105.11146#page=8) prove convergence of a whole-space conservative and variational dissipative split under their Assumption 2.1, including a regularized VPFP application. The boundary, the implicit endpoint charge, the explicit velocity kernels and the Dirichlet limit here require separate arguments.
* [Lelièvre, Ramil and Reygner, *A probabilistic study of the kinetic Fokker–Planck equation in cylindrical domains*, Propositions 2.7–2.8](https://arxiv.org/pdf/2010.10157#page=6) treat grazing and exit for Langevin paths, with a position force under their stated regularity conditions. Formula (10) instead concerns a deterministic smooth flight with a velocity-dependent Lorentz force. It avoids invoking that stochastic theorem for a discontinuous magnetic field.
* [Abel et al., *Linearized model Fokker–Planck collision operators for gyrokinetic simulations. I. Theory*, section II](https://arxiv.org/pdf/0808.1300#page=2) explain the role and limitations of pitch-angle scattering in plasma collision models. Our angular operator acts on the full sphere at fixed speed with no momentum-restoring term.

## 11. Claims and evidence

* **Complete mathematical proof.** Theorem 1 constructs distributional solutions with outgoing measures, the grounded Poisson equation and current dissipation. Sections 2–6 include the case of a prescribed bounded measurable magnetic field.
* **Complete mathematical proof.** Theorem 2 controls outer loss, kinetic energy reaching the vessel, departure from local thermal data, pressure-cell inventories, electric energy and integrated current action. The initial Maxwellians can have different densities on either side of a surface at a common temperature.
* **Complete mathematical proof.** Theorem 3 counts the loss of the population initially selected in any one internal region, with the same electric field generated by all particles. The estimate concerns its absorbing Green identity.
* **Complete mathematical proof.** Theorem 4 gives third-moment integrability, internal exit energy balance and, with the full Poisson equation, signed total energy flux. It assumes (E0). The last example in section 9 disproves unrestricted third-moment integrability under only the general initial data hypotheses of Theorem 1.
* **Compiled Lean theorems.** In the default library, `Bath.grounded_flight` gives the common modal voltage and the stopped kinetic plus field energy identity for a bounded smooth magnetic field, smooth grounded modes of bounded derivative, a parametrized vessel, integrable data and an absolutely continuous phase marginal. `Bath.ouKick_dual` bounds the tested incoming current by the Gaussian entropy drop for a probability law with integrable velocity and finite relative entropy. `Bath.sphere_drop` gives (15) on a positive-mass shell for a nonnegative integrable density with integrable entropy. [The compilation record](circular-formalization.md) lists exact sources and remaining obligations. These components do not imply the continuum theorems in Lean.
* **Counterexample to a proposed extension, complete mathematical proof.** The same current control cannot be deduced solely from standard momentum-conserving multispecies Landau dissipation. At one spatial point take Maxwellians at common temperature and common nonzero drift $w$. For any pair and any velocities, the difference of mass-scaled velocity log-gradients is $-(v-v')/T$, which is annihilated by the Landau projection orthogonal to $v-v'$. Thus the collisional entropy production is zero while each positive-density species has current $\rho_s w\ne0$. This is a local obstruction to the inequality, with no assertion that such data satisfy the absorbing boundary for all times.

## 12. Application and remaining barriers

Take two nested smooth pressure domains inside a bounded smooth vessel. In a region of prescribed pressure $p_i$ choose $b_{Di}=b_{Ti}=p_i/(4T)$ and $b_{ei}=p_i/(2T)$ for singly charged deuterons and tritons and oppositely charged electrons. The launch is neutral, with zero number currents and isotropic total pressure $p_i$. A vacuum exterior is allowed. The hypotheses permit a magnetic field with jumps at the same pressure surfaces. For each fixed time prefix the actual species pressure tensors are close to their initial tensors in normalized spatial $L^1$, by (26), since $|v_jv_k|\le |v|^2$. For centered tensors use also the mean-flow bound following (26). All time estimates are uniform on the stated pulse. This supplies a pressure-compatible launch and an integrated estimate. It does not evolve a magnetic equilibrium or impose the sheet currents by means of the kinetic species.

Theorem 2 uses no magnetic geometry and therefore gives no evidence of magnetic advantage over zero field. The dilation does not supply a minimum buildable size or calibrated engineering time. OU exchanges energy and momentum with a reservoir. Angular diffusion preserves speed in collisions but transfers momentum to a prescribed background. The magnetic field and wall potential are imposed. The model lacks induction, wall charging dynamics, burn sources and fusion yield. Distinct reference temperatures also spoil the common entropy cancellation. Theorem 4 controls total signed energy flux when every species scatters at fixed speed. [N-464](circular-poisson-work.md) bounds the kinetic energy at internal first exit and the absolute work of individual species for the full grounded Poisson field over shorter growing pulses. See section 1 there for the precise duration restrictions. None of these results establishes the full stellarator contract.

The immediate formalization tasks are the first-exit change of variables and the accounting of entropy on the outgoing measure. The subsequent compactness limits require convergence of the common fields, the velocity updates, the outgoing measures and the current actions. The pressure-cell and selected-population estimates then provide targets for connecting the same solutions to finite-pulse budgets.
