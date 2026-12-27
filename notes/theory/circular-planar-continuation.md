# Full Poisson continuation for pressure jumps and inverse-cube angular scattering

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-466` |
| Title | Full Poisson continuation for pressure jumps and inverse-cube angular scattering |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `G-10`, `Q-26`, `Q-27`, `Q-28`, `Q-43` |
| Depends on | [N-465](circular-buffered-core.md) for the local law, stopped approximations and weighted estimates. [N-462](circular-isobaric-burn.md) for the homogeneous comparison. |
| Dependency requirement | Exact stepped launch, planar magnetic limits, fixed speed-dependent angular frequencies, smooth acceptance windows and the stated vacuum collar |
| Produces | A size-independent speed bound through any prescribed fixed pulse, with essential interior comparison and zero incident kinetic flux |
| Difficulty | Research. Velocity variation through a magnetic discontinuity, singular angular scattering and comparison on an infinite plane |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [Bosch.pulse](../../PlasmaLean/Design/CircularMovingGraphBurnBoschPulse.lean) for the homogeneous cell only. The spatial proof is outside Lean. |
| Audit evidence | Two independent reviews of the planar derivative estimate, regularization, field comparison and passage back to the bounded vessel. The regularity arguments and representative choices are made explicit below. |
| Last updated | 2026-12-27 |

## Purpose

The pressure jump is present in the initial data. The difficulty is to bound the speed of particles near it without assuming any smoothing of the prescribed magnetic step or stronger scattering at high energy. The field seen from a large dilated surface can be compared with the field of a one-dimensional problem. The comparison requires a velocity variation bound and a way to identify electrostatic fields in infinite volume.

## 1. Statement and mechanism

Take the grounded reacting model of [N-465](circular-buffered-core.md) on $D_L=LD$ with $\sup_L\|B_L\|_\infty<\infty$ for static prescribed fields. Use its smooth compact launch and intrinsic windows, activated sources, smooth interpolation between the two pressure schedules and actual two-body product law. Prescribe nonnegative bounded Lipschitz cooling schedules on the fixed interval $[0,S]$. The ones in N-462 are Lipschitz by the bounded cell rates and bounded derivatives of the energy ledger functions on their active range. For $S>10$ one can continue them by constants after ten seconds for the existence assertion alone.

Assume the fixed compact $C^2$ pressure interfaces are disjoint, are strictly interior to the vessel and leave an empty macroscopic buffer before its outer wall. Assume that after recentering and rotation about any sequence of points on an interface, the dilated prescribed magnetic fields have subsequences converging locally in $L^1$ to constant one-sided values $B^-,B^+$ separated by the tangent plane. Uniformly bounded prescribed fields with fixed piecewise continuous one-sided traces on the dilated reference geometry have this property. The magnetic jump need not vanish or be small.

The collision frequency is fixed and depends only on speed. For each charged species take $\nu_s>0$ smooth on $(0,\infty)$. Near zero assume
$$
 c r^{-2}\le\nu_s(r)\le C r^{-3},\qquad
 |r\nu_s'(r)|+|r^2\nu_s''(r)|\le C\nu_s(r).
 \tag{A1}
$$
In particular $\nu_s=c_s r^{-3}$ is allowed at all speeds. One may instead use smooth positive bounded high-speed scattering, or splice one high-speed law to another. At positive speeds separated from zero no quantitative lower bound is imposed beyond strict positivity on each compact band. The proof does not cover a frequency bounded at **zero**. A ballistic neutron is permitted since it does not enter the charged source coefficients or the field.

**Theorem.** Under these hypotheses there is a fixed speed envelope for the approximations of N-465, part B, for arbitrarily fine regularizations at each sufficiently large $L$. Hence all the conclusions of that part hold for the actual stepped launch. This includes the actual high-speed losses of the charged particles, the true steps in both pressure and magnetic field, uniform convergence in essential phase supremum on buffered cores for every fixed pulse, zero kinetic outer-wall incidence for sufficiently large dilations, and the same inventory, first-exit and burn comparisons. The result does not identify a practical dilation or give a moving magnetic equilibrium. The gain and thermal margins apply at the durations specified in N-462. The inverse-cube operator here describes pitch-angle scattering with fixed coefficient. Other terms of a Coulomb collision law are absent.

There are two issues in proving uniqueness of the local interface limit.

1. A single planar comparison solution with integrable variation in velocity suffices. We construct one with
$$
 \int_0^S\sup_{a\in\mathbb R}
     \int_{a-3}^{a+3}\int_{\mathbb R^3}|D_v F_s(t)|\,dv\,dz\,dt<\infty ,
 \tag{A2}
$$
where the inner notation denotes the total variation of the velocity derivative measure in $(z,v)$ at each time, and $z$ is the normal coordinate. The initial pressure is a step, and the magnetic coefficient is allowed to be a step on the very same surface. Differentiate the planar equation with respect to time and with the velocity dilation $v\cdot\nabla_v$. This pair of derivatives can be estimated without differentiating $B(z)$ or the spatial step. The singular coefficient left over from the dilation is odd in the normal direction on the sphere. The low-speed angular diffusion controls it by an explicit convex correction to a weighted first-power norm.
2. Compare any translated three-dimensional local limit with this one planar solution. Near the singularity the spatial Coulomb kernel integrated against a planar variation measure has just a logarithmic divergence. At infinity use charge continuity to differentiate the far kernel, and use the available normal decay. This yields an Osgood inequality. It is unnecessary to propagate tangential regularity of the original three-dimensional solutions before translation.

The comparison uses infinite tangent planes and multiple charged species, gains, losses, angular diffusion and a magnetic step. Finite-probability-measure transport stability for ordinary Vlasov–Poisson, such as [Loeper's theorem](https://arxiv.org/abs/math/0504140), does not directly supply this result. The local energy and characteristic arguments in [Caprino, Cavallaro and Marchioro](https://arxiv.org/abs/1608.02336) assume spatial decay of the original plasma. Here only a difference from two nondecaying half-space states has decay.

## 2. Construct a bounded planar reference

Fix a planar jump with normal coordinate $z$, and take the two radial homogeneous launches on its sides. The charged equation for the reference $F_s(t,z,v)$ is
$$
 \partial_t F_s+v_3\partial_z F_s
   +e_s(t,z)\partial_{v_3}F_s+\mathcal B_s(z)F_s
   -\nu_s(r)\Delta_\omega F_s=\mathcal Q_s(t,F).
 \tag{A3}
$$
Here $r=|v|$, $\omega=v/r$, $e_s=(q_s/m_s)\mathcal E$ denotes normal electric acceleration in this note, and $\mathcal B_s=(q_s/m_s)(v\times B(z))\cdot\nabla_v$. Write $\mathcal R_i$ for the three rotation derivatives, so $\sum_i\mathcal R_i^2=\Delta_\omega$ and $\mathcal B_s$ is a bounded linear combination of $\mathcal R_i$. The full planar field is $\mathcal E e_3$ with
$$
 \epsilon_{\rm el}\,\partial_z\mathcal E=\rho_c,\qquad
 \epsilon_{\rm el}\,\partial_t\mathcal E=-J_3,\qquad
 \mathcal E(0)=0 .
 \tag{A4}
$$
The constant $\epsilon_{\rm el}$ is the electric permittivity. Physical density factors in $\rho_c,J_3$ are understood throughout. The current law in (A4) fixes the integration constant of the one-dimensional Poisson equation.

### 2.1. Source hypotheses and regularization

Use the compact multiplier $\beta_s$ of N-465, section 2, through a prescribed large speed ball, ultimately containing the stopped solutions and the planar reference. All electron, ash, exhaust and measured moments use that same multiplier, with the accepted fuel kernel, product law, fast transfer cutoff, activation and electron normalizations otherwise unchanged. Thus the regularized local law conserves charge exactly. Its nonnegative gains have fixed compact support, vanish in vacuum and are bounded on the actual evolution independently of the auxiliary outer window. Indeed the two fuel species have no gains. The outgoing Jacobian bound and bounded incident phase box control both products. The active charged count, electron number floor and specified electron mean range bound all other gains. These observations apply to the regularized equations below because their linear evolution preserves positivity and contracts the phase supremum. The loss rates are nonnegative. The charged count is nonincreasing under the source. Arbitrary outer moments of the final solution are recovered by deleting the multiplier after support control.

To perform differentiations one may smooth the scalar minimum in the energy-pool law while preserving the preceding properties. For nonnegative arguments $a,b$, smoothly approximate $\min(a,b)$ from below by taking a smooth positive-part approximation from below of $(a+b-\sqrt{(a-b)^2+\delta^2})/2$. For this positive part use the integral from zero to the positive part of the argument of a smooth step rising from zero to one on $[0,\delta]$. The result is nonnegative, vanishes at zero, converges uniformly and has bounded first derivatives independently of $\delta$. Use it in both entries of the energy pool. Smooth the precomputed bounded Lipschitz time schedules by nonnegative mollification after constant extension with the same uniform Lipschitz bound. The charge identities do not depend on the energy split. Any smooth denominator floors and temperature regularization are used only off the active set. The physical min and schedules are restored in the limit. For the reference calculation use the smooth incident law, with its smooth cutoffs and compactly supported outgoing gains, as in N-462.

### 2.2. A long normal torus and smooth approximations

Initially work on a periodic normal interval of length $P$, with two opposite interfaces separated by $P/2$ and homogeneous alternating data between them. Smooth the step in the neutral launch by spatial convolution at scale $\delta$. The launch remains radial and neutral, has uniformly bounded spatial total variation and compact velocity support. Smooth the static magnetic step on the torus with a uniform supremum bound. Let $0<\delta<1$ and write $h=(r^2+\delta^2)^{1/2}$. Use angular coefficient $\nu_{s,\delta}(r)=\nu_s^{\rm ext}(h)$, with a smooth positive extension equal to a positive constant beyond a large fixed radius. The extension agrees with the prescribed law through a radius determined below from a priori estimates independent of this extension. Add $\delta\Delta_v F_s$ on the right of (A3), leaving spatial transport unchanged.

Define an underlying periodic scalar field by the time equation of (A4), initially zero. Charge conservation gives its spatial equation exactly. In the acceleration use a smooth space-time average of the underlying field at earlier times with delay between $\delta$ and $2\delta$, extending it by zero before launch. Use a nonnegative mollifier of total mass one, of spatial radius $\delta$. The initial acceleration is zero. The field on this auxiliary torus is periodic and its mean evolves by the mean current. No independent zero-mean condition or periodic potential is imposed there. The delay permits solution on successive intervals with prescribed smooth fields, and will be removed. The notation $e_s$ refers to the actual smoothed acceleration in estimates at this level.

Here are details justifying the use of smooth solutions in this construction. At fixed regularization the prescribed-field evolution is the positive contraction on bounded functions from the reverse linear diffusion, with drift in $z$ equal to $-v_3$, drifts in $v$ equal to the negative force and the angular Itô correction $-2\nu_{s,\delta}v$, rotational noise $\sqrt{2\nu_{s,\delta}}\,\mathcal R_i$, and independent additive velocity noise $\sqrt{2\delta}$. Use the prescribed coefficients backwards from the evaluation time in the inhomogeneous formula. The rotational fields differentiate no radial coefficient. They and the magnetic rotation preserve speed. The process exists globally by local Lipschitz continuity and at-most-linear growth. Picard iteration of the mild integral equation works on bounded phase boxes with fixed compact windows, using the common loss-rate shift to preserve positivity. The preceding gain bounds give continuation on each prescribed interval. The total-number inequality can first be obtained by finite-velocity cutoffs or the tail bound below.

We spell out the regularity argument, because differentiating a path stopped at its first velocity hit would not suffice. Fix the regularization and the period. Truncate the magnetic drift by smooth radial multipliers equal to one through $n$, zero from $2n$, with derivatives of order $k$ of size $O_k(n^{-k})$. One may truncate streaming and rotation noise as well, using the square of the same noise multiplier in the corresponding angular Itô drift. Leave the additive noise unchanged. Tangency means that the truncations do not affect the radial bound. The drift and quadratic variation density of $\langle v\rangle=(1+|v|^2)^{1/2}$ are bounded independently of $n$. The exponential martingale bound therefore gives a Gaussian tail for the maximum displacement of $\langle v\rangle$ on a fixed interval. For instance for a martingale part $M$ with $\langle M\rangle_S\le K$, apply the exponential supermartingale to each sign up to its first crossing of $a$ to get $2\exp(-a^2/(2K))$ for the absolute maximum, before adding the bounded drift.

Lift the periodic position to the line and adjoin a clock with smoothly extended coefficients for backward time. After truncation, differentiability in the initial point and the variational equations follow from [Andersson et al., Theorems 1.1 and 2.1](https://arxiv.org/pdf/1611.00856#page=2), in finite dimensions with linear generator zero. Equivalently differentiate the globally smooth bounded-coefficient stochastic integral equation by difference quotients. Derivatives of positive order of the drift are bounded by $C_k(1+n)$ and those of the noise by $C_k$, since the radial angular coefficient is constant outside a fixed ball. Itô's formula for even moments of the first variation gives a bound $\exp(C(1+n)S)$, up to a fixed factor. At each higher order the forcing consists of products of lower variations, with drift and noise coefficients satisfying the same respective bounds. Young and Hölder, using higher finite moments on the lower orders, give the same type of exponential in $n$ by induction.

Consecutive truncations on the same noise and their variational processes agree before exit from speed $n$. For starting speeds in a compact set, Cauchy–Schwarz bounds differences of the derivatives of expectations on adjacent truncations by $C\exp(Cn-c(n-C')^2)$. These differences are summable locally uniformly. For a large starting speed $r$, start the telescoping sum at $n\ge2r+2$, taking the smallest such integer. A smooth compact terminal function and its derivatives contribute on this first truncation only after a displacement at least $r-C'$. This Gaussian cost also absorbs the exponential variation bound. For a forcing with Gaussian tails, split at displacement $r/2$ instead. These arguments justify differentiation of the linear propagator and give integrable Gaussian tails for its derivatives for such data.

On each fixed reaction window the source maps smooth profiles to compactly supported smooth functions. At differentiation order $k$ the highest derivatives enter linearly on bounded sets of lower orders. This follows by the chain rule, using the smooth inverse of the center-variable map in the outgoing gains. One can perform Picard iteration on short intervals in finite derivative norms on the fixed windows. The differentiated integral equation and the preceding propagator bounds give a linear integral inequality for the highest derivatives at each order, so Gronwall and induction continue the solution. Time derivatives follow from the kinetic equation. The Gaussian tail estimate for derivatives outside the window follows by applying the propagator to the initial data and the now bounded compact sources. The auxiliary linear square estimate in section 3.2 has smooth forcing with Gaussian tails at fixed regularization and admits the same localization. This justifies the integrations below without uniformity of any derivative of the smoothed magnetic step.

### 2.3. Uniform bounds independent of the regularization at fixed $P$

The charged mass is at most $C P$ and the first moment $M_1=\sum_s\int\langle v\rangle F_s$ satisfies
$$
 M_1(t)\le C_S P+C P\int_0^t\|\mathcal E(s)\|_\infty ds.
$$
Here and below $\mathcal E$ denotes the underlying field before averaging. The inequality uses the delayed force bound in integrated form. It follows by the radial moment test since $\Delta_v\langle v\rangle$ is bounded, the angular and magnetic terms vanish, and gains are supported in a fixed ball. From (A4) the oscillation of $\mathcal E$ is bounded by $C P$, while its mean is bounded by $(C/P)\int_0^t M_1(s)\,ds$. Thus $\|\mathcal E\|_\infty\le C_{P,S}$ uniformly. The argument can be applied recursively on the successive smooth time intervals.

Choose $V_0$ strictly larger than the fixed launch and gain speeds. The radial supersolution
$$
 C(t)\exp\!\left[-\frac{(r-V(t))_+^2}{4\delta(1+t)}\right],
 \qquad
 V(t)=V_0+\int_0^t\max_s\|e_s(\sigma)\|_\infty\,d\sigma
 \tag{A5}
$$
bounds each density with $C(t)=C_0+C_1t$ for fixed sufficiently large constants. Inside the radius its time derivative absorbs every gain. Outside, the heat term in the radial variable is bounded by the time derivative after using $V'\ge|e_s|$. The extra $2\delta\partial_r/r$ radial Laplacian term has the favorable sign. The profile is $C^1$ across its joining radius, so there is no singular second derivative there. Magnetic and angular terms vanish. One may use the scalar comparison principle on expanding velocity balls with a small growing radial barrier before removing it. This also justifies all preceding moment tests. Choose the extension of $\nu_s$ to agree through $V_0+C_{P,S}S+2$, enlarging $C_{P,S}$ for the fixed charge-to-mass ratios. The estimates determining this choice never used the extension. The limiting evolution will not see it.

In particular the density and current are bounded pointwise at fixed $P,S$ uniformly in $\delta$. Both first derivatives of $\mathcal E$ in (A4) and of the actual smoothed accelerations are uniformly bounded. No bound on their second derivatives is used. Multiplying the kinetic equation by $\langle v\rangle^4 F_s$ and integrating gives
$$
 \sup_t\|\langle v\rangle^2F_s(t)\|_2^2+
 \int_0^S\int\langle v\rangle^4
     \big(\nu_{s,\delta}|\mathcal R F_s|^2+
                          \delta|\nabla_v F_s|^2\big)\,dz\,dv\,dt\le C_{P,S}.
 \tag{A6}
$$
All growing polynomial moments in this estimate are bounded by (A5). Alternatively the electric weight derivative and the Laplacian of the weight are bounded by fixed multiples of the weight. Here $\mathcal R F=(\mathcal R_i F)_i$.

## 3. The planar velocity-variation estimate

Suppress the species and regularization indices while keeping $\nu=\nu_{s,\delta}$, $e=e_s$ and $h=(r^2+\delta^2)^{1/2}$. Let
$$
 L=\partial_t+v_3\partial_z+e\partial_{v_3}+\mathcal B
                  -\nu\Delta_\omega-\delta\Delta_v,\quad
 D=v\cdot\nabla_v,\quad Y=\binom{DF}{F_t},\quad p=\frac{v_3}{h^2},\quad w=h^{-1}.
$$
The objective is an $L^1(w\,dz\,dv)$ bound on $Y$. This weight is independent of position and time. At this fixed period and interval (A1) and the positive extension give $h^{-2}\le C\nu$ at all speeds. Also $|D\nu|\le C\nu$ and near zero $|\partial_v^j\nu|\le C h^{-j}\nu$ for $j=1,2$.

### 3.1. A closed derivative system

There is the exact identity
$$
 \partial_{v_3}F=p\,DF+g+b,\quad
 g=\frac{\sum_{j=1}^3 v_j(v_j\partial_{v_3}F-v_3\partial_{v_j}F)}{h^2},
 \qquad b=\frac{\delta^2}{h^2}\partial_{v_3}F .
 \tag{A7}
$$
Thus $\|\langle v\rangle^2 g\|_{L^2_{t,z,v}}\le C$ by (A6) and $|g|\le C h^{-1}|\mathcal R F|$. The remaining $b$ has uniformly bounded time-integrated $L^1(w)$ norm since
$$
 \int_{\mathbb R^3}\frac{\delta^3}{(r^2+\delta^2)^3}\,dv=C
$$
and $\sqrt\delta\,\nabla_v F$ is bounded in $L^2_{t,z,v}$. The same algebra in all three velocity coordinates gives
$$
 \int |\nabla_v F_s(t)|\,dz\,dv
 \le C\|Y_s(t)\|_{L^1(w)}+a_s(t),\qquad
 \int_0^S a_s(t)\,dt\le C_{P,S}.
 \tag{A8}
$$
Indeed the angular remainder uses (A6) and integrability of $\langle v\rangle^{-4}$, and the last remainder can use the just proved weighted bound at small speeds and the polynomially weighted estimate at large speeds.

Put
$$
 M=\begin{pmatrix}2e&0\\-e_t&0\end{pmatrix},\qquad
 J_0'=\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$
Here $J_0'$ is simply a constant matrix. Direct commutation gives
$$
 \begin{aligned}
 L Y&=(J_0'+p M)Y+S_2+S_1,\\
 S_2&=\binom{\mathcal B F+(D\nu-\nu)\Delta_\omega F
                             -3\delta\Delta_v F}{0}
          +\binom{2e}{-e_t}g,\\
 S_1&=\binom{D\mathcal Q-\mathcal Q}{\partial_t\mathcal Q}
                  +\binom{2e}{-e_t}b .
 \end{aligned}\tag{A9}
$$
For the first row, $[L,D]=-v_3\partial_z+e\partial_{v_3}+(D\nu)\Delta_\omega-2\delta\Delta_v$. Eliminate $-v_3\partial_z F$ by $LF=\mathcal Q$. This accounts for the extra $-\delta\Delta_v F$, the $F_t$ and the second copy of $e\partial_{v_3}F$. The magnetic generator commutes with velocity dilation, and it is static in the time equation. In particular (A9) contains no $\partial_z B$ even as a measure.

For the actual regularized rates there is a uniform bound
$$
 \sum_s\|S_{1,s}(t)\|_{L^1(w)}
  \le C_{P,S}\sum_s\|Y_s(t)\|_{L^1(w)}+a(t),\qquad
  \int_0^S a(t)\,dt\le C_{P,S}.
 \tag{A10}
$$
To check it, $w r\le1$ bounds the velocity derivative by the ordinary $L^1$ norm of $\nabla_v\mathcal Q$. At fixed $t,z$ this norm is bounded by a constant plus a multiple of the sum of the incident velocity-derivative $L^1$ norms on the fixed windows. For the product gains, use the smooth inverse of the center variable at fixed relative velocity and direction, differentiate the compact integral, then change variables back and integrate the absolute derivative. The Jacobian and first derivatives of the inverse are uniformly bounded. A derivative on an input is multiplied by bounded kernel factors and the bounded opposite input on a compact set. No boundary term occurs at the incident cutoffs, which extend smoothly by zero. Velocity-dependent losses and all fixed birth shapes have the same estimate by the product rule. Use (A8).

For $\partial_t\mathcal Q$, all measured moments of time derivatives on fixed windows are bounded by the corresponding weighted $L^1$ norms of $F_t$, with fixed constants. In the event gains one instead differentiates the incident product, testing its outgoing variation against $w$. The charged alpha birth speeds are bounded away from zero, and the weighted $L^1$ norm of each fixed thermal shape is bounded uniformly since $r^{-1}$ is integrable at zero. The fuel and electron loss derivatives acting on $F_t$ are bounded coefficients times $F_t$ itself. Scalar coefficient derivatives use the uniform first-derivative bounds for the safeties, schedules and smoothed minimum. A bounded speed window is fixed throughout these estimates. Finally the $b$ term was already estimated in (A7). This proves (A10).

### 3.2. The part estimated by squares

Decompose $Y=X+Z$ where $X$ solves the linear system
$$
 L X=(J_0'+pM)X+S_2,\qquad X(0)=0 .
$$
This is just a linear prescribed-coefficient equation at fixed regularization, with the smooth forcing from the given $F$. The component $Z$ takes initial value $Y(0)$ and forcing $S_1$. Polynomially weighted square testing on $X$ gives
$$
 \sup_{t\le S}\|\langle v\rangle^2 X(t)\|_2\le C_{P,S}.
 \tag{A11}
$$
For the singular zeroth-order term, $p$ is a first spherical harmonic at each radius, $\Delta_\omega p=-2p$, with $|\nabla_\omega p|\le C/h$. Integrating by parts on the sphere bounds the term by a small fraction of $\int\langle v\rangle^4\nu|\mathcal R X|^2$ plus $C\int\langle v\rangle^4 |X|^2/(h^2\nu)$, controlled as above. This uses bounded $M$ and its independence of angle. For $(D\nu-\nu)\Delta_\omega F$, integrate by parts on the sphere and use $|D\nu-\nu|\le C\nu$ and (A6). For $-3\delta\Delta_v F$ integrate by parts in velocity and use the other dissipation in (A6), including the harmless polynomial weight derivative. The term $\mathcal B F$ is controlled by (A6) since $\nu$ has a positive minimum after the fixed high-speed extension. The remaining $g$ terms and bounded coefficients are controlled by (A7) and the usual energy estimate. Gronwall proves (A11). Since $\int h^{-2}\langle v\rangle^{-4}dv\le C$, (A11) also gives a uniform $L^1(w)$ bound on $X$.

### 3.3. A convex correction for the first-power part

The uncorrected weight satisfies
$$
 (v_3\partial_z+e\partial_{v_3}+\mathcal B)w=-e p w,\qquad
 \Delta_v w=-3\delta^2 h^{-5}\le0 .
$$
Thus the singular matrix after weighting is $M-e I$. To estimate a first power we cannot simply integrate its absolute value against $w|Z|$. Define its symmetric part $A=\operatorname{sym}(M-eI)$ and
$$
 C(t,z,r)=\int_t^S e^{-2\nu(r)(s-t)} A(s,z)\,ds .
 \tag{A12}
$$
Then $C_t-2\nu C=-A$. There is no $e_{tt}$ in this identity. We have
$$
 |C|\le C_*/\nu,\qquad
 |\nabla_v^j C|\le C_*/(h^j\nu)\ (j=1,2)\quad\text{near zero},\qquad
 |\partial_z C|\le C_*\quad\text{near zero}.
 \tag{A13}
$$
The velocity estimates follow by differentiating the exponential and integrating powers of $s-t$. The spatial derivative of the term with $e$ is bounded by $\|\partial_z e\|_\infty/(2\nu)$. For the term with $e_t$ integrate by parts in $s$ **before** estimating its spatial derivative. The boundary values of $e_z$ and the integral with kernel $2\nu\exp[-2\nu(s-t)]$ cost at most $3\|e_z\|_\infty$. This avoids any estimate on an unbounded mixed derivative at the interface.

Take a smooth cutoff $\chi(r)$ equal to one near zero and zero past a fixed small radius, and put $D_0=\chi(r)p C(t,z,r)$. With the radius sufficiently small and then $\delta$ small we have $|D_0|\le1/10$ because $1/(h\nu)\le C h$ there. For $y\ne0$ put
$$
 \Phi(t,z,v,y)=w\left(|y|+\frac{y^\top D_0 y}{|y|}\right).
 \tag{A14}
$$
It extends by zero at $y=0$, is convex in $y$ and lies between $0.9w|y|$ and $1.1w|y|$. For convexity, the Hessian of the degree-one expression has zero radial direction. In directions orthogonal to $y$ its quadratic form divided by $w$ is bounded below by $(1-3|D_0|)/|y|$ times the squared direction norm. Also $|\nabla_y\Phi|\le Cw$.

Write $\mathcal L^+=\partial_t+v_3\partial_z+ e\partial_{v_3}+\mathcal B+\nu\Delta_\omega+\delta\Delta_v$. For fixed $y\ne0$ the explicit derivatives satisfy
$$
 \mathcal L^+\Phi+\nabla_y\Phi\cdot(J_0'+pM)y\le C_*w|y|.
 \tag{A15}
$$
Indeed the singular term from the uncorrected norm and the transport of $w$ is $wp\,y^\top A y/|y|$. By (A12) and $\Delta_\omega p=-2p$, $(\partial_t+\nu\Delta_\omega)D_0=-\chi p A$. This cancels that term wherever $\chi=1$. Where $\chi\ne1$, $p$ is uniformly bounded. The product of another $p$ with the correction costs $C/(h^2\nu)\le C$. The spatial term $v_3\partial_z D_0$ is bounded by (A13) since $|v_3p|\le1$. In the small ball,
$$
 |\nabla_v D_0|\le C/(h^2\nu)\le C,\qquad
 |\nabla_v^2 D_0|\le C/(h^3\nu)\le C/h.
$$
Hence the magnetic and electric derivatives are bounded, as are $\delta\Delta_v D_0$ and $\delta(\nabla_v w/w)\cdot\nabla_v D_0$, using $\delta\le h$. The term with $\delta\Delta_v w$ is nonpositive on the full positive expression. This proves (A15).

To see how (A15) acts on $Z$, take a smooth solution of its linear inhomogeneous equation and integrate the chain rule for $\Phi(t,z,v,Z(t,z,v))$. The diffusion terms give the explicit positive-sign Laplacians on $\Phi$ in (A15) and a nonpositive contribution from its Hessian in $y$:
$$
 \frac{d}{dt}\int\Phi(Z)
 \le\int\left[(\mathcal L^+\Phi)(Z)
        +\nabla_y\Phi(Z)\cdot(J_0'+pM)Z
        +\nabla_y\Phi(Z)\cdot S_1\right].
 \tag{A16}
$$
For example for each divergence-free rotation derivative $R_i$, integration by parts on $\Phi_y R_i^2 Z$ gives $-\Phi_{yy}[R_i Z,R_i Z]$ and $-(R_i^{\rm explicit}\Phi_y)R_i Z$. The latter integrates to the explicit $R_i^2\Phi$ by integrating $R_i[(R_i^{\rm explicit}\Phi)(Z)]$. The radial coefficient is constant along rotations. The same computation holds for each velocity derivative in the ordinary diffusion. This accounts for the sign in (A12) and (A15).

One rigorous regularization at $Z=0$ is to append a third component $\tau\langle v\rangle^{-6}$, $\tau>0$. Enlarge $M,J_0'$ by zero blocks and use the enlarged $A=\operatorname{sym}(M-eI)$ in (A12)–(A14). The third component satisfies its scalar $L$ equation with an additional bounded coefficient $L(\langle v\rangle^{-6})/\langle v\rangle^{-6}$, which costs $Cw|y|$. The new vector never vanishes. The differential inequalities are uniform in $\tau$, and the total initial added weighted mass is $O_P(\tau)$. All integrations may be performed first with outer velocity cutoffs, removed at fixed regularization by the finite polynomial norms of the smooth solutions. One can also integrate the Hessian inequality with the cutoff and simply discard its nonpositive term before taking limits. Letting $\tau$ decrease to zero proves (A16) in integrated form.

At time zero $\|Y(0)\|_{L^1(w)}$ is bounded uniformly. The angular and magnetic terms on the initial radial profiles vanish, the initial field is zero, the reaction and $\delta\Delta_v$ terms are bounded in this norm and $w|v_3|\le1$ controls the spatial derivative of the smoothed step by its total variation. Thus (A15)–(A16), (A10) and (A11), summed over species, give by Gronwall
$$
 \sup_{t\le S}\sum_s\|Y_s(t)\|_{L^1(w)}
     +\int_0^S\sum_s\int |\nabla_v F_s|\,dz\,dv\,dt\le C_{P,S}.
 \tag{A17}
$$
The variation is uniformly absolutely continuous in time as a family of integrated measures. More precisely for a measurable set of times $I$, the second integral restricted to $I$ is bounded by $C_{P,S}(|I|+|I|^{1/2})$. This follows from (A8), (A11), (A16) and the Cauchy–Schwarz estimates using the square integrals in (A6). Thus no time atom or singular time component is needed in the limiting velocity variation.

## 4. Passing to the planar solution and removing the periodic geometry

At fixed $P$ the fields are uniformly Lipschitz in time and position by (A4)–(A5). Thus the delayed convolution has the same uniform limit as the underlying field. The densities have subsequences continuous in time in the narrow sense, by the weak equations on bounded-velocity tests and the uniform tails. At the origin the test action of angular diffusion costs at most $C\nu_{s,\delta}(r)r\le C(1+r^{-2})$ on bounded velocity sets, integrable in three velocity dimensions. Away from zero pass by ordinary convergence of the coefficients. Magnetic smoothing converges in $L^1$ and multiplies a bounded density.

The local velocity-averaging proof in N-465, section 5, applies with one spatial direction, with the slab symbol $\tau'+v_3\xi$ and the same high-frequency estimate. Indeed localizing to annular velocity tests bounds the transport derivative in $L^2_{t,z}H^{-2}_v$ uniformly, including the vanishing $\delta\Delta_v F$ term. The near-resonance region has velocity volume $O(\eta)$ on fixed compact supports. Thus every continuous moment on the fixed reaction windows converges strongly in local $L^2$ and, for a determining family, almost everywhere along a subsequence. Testing product births reduces to continuous kernels on compact incident supports. This passes the nonlinear products and also all scalar controls. Equation (A5) forces compact velocity support in the limit through
$$
 q(t)=V_0+C_q\int_0^t\|\mathcal E(s)\|_\infty ds,\qquad
 C_q=\max_s|q_s/m_s|.
$$
The temporary high extension of $\nu_s$ therefore disappears. Equations (A3)–(A4) hold on the periodic domain, and (A6) gives angular gradients in $L^2$ on every compact speed annulus. By (A17), lower semicontinuity of variation against compact tests and the time absolute continuity there, the limiting velocity derivative is a measure of the form $dt\,D_v F_s(t)$ with integrable total variation per period. To identify slices, test against products of time functions and a countable dense set of smooth $(z,v)$ tests. This proves the periodic version of (A2).

### 4.1. A local absolute-value inequality

We record the transport estimate used both to isolate the periodic interfaces and later to prove symmetry. On compact space-time cylinders let $d$ be a bounded difference of two compact-speed solutions with a common magnetic coefficient, writing the force of the first solution on the left. Assume both have angular gradients in $L^2$ on compact annuli and the common spatial field on the left lies in $L^1_t W^{1,1}_{\rm loc}$ and is bounded. Let the remaining right side be an integrable function plus a signed measure with time-integrable variation on compact sets. In our applications the measure is the force difference times the comparison's velocity-derivative measure. In the distributional inequality for $|d|$ one can bound the right by its total variation, including at the initial endpoint with initial discrepancy $|d(0)|$. In particular after integration in velocity only the free streaming flux and this total-variation bound remain.

Here is a proof for the needed inequality. First restrict tests to a compact velocity annulus and convolve in space and velocity with a joint approximate identity radial in velocity. For the transport vector $(v,E(t,x))$ with the appropriate charge constants, the first-order commutator tends to zero in local $L^1$. Indeed for divergence-free $b$ its expression is an integral of $(b(X)-b(Y))\cdot\nabla\eta_\ell(X-Y)d(Y)$, $X=(x,v)$, up to an overall sign. The segment formula gives a uniform local bound $C\|d\|_\infty\|\nabla b\|_1$ on a slightly larger compact set. Approximate $b$ by smooth divergence-free fields by convolution. For smooth fields the term with $d(Y)$ replaced by $d(X)$ vanishes and the remaining difference tends to zero by translation continuity. This applies also in the one-direction planar equation, with streaming speed $v_3$. The magnetic term can be treated as a bounded coefficient times $\mathcal R_i d\in L^2$ on the annulus, so its convolution converges in $L^2$ and its limiting contribution to a radial velocity test cancels by the chain rule. No spatial derivative of the magnetic coefficient is required. Rotations commute with radial convolution in velocity. In the angular diffusion write the commutator as $\sum_i\mathcal R_i[(\nu\mathcal R_i d)*\eta_\ell-\nu\mathcal R_i(d*\eta_\ell)]$. The bracket tends to zero in $L^2$ on the annulus. Test against a smooth approximation to the absolute-value derivative at the convolved difference, with fixed bounded second derivative, and integrate by parts. The angular gradients are uniformly bounded in $L^2$, so these commutators vanish, while the convex angular dissipation has favorable sign. The measure source is bounded by the convolution of its total variation, since the convex approximation has derivative bounded by one.

The convolved equations are absolutely continuous in time against localized space-velocity tests, including the specified initial value. For a measure in phase with time-integrable variation this follows directly by convolution on compact sets. First remove convolution at fixed convex approximation and then take the absolute-value limit. To integrate in velocity use radial cutoffs avoiding the origin and infinity, so the magnetic and angular actions on the tests are zero. The electric derivative at a shrinking inner radius $r_0$ costs $O(r_0^2)$ by the phase box and bounded field, and the outer term is zero beyond support. The measure contribution is bounded by the full variation. This proves the claimed integrated inequality. In particular no unproved trace of a magnetic derivative is implicit in it.

### 4.2. Independence of the distant interface

Write $D(t)=\int_0^t q(s)\,ds$ in this paragraph. Up to the first meeting of the two expanding interface neighborhoods of radius $D(t)$, the solution agrees with the radial homogeneous cell evolution and has zero field in the remaining plateaus. To see this, compare on each plateau with that homogeneous evolution using §4.1. The local source difference has velocity $L^1$ norm at most a constant times the local sum of absolute discrepancies, by the compact-speed source estimate. The force source is bounded by $C|\mathcal E|$ since the homogeneous comparison is smooth in velocity. The shrinking plateau's moving endpoints have inward speed $q(t)$, so the streaming boundary contribution is nonpositive. One can use smooth cutoffs of the signed interior distance minus $D(t)$, then pass to the indicator by bounded convergence. For the field, (A4) and the zero homogeneous current bound its spatial $L^1$ norm in each remaining plateau by a constant times the earlier integrated discrepancies, since these sets shrink. The initial discrepancies vanish. Gronwall proves the assertion. At this stage constants can depend on $P$.

A separate estimate removes this dependence from the speed bound. The total charged population has nonpositive source and flux bounded by $q(t)$ times its number density. Therefore its mass on any interval of length $\ell$ at time $t$ is at most $C(\ell+2D(t))$ by the backward expanding interval test and the uniform initial number bound. This remains true if the enlarged interval covers the torus. For each point in a disturbed zone, integrate the first equation of (A4) from an adjacent undisturbed plateau where the field vanishes. The charged mass on the intervening interval is at most $C D(t)$, with a constant independent of $P$. Hence
$$
 \|\mathcal E(t)\|_\infty\le C D(t),\qquad
 q(t)\le V_0+C\int_0^t D(s)\,ds .
 \tag{A18}
$$
This bounds $q$ and $D$ uniformly up to a proposed first meeting. Choose $P$ larger than four times the resulting bound on $D(S)$ plus a fixed collar allowance. The two neighborhoods cannot meet on the prescribed interval. Taking one period segment around the desired interface and extending through the untouched plateaus by the homogeneous states now gives a whole-line solution $F,\mathcal E$. It has compactly supported field in the normal direction, zero current outside the disturbed zone and (A2), because its two extended tails are the smooth radial profiles. The estimate in (A18) is uniform in the two one-sided magnetic traces, provided their bounds are fixed. In particular it is independent of any larger speed stop used for the three-dimensional comparison. All arguments in (A18) used only the sign of the local number law, the speed-preserving magnetic and angular actions and fixed gain speeds. One can choose the outer velocity multiplier initially to include this universal bound and the prospective three-dimensional stop. In turn the temporary extension of the scattering rate can be taken beyond the preliminary, possibly larger, periodic bound in §2.3.

## 5. The translated interface problem has planar charge

Let $(f,\mathbf E)$ be any local limit about the pressure interface as in the stopped comparison in N-465, section 3, on an interval with fixed finite speed stop $Q_*$. Work first on a compact prefix strictly before the limiting stop. Use coordinates $x=(y,z)\in\mathbb R^2\times\mathbb R$ in which the interface is $\{z=0\}$. The magnetic step equals the one used in (A3). Extend the reference of §4.2 constantly in $y$, with field $\mathcal E(t,z)e_3$. It solves the full three-dimensional equations there. Put
$$
 d_s=f_s-F_s,\qquad n_d=\sum_s\int |d_s|\,dv,\qquad
 \mathbf e=\mathbf E-\mathcal E e_3,\qquad
 \delta\rho=\rho_c[f]-\rho_c[F],\quad
 \delta J=J_{\rm el}[f]-J_{\rm el}[F].
$$
Only the charged unknowns are needed. At the fixed stop, $|\delta\rho|+|\delta J|\le C n_d\le C_*$ pointwise. Both limits solve the same compact-window source law through this stop. The reference is constructed with the very same multiplier. We choose it large enough for the uniform planar bound (A18).

For clarity, the properties of the translated limits used here follow from (P9) at the fixed stop and (P9b) in N-465. On unit balls at normal distance $|z|$ from the limiting plane the local squared discrepancy from the corresponding homogeneous profile is $O((1+|z|)^{2-p_0})$, $2<p_0<3$. This uses the unit-tube volume growth in the approximating finite domains, followed by lower semicontinuity after translation. On bounded normal strips one has the phase bound. Thus, for some $0<\alpha_0<1$,
$$
 \sup_{t,a}\langle a_3\rangle^{\alpha_0}
     \int_{B(a,4)} n_d(t,x)\,dx <\infty ,
 \qquad |\mathbf e(t,y,z)|\longrightarrow 0
                    \quad (|z|\to\infty)
 \tag{A19}
$$
uniformly in $y$. Here one may take $\alpha_0=(p_0-2)/2$ by Cauchy–Schwarz on the fixed speed ball and the unaffected homogeneous reference tails. The electric decay follows from the unit-ball splitting with a smaller radius, as in N-465, section 3. The full translated fields are bounded and locally in $L^\infty_t W^{1,b}_x$ for finite $1<b<\infty$ by the bounded charge, curl-free equation and interior Poisson estimates. The delayed convolution has the same local limit. Charge continuity and Gauss pass in distributions, and both solutions have the same neutral launch.

The angular gradients needed for §4.1 are present on compact speed annuli in the translated limit. One retains the nonnegative angular square dissipation in (P9a) on every compact cylinder. The centered rotation differences divided by $\sqrt\delta$ are bounded in $L^2$ there since the jump kernel uses each of the six rotations with fixed weight. Under the changes of spatial and velocity coordinates pass to a subsequence of the orthogonal triples of jump axes. Their limits are still orthonormal, so the associated sum of squares is the spherical Laplacian. The individual finite schemes need no rotation invariance. On a compact annulus $\nu_s$ has a positive minimum and the rotation angles are $\sqrt{6\delta\nu_s(r)}$ for sufficiently small $\delta$. Testing the difference quotients and changing variables by the inverse radial rotation identifies their weak limits with the corresponding rotation derivatives times $\sqrt{6\nu_s}$. The reference in that square estimate is radial. Thus both $f_s$ and $F_s$ have the required local angular $L^2$ regularity. Local compactness for the remaining products is exactly the finite-speed annular averaging argument used in §4 and N-465.

### 5.1. The near and far electric kernels

Set $K(x)=x/(4\pi |x|^3)$, so $\nabla\cdot K=\delta_0$ and $\nabla\times K=0$. Write $K=K_0+K_1$ using a smooth radial cutoff in $K_0$ equal to one through distance one and zero from two. For almost every $t$,
$$
 \epsilon_{\rm el}\mathbf e(t)
   =K_0*\delta\rho(t)
     -\int_0^t\sum_{i=1}^3(\partial_i K_1)*\delta J_i(s)\,ds .
 \tag{A20}
$$
In fact $|\nabla K_1|\le C(1+|x|)^{-3}$. Normal decay of the uniformly local masses in (A19) makes the second convolution absolutely convergent despite the infinite tangent plane. For $0<\gamma<1$ the volume average of $\langle z'\rangle^{-\gamma}$ on any ball of radius $b\ge1$ centered at height $z$ is at most $C_\gamma(1+|z|+b)^{-\gamma}$, by one-dimensional integration in $z'$. The same estimate applies to unit-cube mass bounds by covering. Summation over dyadic distances thus gives a uniform bound on the second convolution and decay as $|z|\to\infty$. The near convolution decays as well, by first removing a small ball using bounded $\delta\rho$, then using (A19) on the rest.

To verify (A20), charge continuity and the zero initial difference give $\delta\rho(t)=-\nabla\cdot\int_0^t\delta J$. The right side of (A20) has divergence $\delta\rho(t)$ since $\nabla\cdot K_1$ is compactly supported and $\nabla\cdot(K_0+K_1)=\delta_0$. Its curl vanishes by the radial choice of the splitting. These identities can equivalently be verified against compact test functions, using absolutely convergent convolutions for the far derivatives. The difference from the left side is therefore bounded harmonic on all of $\mathbb R^3$ in each component, hence constant. The just proved decay in normal distance and (A19) make the constant zero. The near term is continuous in space at each such time by translation continuity of its compact $L^1$ kernel against bounded charge. The far term has uniformly summable spatial tails and a smooth kernel. Thus (A20) holds for continuous representatives at every spatial point for almost every time, which matters when integrating against singular measures below. This avoids conditionally convergent electrostatic integrals of the two infinite half-spaces separately.

### 5.2. A weighted local estimate with a logarithmic modulus

Choose $0<\alpha<\alpha_0$. Take one smooth nonnegative spatial cutoff $\chi_a$ translated from the origin to $a$, equal to one on $B(a,1)$ and zero outside $B(a,2)$. Write
$$
 D(t)=\sup_a \langle a_3\rangle^\alpha\int\chi_a n_d(t),\qquad
 M(t)=\operatorname*{ess\,sup}_{0<s<t}D(s).
$$
These are measurable by taking a countable dense set of centers. Fixed finite enlargements of the balls cost only constants by covering. By (A19), $M$ is bounded and $D$ with exponent $\alpha_0$ is uniformly bounded too. Use the increasing modulus $\Omega(b)=b(1+\log(C_0/b))$ on $0<b\le C_0$, $\Omega(0)=0$, with $C_0$ chosen larger than all occurring discrepancy bounds, extending the modulus by a constant above $C_0$.

At a time where the velocity derivative in (A2) is a finite measure define
$$
 \mu_t(dz)=\sum_s\int |D_v F_s(t)|(dz,dv),\qquad
 m(t)=1+\sup_c \mu_t([c-4,c+4]).
$$
The enlargement in the normal interval costs a fixed covering constant. Equation (A2) implies $m\in L^1(0,S)$. The corresponding spatial variation measure in three dimensions is $dy\,\mu_t(dz)$, so a ball of radius $r\le2$ has measure at most $C r^2 m(t)$ independently of its center. We claim
$$
 \sup_a\langle a_3\rangle^\alpha
     \int_{B(a,2)}|\mathbf e(t,x)|\,dy\,\mu_t(dz)
 \le C_S m(t)\,\Omega(M(t))
 \quad\text{for almost every }t .
 \tag{A21}
$$

For the far term of (A20), at any $s<t$ outside a null set the unit-ball masses of $|\delta J(s)|$ are bounded both by $C M(t)\langle z\rangle^{-\alpha}$ and by $C\langle z\rangle^{-\alpha_0}$. The volume-average estimate above bounds the weighted contribution at each dyadic distance $2^j$, $j\ge0$, by
$$
 C\min\{M(t),\ (1+|a_3|+2^j)^{-(\alpha_0-\alpha)}\}
$$
uniformly on $B(a,2)$. The sum is $O(\Omega(M(t)))$ by splitting where $2^{-j(\alpha_0-\alpha)}$ first falls below $M(t)$, or taking zero if $M(t)=0$. Integrate over time and then against the spatial variation measure in that ball.

For the near term put $B=\langle a_3\rangle$ and, for $M(t)>0$, take $d_0=M(t)B^{-\alpha}/C_0\le1$. On $|x-x'|\le d_0$ the pointwise kernel integral against bounded $|\delta\rho|$ is at most $C d_0$. After weighting it contributes at most $C m(t) M(t)$. On the remaining annuli between $d_0$ and two, first integrate $|K_0(x-x')|$ against $dy\,\mu_t(dz)$ in $B(a,2)$. Each annulus costs at most $C m(t)$ because its radius-squared measure cancels the inverse-square kernel. Only $x'\in B(a,4)$ occurs. The weighted remaining bound is at most
$$
 C m(t)\min(M(t),C B^{-(\alpha_0-\alpha)})
      \big(1+\log(C_0/M(t))+\alpha\log B\big).
$$
This is bounded by $C m(t)\Omega(M(t))$. For the last logarithm split at $B^{\alpha_0-\alpha}=C/M(t)$ and use boundedness of $s e^{-s}$ on $s\ge0$. The case $M(t)=0$ holds by the zero local discrepancies. We used $D(t)\le M(t)$ at almost every time, which follows from the one-sided essential supremum and Lebesgue differentiation. This proves (A21).

### 5.3. The comparison closes

Subtract the kinetic equations with the actual force of $f$ on the left. The sole transport-source difference on the right is the product of $-(q_s/m_s)\mathbf e$ with $D_v F_s$. The field has a spatially continuous representative locally by the stated elliptic estimates, so this measure product is unambiguous. The source difference in velocity $L^1$ is bounded at each point by $C n_d$, using compact support and the local activated law. The common angular and magnetic terms stay on the left. Apply §4.1 with $\chi_a$ and multiply by $\langle a_3\rangle^\alpha$. The streaming cutoff term is bounded by $C D(t)$ using the fixed speed bound. By (A21) and the zero initial discrepancy,
$$
 M(t)\le C_S\int_0^t m(s)\,\Omega(M(s))\,ds .
 \tag{A22}
$$
For complete endpoint precision first use the same countable set of centers in the integrated inequality at almost every time, take the supremum and then the earlier essential supremum. Since the right side is increasing this gives (A22). Now $\int_{0+} db/\Omega(b)=\infty$, so Osgood's inequality forces $M=0$. Narrow continuity identifies the kinetic solutions on every time slice. The fields also agree everywhere by their continuous representatives. Hence every attained translated interface limit has planar charge and normal field, with the uniform bound (A18).

## 6. Continuation in the actual scaled vessels

We give the final stop argument to make explicit which constants must be independent of the stop. By (A18) there is a constant $C_{\rm plane}(S)$ bounding the normal comparison field on the entire prescribed interval for every allowed pair of one-sided traces and launch states. This bound depends on the initial numbers, the fixed gain speeds, charges, masses, permittivity and duration. It is independent of $Q_*$, the periodic extension, the outer velocity window and the possibly much larger variation estimates used only for uniqueness. Fix
$$
 Q_* > V_0+C_q S C_{\rm plane}(S)+1
$$
also larger than the uniform planar speed bound, and take the smooth outer multiplier of N-465, section 2, equal to one through this ball. In the actual full-Poisson approximations of §3 there, stop on reaching the envelope $Q_*$.

Suppose there are failing sequences $L\to\infty$ with regularizations tending to zero. The magnetic regularizations can be taken as convolutions at physical radii tending to zero so their translated limits retain the stipulated steps. On any fixed translated compact set compare the mollified field with the mollified limiting step by local $L^1$ contraction on a slightly larger compact set. Mollification of the step itself tends to it in local $L^1$. The stopped comparison (P9) at this fixed $Q_*$ gives uniform local discrepancy and field energy bounds, including decay in distance from the interface tubes by the area-growth estimate. The phase box, the fixed speed bound and the local field splitting then give a uniform stopped supremum $C(S,Q_*)$. More explicitly, in a ball of radius $a\le1$ the pointwise field bound is $C(a^{-3/2}\|E\|_{2,\mathrm{local}}+a\|\rho_c\|_\infty)$. The local field norm tends uniformly to zero as distance from all interfaces tends to infinity by (P9). First choosing small $a$ and then large distance shows that every maximum bounded away from zero is attained within bounded distance of some interface, uniformly on the stopped interval. The same applies to the smoothed delayed force. The buffer makes the wall inactive before the stop.

Extract stopped times converging to $t_*\in[0,S]$ and envelopes converging uniformly after freezing at their stops, by the preceding uniform supremum. For a fixed $t<t_*$, any subsequence with a positive limiting supremum of the force at $t$ has nearly maximizing points a bounded distance from the interfaces. Translate to nearest interface points, rotate the normals and take a subsequence. The field is precompact on each fixed interior space-time cylinder strictly before $t_*$ by local elliptic estimates and the local $L^2$ time modulus following from (P5) and the weighted projection estimate. In detail the bounded charge and local field norms give local $W^{1,b}$ bounds on the field for every finite $b$, by subtracting a local Newtonian potential. The weighted projection bound controls $\partial_t E$ in local $L^2$ using the current of the discrepancy from the radial comparison. Spatial compactness and interpolation with this time modulus give uniform convergence on compact sets. The delay and smoothing have the same limit. Narrow compactness of the phase densities, the angular argument following (A19) and annular velocity averaging pass the entire local reaction equations and the common initial launch. The resulting solution obeys exactly the hypotheses of §5 on every compact prefix. In particular the limit field is bounded by $C_{\rm plane}(S)$.

This proves for each fixed $t<t_*$ the scalar bound
$$
 \limsup_{L\to\infty}\|\widetilde E_L(t)\|_\infty
        \le C_{\rm plane}(S)
$$
along the failing sequence, with a subsequence depending on $t$ permitted in the preceding proof. Reverse Fatou under the common stopped supremum gives the same integrated bound on $[0,t]$. Let $t\uparrow t_*$ using uniform Lipschitz continuity of the envelopes. Their common stop value would satisfy
$$
 Q_*\le V_0+C_q S C_{\rm plane}(S),
$$
a contradiction, including a stop converging to the terminal time. A stop tending to zero contradicts the same Lipschitz bound and $Q_*>V_0$. Thus for every sufficiently large $L$ one can pass all regularizations to zero with this common cap. Otherwise one could choose arbitrarily large failing sizes and successively smaller parameters to form the rejected sequence.

The fixed-size passage, zero wall trace, buffered core comparison, removal of the auxiliary multiplier, selected first-exit bounds and exact energy ledger of N-465, sections 3–5, now apply. The compact accepted channel, two-body products, local heat controller and required physical sinks are unchanged. The proof has used no limiting weak uniqueness assertion for arbitrary three-dimensional data. It establishes comparison with a bounded planar reference at the attained interface limits. Its low-speed restriction (A1), the assumed planar blow-ups of the magnetic geometry and the fixed physical duration are substantive. In particular there is no conclusion here about a high-energy support bound uniform as $S$ itself tends to infinity, or about magnetic geometries with genuinely nonplanar microscopic oscillations along the interfaces.


## 7. Consequences at the original two pressure levels

For the two populated cells with respective $N=1,0.9$ and $9.75\le S\le10$, consider a closed subset of the reference core at positive distance from its boundary. The estimate in N-465, part B, on its dilation holds at every time, with any exponent $(2-p)/2$, $2<p<3$, for the essential phase error. The common speed bound makes the moment error at most a fixed multiple. For species number above a fixed lower bound, subtracting $|j_s|^2/\rho_s$ for the centered pressure and forming temperatures are continuous operations on this bounded set of moments. Thus on this core both fuel temperatures exceed 11 keV and the electron temperature exceeds 10 keV for all sufficiently large $L$, with fuel and electron densities exceeding $0.43 n_*$ and $0.86n_*$ respectively. On buffered subsets of the shell the corresponding lower density bounds can be multiplied by $0.9$. These are essential bounds in space, including for each prescribed time slice obtained by narrow continuity. There is no floor at the interface with the vacuum.

The normalized work of each species also tends to zero on the fixed pulse. Indeed (P2) in its stepped form bounds the field and the individual vector currents in $L^\infty_tL^2_x$ by $C_S L$, using the speed cap and zero reference currents. Hence the integral of $|E||j_s|$ divided by $L^3$ is $O_S(L^{-1})$. With absolute speed inside the velocity integral use bounded phase density and the speed cap to obtain $O_S(L^{-1/2})$ instead. No signed cancellation between species enters. The first-exit heat of each selected subregion is $O_S(L^2)$ by finite travel, before dividing by volume.

As in N-465, the whole-vessel ratios to absorbed input exceed 13 and 2.3 for all sufficiently large $L$. These refer to a classical controlled model with a prescribed acceptance law, cooling and ash extraction. They assume neither prompt neutron collection nor conversion into electrical energy. The speed cap may be very large. No nonrelativistic speed margin for every accelerated particle, numerical design size, magnetic advantage over zero field, or removal of the external thermal loads follows from the argument.
