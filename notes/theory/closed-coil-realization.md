# Two winding surfaces suffice for modular coil approximation

## Metadata

| Field | Value |
|---|---|
| ID | `N-closed-coil-realization` |
| Title | Two winding surfaces suffice for modular coil approximation |
| Kind | proof and counterexamples |
| Addresses | G-5, G-1, Q-2 (approximation input only) |
| Depends on | Classical harmonic analysis and elliptic PDE results named below |
| Dependency requirement | Informal mathematics throughout. No unverified PlasmaLean premise used. |
| Produces | Regular meridional sheets, exponential filament estimates, spacing, period and finite-time transfer |
| Difficulty | Research. Costs of analytic extension and cancellation remain geometry-dependent. |
| Status | proof-ready, informal |
| Lean evidence | none for these results |
| Audit evidence | not audited |
| Last updated | 2026-12-21 |

## Purpose and scope

Can one approximate a vacuum field by disjoint, unknotted modular coils even if its usual winding current has critical points? Yes, in the following idealized sense. Take a solid torus $\Omega$ in Euclidean space, with real analytic embedded boundary $S$ and analytic coordinates $(u,v)\in(\mathbb R/\mathbb Z)^2$, $v$ meridional and $u$ longitudinal. Fix a compact observation region $K\subset\Omega$ at positive clearance. Take any vacuum field $B$ on a neighbourhood of $\overline\Omega$ (zero divergence and curl). Use SI units, positive permeability $\mu_0$, and signed filament currents.

**Conclusion.** There are two fixed, arbitrarily close but distinct winding tori, $S$ and an outward parallel copy, and two fixed analytic families of meridians on them. Taking $N$ uniformly spaced labels on each produces $2N$ disjoint closed filaments whose field converges exponentially in $N$ on $K$ in every fixed $C^k$ norm. Circulation around every closed curve in $\Omega$ is exact for every $N$. Length and curvature per coil and the sum of absolute currents stay bounded independently of $N$. The minimum centreline separation is bounded below by a positive constant times $1/N$. All these statements allow reverse currents. They impose no lower wire thickness, no common current supply across the two layers and no bound on forces.

The essential step is to add a pair of sheets generating **zero field throughout the inner torus**, making both resulting current potentials strictly monotone along the longitude. This sidesteps saddles and closed islands without cutting or reconnecting any current contours.

## I. Construct the sheets

Use outward unit normals $n$. Write $H=B/\mu_0$ and identify vector fields with one-forms by the Euclidean metric. Across a surface with continuous normal component, the surface current and its potential differential are

$$
j=n\times (H_{\rm out}-H_{\rm in}),\qquad
\alpha=(H_{\rm out}-H_{\rm in})^\flat|_{TS}.
$$

Tangential pullbacks of vacuum fields are closed. For a piecewise vacuum field decaying at infinity these sheets reproduce the field. Indeed the distributional divergence vanishes and the curl is the indicated current measure by integration by parts. The free-space Biot–Savart field has the same distributional equations (apply the Newtonian fundamental solution to the divergence-free current and take curl). The difference is distributionally harmonic on all of space and decays, hence is zero. This argument fixes the sign even on the inner interface.

First continue the prescribed interior $H$ by an exterior gradient $\nabla p$, harmonic and decaying, with $\partial_n p=n\cdot H$ on $S$. Here and below the derivative uses the normal pointing **out of the solid torus**. Call the resulting differential on $S$ $\alpha_0$. Its meridian period is zero by Stokes in the solid torus. Its longitude period is $-P$, where $P=\oint_{\rm longitude}H\cdot dl$.

We use the classical exterior Neumann solution operator on the **fixed** smooth surface $S$. For clarity, one obtains it on the exterior energy space (completion of smooth functions of compact support up to the boundary in the gradient norm) from the weak right side $-\int_S g\varphi$. The trace is bounded in that norm. On a large enclosing sphere this follows by integrating the radial derivative to infinity and using $\int_R^\infty r^{-2}dr=1/R$, then the bounded annulus between $S$ and the sphere gives the trace at $S$ by Poincaré with the outer boundary term. Riesz representation gives the unique energy solution. The same radial estimate on large spheres and interior mean-value estimates give decay. Local Neumann boundary regularity bounds the $C^1$ trace of the solution by a fixed multiple of the $C^{1,\gamma}$ norm of $g$, $0<\gamma<1$, using the preceding local energy bound. Analytic boundary regularity gives an analytic trace for analytic data. These standard elliptic results are mathematical inputs, not formalized dependencies. All normal data here also have zero total flux.

**A silent pair.** Let $X_s=X+s n$ parametrize $S_s$ in a tubular neighbourhood. For each small positive $h$ solve locally across $S_h$

$$
\Delta q_h=0,\qquad q_h(X_h(u,v))=u,\qquad
\partial_n q_h(X_h(u,v))=0 .
$$

Use local real lifts of $u$. Cauchy–Kovalevskaya applies in $(u,v,s-h)$ with $h$ an additional free variable. The coefficient of the second normal derivative is nonzero and coefficients are analytic also at $h=0$. Uniqueness patches gradients since the lifts differ by constants. Compactness gives a common collar for all sufficiently small $h$, containing $0\le s\le h$. Thus $D_h=\nabla q_h$ is single-valued there. Its tangential periods on each slice are $(1,0)$ by homotopy. Its normal component on $S$ is $O(h)$ in $C^{1,\gamma}$ by joint analyticity and zero data at $h=0$.

Solve the fixed exterior problem for $r_h$ with $\partial_n r_h=-n\cdot D_h$ on $S$. Its boundary gradient is $O(h)$. Use the auxiliary field

| Region | Auxiliary field |
|---|---|
| Inside $S$ | $0$ |
| Between $S$ and $S_h$ | $D_h+\nabla r_h$ |
| Outside $S_h$ | $\nabla r_h$ |

Normal components match at both boundaries. The jumps are $\beta_h=(D_h+\nabla r_h)^\flat|_{TS}$ and $-du$ on $S_h$. The first has periods $(1,0)$, and converges uniformly in coordinates to $du$. Fix $h$ small enough that $\beta_h(\partial_u)\ge 1/2$. This choice is independent of the target field. The auxiliary field is normalized to unit period, with its amplitude in amperes supplied next.

Choose $M>2\|\alpha_0(\partial_u)\|_\infty$ positive. Adding $M$ times this pair gives

$$
\alpha_1=\alpha_0+M\beta_h,\quad A_1=M-P>0,
\qquad \alpha_2=-M\,du,\quad A_2=-M .
$$

Here $A_i$ are longitude periods. Both $\alpha_i/A_i$ have periods $(1,0)$ and are positive on $\partial_u$. Integrate to obtain circle-valued coordinates $t_i=u+f_i(u,v)$ with periodic analytic $f_i$. The maps $(u,v)\mapsto(t_i,v)$ are analytic diffeomorphisms by strict monotonicity and degree one. Denote the resulting surface embeddings by $Y_i(t,v)$, choosing meridian orientation so $Y_{i,t}\times Y_{i,v}$ points outward. Each constant-$t$ curve is a meridian by isotopy via $u+\lambda f_i$, $0\le\lambda\le1$. It therefore bounds an embedded disk in its solid torus. In these coordinates $j_i\,dS=A_i Y_{i,v}\,dt\,dv$ by the dual basis formula. The field inside is exactly $B$ by construction.

**Why allow two layers?** For a nonzero constant vacuum target, the circulation $P$ is zero. Any single smooth sheet realizing it with zero meridian period of its potential differential must have zero longitude period as well, taking a preferred longitude null-homologous in the exterior. Indeed the exterior field is curl free there, and a shift of longitude by a meridian leaves the jump period unchanged. The differential is then exact and has a zero by compactness. Thus one cannot always demand one regular meridional foliation with a nonvanishing current. This does not preclude other one-layer discrete approximations.

## II. Discretization with explicit constants

Put a wire of signed current $A_i/N$ at each $t=(j+\theta_i)/N$ for $0\le j<N$ with arbitrary fixed offsets $\theta_i$. For any oriented closed test curve in $\Omega$, the circulation of a unit wire field is $\mu_0$ times its linking number, constant in $t$ by isotopy off that curve. Hence the quadrature integrates circulation exactly. The error is an exact gradient on $\Omega$.

Let $d>0$ lower bound the distances from $K$ to both layers. Use Euclidean vector norms, componentwise multi-index derivatives and the bilinear complex extension of the dot product in the denominator. Put $\rho=d/(16\sqrt3)$. On each layer pick a strip $|\Im t|\le\sigma_i$ where $Y_i$ extends analytically, with $|Y_i(t,v)-Y_i(\Re t,v)|\le d/16$ and $|\partial_vY_i(t,v)|\le V_i$ for real $v$. Compact analyticity supplies such strips. Then for $|\nu|=k$,

$$
\|\partial^\nu(B_N-B)\|_{K,\infty}
\le \nu!\rho^{-k}\frac{\mu_0}{4\pi}
\sum_{i=1}^2 \frac{8|A_i|V_i}{d^2(e^{2\pi\sigma_i N}-1)} .
$$

Indeed with a complex observation polydisk of radius $\rho$ about $x\in K$, the displacement $z$ from wire to observation point differs from a real vector of length $r\ge d$ by at most $r/8$. Thus $\Re(z\cdot z)\ge r^2/2$, $|z|\le9r/8$, and $|z/(z\cdot z)^{3/2}|\le4/d^2$. A unit-current line integral without prefactors has strip norm at most $4V_i/d^2$. Shifting contours gives Fourier coefficient decay by $e^{-2\pi\sigma_i |n|}$. Uniform averaging retains only multiples of $N$, whose nonzero absolute sum gives the displayed geometric series. Cauchy's polydisk inequality supplies the derivative factor. This also bounds the complex field error itself on the polydisks by the order-zero bound.

With common strip $\sigma=\min_i\sigma_i$, taking $N\ge\log(1+C/\epsilon)/(2\pi\sigma)$ suffices when $C$ is the sum of numerators including derivative factors for the desired bound. Take the maximum over derivatives through order $k$. This count pertains to one fixed target extending to the winding surface.

**Geometry.** For each embedding use the minimum chord ratio $b_i=\inf |Y_i(w)-Y_i(w')|/\operatorname{dist}_{\mathbb T^2}(w,w')$ over distinct pairs, with unit-period flat metric. This is positive by compactness away from the diagonal and the uniform minimum singular value near it. Distinct coils have separation at least $\min(h,b_1/N,b_2/N)$ within the tubular radius. Coil length is at most $V_i$ and curvature at most $\|\partial_{vv}Y_i\|_\infty/b_i^2$. The sum of absolute ampere-metres is bounded by $\sum_i |A_i|V_i$. For a current limit $I_*$ and required intercoil clearance $s_*$, this sufficient test additionally requires

$$
N\ge\max_i|A_i|/I_*,\quad h\ge s_*,\qquad
N\le\min_i b_i/s_* .
$$

Failure of this test is inconclusive. Indefinite refinement at fixed positive separation is impossible on fixed surfaces by compactness. Finite-thickness conductors also require a self-clearance test. For manufacturing perturbations compare the separate real-kernel estimate [filamentField_perturbation](../../PlasmaLean/Theory/Fields/CoilPerturbation.lean) with its hypotheses on position, tangent and clearance.

## III. Explicit version for a polynomial plus toroidal field

Let the inner circular torus have major radius $R$, minor radius $a$, $0<a<R$. Write $u=\phi/(2\pi)$ in cylindrical coordinates $(r,\phi,z)$. Take

$$
B=c\nabla\phi+\nabla Q,\qquad \Delta Q=0
$$

for a real harmonic polynomial $Q$. Every such torus excludes the axis. Any $0<h<R-a$ works because $D=\nabla u$ is tangent to both surfaces and the auxiliary correction vanishes. Now $\beta=du$ exactly. Set $F=Q/\mu_0$, $P=2\pi c/\mu_0$. The inner label is $t=u+(p-F)/(M-P)$ up to a constant and the outer label is $u$. The Neumann solution $p$ has only the finitely many azimuthal Fourier modes of $F$ by rotational invariance and uniqueness.

Here are bounds avoiding analytic continuation of an unknown Neumann solution in the meridional variable. Write modes as $F_m(r,z)e^{im\phi}$ and similarly for $p$. For any $0<L<R-a$ define $G_m=\sup_S|\partial_n F_m|$. For $m\ne0$ put

$$
D_m=\|F_m\|_{\infty,S}
 +G_m\left[\frac L2+
\frac{(R+a+L)^2}{m^2}
\left(\frac1L+\frac1{R-a-L}\right)\right].
$$

Then $\|p_m-F_m\|_{\infty,S}\le D_m$. To check, set $s=\sqrt{(r-R)^2+z^2}-a$ in the exterior. Use the positive comparison function
$w=(L-s)_+^2/(2L)+C_m$ with $C_m$ the second term inside the brackets. For the mode operator $\mathcal L_m=\partial_{rr}+r^{-1}\partial_r+\partial_{zz}-m^2/r^2$ one has $\mathcal L_m w\le0$. In the collar, the radial second derivative in $s$ equals $1/L$, the planar curvature contribution $w'/(s+a)$ is nonpositive, and $r^{-1}\partial_r w\le1/(R-a-L)$. The constant term absorbs their sum. Outside the collar the inequality is immediate, with matching first derivatives at the seam. The exterior-domain outward derivative of $w$ equals 1 on $S$. Apply comparison to every real phase projection of $p_m$ against $G_m w$ using the Neumann inequality. At the axis and infinity the mode vanishes. Equivalently integrate the positive part of the difference against the divergence form with weight $r$ (increase $G_m$ slightly first), which forces it to vanish. This proves the bound.

Choose $A=M-P>0$ and $M>0$ so that for some $\sigma>0$

$$
q=\frac{2\pi}{A}\sum_{m\ne0}|m|D_m e^{2\pi |m|\sigma}<1 .
$$

This guarantees strict monotonicity, replacing the earlier sufficient condition on $M$. It also gives $|\partial_u t-1|\le q$ for $|\Im u|\le\sigma$. A single explicit choice of strip for the next estimate satisfies
$2\pi\sigma(R+a+h)e^{2\pi\sigma}\le d/16$. The outer layer uses $q=0$. Spacing on the outer layer follows directly from circle chords. For the inner layer the meridian slope still involves the trace derivative of $p$.

**An alternative exponential estimate requiring no meridian derivative of $p$.** On either layer write $X=X(u,v)$ in the original round coordinates of minor radius $a_i=a$ or $a+h$. Set
$U_i=2\pi(R+a_i)e^{2\pi\sigma}$ and $W_i=2\pi a_i e^{2\pi\sigma}$, bounding $|X_u|$ and $|X_v|$ on the strip (the complex rotation has operator norm at most $e^{2\pi\sigma}$). For each $n\ne0$ the Fourier coefficient of the unit line integral before the factor $\mu_0/(4\pi)$ equals

$$
\int_{\mathbb T^2} e^{-2\pi i n t}\,dt\wedge\omega
=\frac1{2\pi i n}\int_{\mathbb T^2} e^{-2\pi i n t}\,d\omega,\qquad
\omega=dX\times \frac{x-X}{((x-X)\cdot(x-X))^{3/2}} .
$$

This is integration by parts on a closed torus. It removes *both* derivatives of the label. Shift $u$ by $-i\,\mathrm{sign}(n)\sigma$ at each real $v$. Since $\Re\partial_u t\ge1-q_i$, the exponential is at most $e^{-2\pi |n|(1-q_i)\sigma}$ in magnitude. The displacement bound above holds by the choice of strip. The kernel derivative norm is at most $(2^{3/2}+3(9/8)^2 2^{5/2})/d^3<25/d^3$. Mixed second derivatives cancel in $d\omega$, leaving a norm at most $50U_iW_i/d^3$. Summing the surviving modes gives the alternative bound

$$
\|\partial^\nu(B_N-B)\|_{K,\infty}
\le \nu!\rho^{-k}\frac{\mu_0}{4\pi}
\sum_i\frac{50 |A_i|U_iW_i}
{\pi N d^3(e^{2\pi(1-q_i)\sigma N}-1)} .
$$

Thus the **field error for ideal exact contours** can be budgeted using polynomial data and geometry alone. Actual contours still require evaluating $p$. For $Q$ constant one should dispense with the pair and directly use the single $-P\,du$ sheet. Large $M$ needlessly amplifies current, cancellation and sensitivity in this case.

## IV. Extension, obstruction and transfer

**If the target exists only locally.** Let $K$ itself be a smooth closed solid torus, and suppose the target is vacuum on a neighbourhood of $K$. Let $w$ be the integer induced by inclusion on $H_1(K)\to H_1(\Omega)$ in core generators. For $w\ne0$, subtract a vacuum field on a neighbourhood of $\overline\Omega$ matching the core period. One such field is a rescaled unit meridian wire on an outward parallel surface, by linking number $w$. For $w=0$, a nonzero core period is impossible to approximate by fields vacuum throughout $\Omega$ since their integrals vanish identically there on that core. Zero period needs no subtraction.

The remaining closed form has a single-valued harmonic potential on a slightly enlarged solid torus $K'$ by the period test. Approximate that potential uniformly on $K'$ (chosen closed within its domain) by harmonic polynomials. Here is the duality argument. A finite signed measure on $K'$ annihilating harmonic polynomials has Newtonian potential zero far away by the convergent multipole expansion, then everywhere off $K'$ by connectedness and unique continuation. Pair its distributional Laplacian with the desired harmonic function times a cutoff equal to one near $K'$ to see the measure annihilates this function too. Hahn–Banach and Riesz representation give the approximation. Interior harmonic estimates transfer it to derivatives through order $k+1$ on $K$. Restore the period field and apply I–II. This proves density with exact period matching whenever the period test permits it. No uniform rate or current budget follows for this first approximation step.

**Current cost obstruction.** For wires at clearance $d$ with total absolute ampere-metres $W$, Cauchy's estimate above gives
$\|\partial^\nu B_{\rm wires}\|_K\le\nu!\rho^{-k}\mu_0 W/(\pi d^2)$.
A target derivative exceeding this by more than tolerance excludes that budget. More qualitatively, uniformly bounded $W$ on fixed exterior surfaces gives subsequential smooth convergence on compact subsets of $\Omega$ by kernel bounds and diagonal extraction. A target on a region with interior that cannot continue harmonically to $\Omega$ therefore requires unbounded $W$ for arbitrarily accurate approximation even in $C^0$. A point dipole in $\Omega\setminus K$ supplies an exact example by unique continuation. This distinguishes exponential discretization of a fixed sheet pair from the ill-conditioned extension problem.

**Finite horizon.** Let $\delta$ be a certified uniform field error on a compact tube. For any model ODE with perturbed vector field differing by at most $\eta$ there and target Lipschitz constant $L_0$, trajectories from the same point differ by at most $\eta(e^{L_0 T}-1)/L_0$ up to time $T$ (use $\eta T$ at zero). This follows by integrating the differential inequality for the distance, up to first exit. If the target remains farther than this bound from the tube boundary, continuation closes the estimate. For arclength field lines with $|B|\ge b>\delta$, take $\eta=2\delta/b$ by normalizing the two fields. For the nonrelativistic Lorentz equation in a fixed electric field use a velocity cap $V$ on the phase tube and $\eta=|q_{\rm particle}|V\delta/m_{\rm particle}$ in compatible scaled phase coordinates (divide by the velocity unit when velocities are scaled and keep time in seconds). For a supplied guiding-centre law Lipschitz in field jets, use the corresponding weighted sum of derivative errors, verifying denominators stay separated from zero. These are conditional orbit bounds, not transport laws.

**Closed axis and linearized transform.** If a target field has a periodic line with transverse return map $F$ and $1\notin\operatorname{spec}(DF)$ at its fixed point, then the approximants eventually have nearby periodic lines. Indeed a compact flow tube and transversality give convergence in $C^1$ of return maps by continuous dependence of the flow and variational equation, followed by the implicit return-time equation. With $D=DF-I$ at the point, the maps $x\mapsto x-D^{-1}(F_N(x)-x)$ are contractions on a sufficiently small fixed closed ball for large $N$ (derivative norm below $1/2$, centre displacement less than half the radius). Their fixed points converge. At each new fixed point the determinant of $DF_N$ is one by conservation of transverse magnetic flux. Thus if the original trace lies strictly between $-2$ and $2$, so do the approximating traces eventually, and the unsigned eigenangle $\arccos(\operatorname{tr}(DF_N)/2)$ converges. This preserves an elliptic linearized rotation away from resonance at angles zero and $\pi$. It does not certify an invariant annulus or nonlinear stability.

## Sources, evidence and next dependencies

- [Gerner, arXiv:2604.20713, §§2.3–2.4, Theorems 2.5 and 2.7](https://arxiv.org/pdf/2604.20713) treats exact surface reconstruction with a compatible extension and the single-surface kernel. [Gerner, arXiv:2311.03108, abstract and introduction](https://arxiv.org/abs/2311.03108) treats density for surface currents. Our proof uses explicit period bookkeeping for the nested solid tori.
- [Landreman, REGCOIL, equation (3)](https://arxiv.org/pdf/1609.04378) uses secular plus periodic current potentials. [Gerner, Nicolopoulos-Salle and Pereira Botelho, abstract](https://arxiv.org/abs/2603.04085) discusses centres, saddles and regular poloidal current lines. [Enciso and Peralta-Salas, §3, Lemma 3.2](https://arxiv.org/pdf/1602.03142) treats weak approximation by periodic wires. These comparisons motivate separating regularization of the foliation from quadrature. No priority claim is made.
- Sections I–IV are informal proofs using the named classical results. No code, numerical fit, or compiled Lean theorem certifies them. The next tractable formalization is the geometric-series error budget and its inversion given coefficient bounds. The PDE, complex extension and topology steps require independent treatment. For a concrete candidate, validate the Neumann trace and its contour errors, measure spacing and manufacturing tolerances, and compare the surviving complex margin with a specific return-map or KAM test. Q-2 for the previously chosen coils remains open.
