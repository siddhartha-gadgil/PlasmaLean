# A circular vacuum axis with magnetic twist and a trapped-particle island

| Field | Value |
|---|---|
| ID | N-circular-island |
| Kind | Construction and conditional mathematical proof |
| Addresses | G-1, G-10, Q-39, Q-41 |
| Depends on | [Fast rotation](fast-rotation-action.md), [bounce map](bounce-map-log.md), [coil realization](closed-coil-realization.md) and classical invariant-curve theory |
| Dependency requirement | Informal arguments throughout, static collisionless guiding-centre law, no electric field |
| Produces | A common vacuum target for two different return maps and a way to tune both twists |
| Difficulty | Research. Sizes of islands, energy bands, current and thresholds remain ineffective. |
| Status | Informal argument for review, no device certificate |
| Lean evidence | [N-circular-formal](circular-formalization.md) verifies the field, linearization and response selection. Nonlinear identification remains open. |
| Audit evidence | No independent formal audit of the construction |
| Last updated | 21 December 2026 |

## 1. Target and quantifiers

Here is a proposed existence argument in dimensionless units. Choose any nonempty open subinterval of turning angles in $(0,\pi)$ for the axial well $b(\phi)=\beta-\cos\phi$, $\beta>1$. We construct a vacuum field, then sufficiently accurate **fixed finite** signed filament approximations, with the following local properties.

* The field-line map has a nonresonant elliptic axis (nonresonance through order four suffices) with twist, and nested invariant tori of nonzero transform nearby.
* For a smaller open band of ratios $y=E/\mu$ in the requested window and magnetic moments near a fixed positive value, the static guiding-centre bounce map traps a disk of initial labels of positive area for all sufficiently small positive drift parameters. The disk can be chosen with a size independent of that parameter. The argument uses a surrounding invariant circle. A finite-time conclusion without the second twist calculation is given in the bounce note.
* Both features hold in the same field. The trapped region can be placed inside a chosen small surrounding magnetic torus. The two kinds of invariant curves belong to different maps.

All thresholds here are existential. In particular the paper argument supplies no useful lower bound on thermal population, no fixed engineering aspect ratio or current cap, no collisional transport calculation, no equilibrium at finite pressure and no net power estimate. Even the island size can shrink drastically as the target window changes. The construction does not require a flux foliation, exact omnigeneity or exact quasisymmetry.

## 2. From transverse jets to an actual vacuum

Use cylindrical coordinates $(R,\phi,z)$, $x=R-1$, $u=(x,z)$, $J(x,z)=(-z,x)$ and $U(t)=\exp(tJ)$. Take $\Phi=\beta\phi+Q$ with $Q$ a real harmonic polynomial in Cartesian coordinates. Its gradient is single valued off the vertical axis. At $u=0$ prescribe
$$
Q=-\sin\phi,\quad Q_x=Q_z=0,\qquad
D^2_u Q=-b'I/2+b\,U(n\phi)D U(-n\phi)
$$
where $D$ is symmetric traceless with eigenvalues $\pm a$, $0<a<n$, $n$ a positive integer. The required trace is $-b'$ by the cylindrical Laplacian. The axis is a field line with strength $b$.

To realize the data, prescribe the value and first normal derivative on the plane $z=0$ by polynomials $f,g$ in Cartesian $X,Y$. Their finite radial Taylor coefficients at $R=1$ may be *arbitrary trigonometric polynomials*. For mode $m\ge0$ multiply $(X+iY)^m$ by a polynomial in $R^2-1$. Its radial Taylor system is triangular with diagonal $2^j$ at degree $j$. Use conjugates for negative modes. Then take the finite sum
$$
Q=\sum_{j\ge0}(-\Delta_{XY})^j
\left(f\,z^{2j}/(2j)!+g\,z^{2j+1}/(2j+1)!\right).
$$
For the Hessian prescribe $f,f_x,f_{xx},g,g_x$ on the circle. More generally, to add a homogeneous transverse harmonic term $H_d(\phi,u)$ without changing lower orders prescribe its Cauchy data through those orders. The Laplace recursion fixes all other coefficients at degree $d$ by the two-dimensional transverse Laplacian because the lower orders of the *addition* vanish. This works successively for $d=3,4,5$. Terms generated at higher orders are retained in the baseline for the next step. No convergence of a formal near-axis expansion is needed.

## 3. Linear motion and the first obstruction

Field lines obey $u'=R^2\nabla_u\Phi/\Phi_\phi$ where prime denotes toroidal angle. Write $L(t)$ for the linearized map from the section $\phi=0$ to $\phi=t$. In coordinates $w=\sqrt b\,U(-n\phi)u$ the linear equation becomes
$$
w'=(D-nJ)w,\qquad \omega=\sqrt{n^2-a^2}.
$$
The transverse flux density on sections is $\Phi_\phi/R$ in absolute value. Thus $w$ has unit flux density at the origin. The linear map after a turn has eigenvalues $\exp(\pm2\pi i\omega)$, and the geometric lift has rotation $n-\omega$ (the constant elliptic part winds clockwise). Choose $\omega$ irrational as in the fast-rotation note.

For the one-pass action $A=\int \sqrt{y-|B|}\,dl$ between the two mirrors, let $y=b(\theta)$, $0<\theta<\pi$. At first order $|B|=b(1-x)+O(|u|^2)$ and $dl/d\phi=1+x+O(|u|^2)$. Hence
$$
dA(0)=\int_{-\theta}^{\theta} F(t)e_1^T L(t)\,dt,\qquad
F(t)=\frac{2y-b(t)}{2\sqrt{y-b(t)}} .
$$
Smoothness in initial data and coefficients follows by factoring $y-|B|$ along each continued segment as the product of its distances to the two simple roots and a smooth positive function, then mapping the roots to fixed endpoints. For first variations the boundary terms vanish and the inverse square root is integrable.

Slow quadrupoles fail. Indeed for $a<1/2$, $\sqrt b L(t)e_1/\sqrt{b(0)}$ changes its argument by at most $a|t|$ and has norm at least $e^{-a|t|}$, by the symmetric traceless evolution. The first component stays positive throughout. Instead use [fast rotation](fast-rotation-action.md) to make both components of $dA(0)$ vanish at an interior $y$. The construction uses only the linear equation. The remaining controls cannot disturb this zero.

## 4. The local control calculation

Keep the initial coordinates $u$ at angle zero fixed. Adding $H_d$ first changes the field-line equation at homogeneous degree $j=d-1$, by $\nabla H_d/b$. The change of the line at that degree is exactly
$$
V_j(t,u)=L(t)\int_0^t L(s)^{-1}\nabla H_d(s,L(s)u)\,\frac{ds}{b(s)} .
$$
The direct change of field strength starts at degree $d$ since the transverse background field vanishes on the axis. The direct change of the length factor $\sqrt{R^2+|u'|^2}$ likewise starts at degree $d$. Thus the degree-$j$ action change is precisely $\int F e_1^T V_j$. One rigorous way to extract this coefficient is to differentiate in the amplitude of the added potential first. The displayed first variation has a uniformly integrable inverse-square-root weight in fixed endpoint coordinates. Divide the varied profile and length by the initial radius to power $j$ and pass to the limit there. The coefficient is independent of amplitude and integrating in amplitude gives the stated finite change.

First allow smooth coefficient functions supported in $0<s<\theta$. Interchanging the integrals gives
$$
\Delta A_j(u)=\int_0^\theta p(s)\cdot\nabla H_d(s,L(s)u)\,ds,\qquad
p(s)^T=\frac1{b(s)}\int_s^\theta F(t)e_1^TL(t)L(s)^{-1}\,dt .
$$
In a left neighbourhood of $\theta$ the first component of $p$ is positive by continuity of the matrix factor near the diagonal. At each such $s$ a pulse of unit integral approximating a point mass therefore produces, in the limit, **every** form $h_j(L(s)u)$ with $h_j$ harmonic homogeneous of degree $j$. Indeed a nonzero directional derivative maps the real and imaginary parts of $(x+iz)^d$ isomorphically onto the corresponding pair of degree $j$. These limits belong to the actual range for trigonometric coefficients. The full signed-interval integral is continuous in the uniform coefficient norm, smooth pulses can be approximated uniformly by trigonometric polynomials, and the image is a linear subspace of a finite-dimensional space, hence closed.

**Cubic control.** At $j=2$ the image for fixed $s$ is a plane of quadratic forms with matrices $M$ satisfying $\operatorname{tr}(M L^{-1}L^{-T})=0$. Two nearby times give different planes. Otherwise $L(s)L(s_0)^{-1}$ would be conformal throughout an interval, contrary to the nonzero traceless symmetric part of $L'L^{-1}$. The two planes span all quadratics. Set the total quadratic term to a negative definite form, for example $-|u|^2$. This is a local maximum in field-line labels at fixed energy. It does not assert the usual maximum-$J$ condition on a whole flux shell.

## 5. Tuning two twists without changing earlier conditions

**Magnetic twist via degree four.** Use $D$ with off-diagonal entries $a$ and diagonal zero as in the cancellation proof. Add
$$
H_4=b^2\operatorname{Re}\!\left(i e^{-4in\phi}(x+iz)^4\right).
$$
In $w=(w_1,w_2)$ the added cubic vector field is $\nabla\operatorname{Re}(i\zeta^4)$ with $\zeta=w_1+iw_2$. The factors from the coordinate derivative and the denominator $b$ cancel. In the convention $w'=-J\nabla H$ its Hamiltonian is $\operatorname{Im}(i\zeta^4)$. The linear Hamiltonian is $H_2=((n-a)w_1^2+(n+a)w_2^2)/2$. On $H_2=\omega I$ the covariance of a uniform angular orbit is $I\,\operatorname{diag}(n+a,n-a)/\omega$. Consequently
$$
\langle\zeta^4\rangle=\tfrac32\langle\zeta^2\rangle^2
=6a^2 I^2/\omega^2 .
$$
The factor $3/2$ follows by averaging the fourth power of a linear combination of sine and cosine.

For precision, the amplitude-dependent difference of cubic return jets, pulled back by the inverse linear return, is the Hamiltonian vector field of the integral of this quartic along the linear flow for $0\le t\le2\pi$, by variation of constants. Its resonant projection is the angular average, hence $2\pi$ times the displayed nonzero coefficient at the Hamiltonian level. In linear canonical coordinates a homogeneous term of angular frequency $m$ is multiplied under one turn by $e^{\pm2\pi i m\omega}$. Removing nonconstant quartic modes therefore leaves this average. The common elimination of quadratic map terms does not affect differences starting in degree three. Making section flux canonical also causes no discrepancy, since the perturbation of $\Phi_\phi/R$ starts at degree four and integrating the density in one coordinate changes the chart only at degree five. Thus the first Birkhoff coefficient is affine with nonzero slope in the amplitude. At least one of amplitudes zero and one works.

**Bounce twist via degree five.** The full bounce action is a positive constant times $A$ at fixed $\mu$. Its transverse area in equatorial labels is the magnetic flux form. Apply §4 with $j=4$. In coordinates where the definite quadratic part is circular, write its original ellipses as $u=S(\cos t,\sin t)^T$ up to scale. There is an $s$ with $p(s)\ne0$ and $L(s)SS^TL(s)^T$ nonscalar, by the same nonconformality argument. Put $v=(1,i)L(s)S$. The circular average of $(v_1\cos t+v_2\sin t)^4$ is $3(v_1^2+v_2^2)^2/8\ne0$. Thus one of the two real harmonic fourth powers changes the angular average. Choose a corresponding trigonometric quintic control. The flux density change starts at degree five. The cubic action terms and their canonical elimination are fixed, so the quartic Hamiltonian average changes the first twist with nonzero slope. Again at most one amplitude fails. The new field-line map terms start in degree four and leave the magnetic twist unchanged.

## 6. From the local field to the same set of coils

Take a thin circular solid torus about the axis where $B_\phi>0$ and a still smaller compact working tube. [Two-sheet realization, §§I–III](closed-coil-realization.md) gives convergence in every needed fixed derivative norm by finitely many closed wires outside the working tube. Choose high regularity before taking the limit. The following are open tests.

1. The transverse magnetic fixed point persists since its linear return lacks eigenvalue one. Ellipticity, nonresonance through order four and nonzero first twist persist by smooth dependence of the return jets and the finite normal form. Moser's elliptic fixed point theorem gives invariant circles accumulating on the fixed point. The lifted rotation remains away from zero by the linear winding and the bounded periodic change of angle from linear conjugacy. Suspending these circles gives embedded nested tori. Choose one such torus **before** fixing the particle disk. Here is a way to keep a common clearance without assuming a uniform version of elliptic stability. In canonical Birkhoff coordinates scaled by radius $\rho$, the return is rotation by $\gamma+c\rho^2 |z|^2$, $c\ne0$, up to $O(\rho^3)$ in every fixed finite differentiability norm on a bounded disk. Iterate $N=\lfloor\rho^{-2}\rfloor$ times. In coordinates undoing the linear rotation after each step the leading twist commutes with rotations, so the near-identity error recurrence of the bounce note gives total error $O(\rho)$ through step $N+1$. Along a sequence with $N\gamma$ converging modulo $2\pi$, the iterates thus approach a fixed nondegenerate twist on a closed subannulus. The disk extension gives intersection. Choose a single scale in this sequence with strict invariant-curve theorem margin. Now $N$ is fixed, so the same argument applies to nearby fields in smoothly varying canonical charts by finite-iterate continuity. The irrational invariant circle also works for one step by the minimality argument below, since the map is close to a rotation on this scale. Suspending it gives a common positive inner clearance along the axis by compactness and continuous dependence.
2. Parameterize lines by equatorial section labels. On a slightly extended compact arc containing the turning points the profiles, simple roots and actions vary smoothly in labels, $y$ and the field (allow extra derivatives for the factorization). The nondegenerate maximum therefore continues by the implicit function theorem, moving away from the axis in general. The bounce twist stays nonzero. Choose the disk and a small open range of energies and moments so that the entire swept segment lies strictly inside the magnetic torus. Uniformity follows by first leaving a positive clearance along the central compact segment, then shrinking the disk, parameter range and field neighbourhood.
3. Apply the [bounce return argument](bounce-map-log.md) in that disk. A disk of section labels gives positive phase volume by flowing a short time from the transverse section, and varying energy and moment over open intervals. A density bounded below there assigns positive mass. This is a local statement in the guiding-centre model. It does not lower-bound the fraction in a specified reactor distribution.

An invariant circle obtained for a large iterate $P^N$ need not be assumed invariant under $P$. For an irrational circle with conjugacy to an irrational rotation, the image under $P$ is another minimal invariant circle of $P^N$. The two coincide if they intersect. Otherwise both surround the centre since $P$ is close to identity on a fixed annulus, so they are strictly nested, impossible by preservation of enclosed area. One needs the maps through step $N+1$ in this argument, available on a slightly larger disk. Mere confinement already follows by controlling intermediate iterates.

For any one such finite coil system the nearby magnetic lines and axis also give a finite relative turn. Thus the [rank obstruction](rigidity-coil-gap.md) applies on the connected wire complement. It is compatible with the local trapping conclusion. The polynomial target itself grows at infinity and is outside the exterior theorem.

## 7. A separate verified field-error test

[RobustMirrorFaces](../../PlasmaLean/Theory/Kinetic/RobustMirrorFaces.lean) uses the repository's clipped single-pass action on a common finite arclength measure. A profile error at most $d$ sandwiches the actual action at $h$ between reference actions at $h-d$ and $h+d$ (enclose). Constant shifts attain the endpoints (attain). If the two shifted boundary gaps exceed a supplied drift budget, no first exit can occur (stays). Only birth and possible first hits require profile comparisons. For a decreasing action use the reversed radial coordinate.

For a coil field error $\delta$ and reference strength floor $b_*>0$, equal-arclength lines have velocity error at most $2\delta/b_*$ at equal position. With reference unit-direction Lipschitz bound $L$ and strength Lipschitz bound $G$, use
$d=\delta+2G\delta(e^{L\ell}-1)/(b_*L)$
on a common length $\ell$ from the same launch, with the continuous zero-$L$ limit. This informal Grönwall step requires a guarded tube and $\delta<b_*$. Identification with one physical well requires forbidden end regions and a single accessible component. The Lean result does not provide those conditions or a dynamical drift bound. It is independent of the existence argument above. The same module proves finite_bounces for a supplied upper increment on the working sublevel, with linear_sanity as an equality case. This checks the discrete summation used in the bounce note, leaving the actual return-map estimate open.

## 8. Comparison and reproducibility

[Duignan and Meiss](https://arxiv.org/abs/2108.03337) develop near-axis normal forms for vacuum and Beltrami fields. [The earlier helical mirror](helical-mirror-and-twist.md) uses a different twisted tube and a localized population. [Helander et al.](https://arxiv.org/abs/2405.07085) motivate selective confinement. Here the control target is a critical point in a two-dimensional disk and its twist, with no claim of novelty. For the elliptic fixed point criterion see the [discussion of the Moser theorem](https://www.emis.de/journals/EM/expmath/volumes/14/14.3/Kamphorst.pdf#page=3). The external invariant-curve theorems remain mathematical inputs.

To find actual coefficients, enumerate large frequencies as in the fast-rotation note and bracket a sign change. Integrate the §4 responses on increasing finite Fourier bases until three independent quadratic columns occur. Solve for the desired Hessian, test the two magnetic amplitudes, then enumerate quintic columns until a nonzero circular average occurs. The finite-dimensional span proof guarantees eventual rank in exact mathematics. A practical instance needs validated quadrature, conditioning, a bound on the radii of both normal forms, error tolerances on a common tube and a current and spacing check. Existence alone gives no practical stopping time.
