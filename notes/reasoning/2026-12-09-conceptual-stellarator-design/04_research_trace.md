# Calculations and counterexamples

The calculations below use the static collisionless model. All are informal project results. The two scripts use exact arithmetic. A computer algebra check has a different evidence status from a compiled Lean theorem.

## 1. A first well from a cubic, and a failed common height

Use López's field-line coordinates on the published ellipse. Denote its flux label by $Q=900(\lambda-3/20)^2+100(\beta-1/50)^2$. The map $X(\lambda,\beta,\varphi)$ in (13) is rational in $\sqrt{\lambda},\beta,\sin\varphi,\cos\varphi$. Equation (24) gives $B=X_\varphi/|X_\varphi|^2$. Put $P=|X_\varphi|^2$ and $t=\tan(\varphi/2)$. On the real branch $|B|=1/\sqrt P$ and $ds=\sqrt P\,d\varphi$. For a positive normalized mirror height $h=E/\mu$, an allowed interval has $P>h^{-2}$. The normalized one-way action has the algebraic differential
\[
 \sqrt{h-|B|}\,ds=\frac{2w\,dt}{1+t^2},\qquad y^2=P(t),\quad w^2=hP(t)-y .
\]
Take $y>0$ and the positive $w$ on the outward leg. The return leg closes on the other sheet. Use a second real chart if a path crosses $t=\infty$. Simplicity of the two *physical* roots, selection of the first well, and exclusion of other singularities are conditions on this construction. A Gauss–Manin derivative of the transported cycle would differentiate the action with respect to the field-line labels. This creates an algebraic period problem even though the underlying field occupies an ordinary Euclidean solid torus. [López, equations (13), (19), (23)–(26)](https://arxiv.org/html/2610.29921v1)

For $\lambda=4/25,\ \beta=1/50,\ h=2$ the script obtains a strictly positive denominator proportional to $(1+t^2)^4$ for $P$. The numerator of $4P-1$ has two simple real roots. At $t=-1$ the line is accessible, and at infinity it is inaccessible. There is exactly one regular well on the circle. The calculation uses the published embedding on its selected real branch.

A comparison on **one and the same magnetic surface** gives a more discriminating test. Set $\lambda=4/25,\ h=9/7$. The labels $\beta=\pm1/50$ would lie on different $Q$ surfaces. The correct pair is $\beta=3/50$ and $-1/50$, both at $Q=1/4$. For the numerator of $h^2P-1$ the Sturm sign-variation counts are

| $\beta$ | At $-\infty$ | At $+\infty$ | Finite real roots |
| --- | ---: | ---: | ---: |
| $3/50$ | 5 | 3 | 2 |
| $-1/50$ | 4 | 4 | 0 |

Each numerator is square-free and $h^2P(\infty)<1$. On the first line $t=-13/14$ lies strictly inside the allowed component. On the second the whole line has $|B|>h$. Thus the minima on the two lines differ and a common well at that height is impossible on this prescribed whole surface. No action is assigned to the inaccessible line. There can still be useful bands at other heights or on a subset. In this resonant example a different function of the two labels can define another magnetic foliation. A stronger inverse test is to seek a submersion $\psi$ such that $J_h=F_h(\psi)$ for several regular heights on a common chamber. One nonzero $dJ_{h_1}\wedge dJ_{h_2}$ rules this out locally for that well and those heights. Vanishing at a point proves little. This test is independent of the initial choice of $Q$. [Exact computation](computations/lopez_mirror.py)

## 1a. A local obstruction even if the magnetic surfaces can be reselected

At a smooth nondegenerate maximum of $P(\varphi)$ on a field line, write $P_0=P(\varphi_*)$, $H=P_{\varphi\varphi}(\varphi_*)<0$. The field-strength minimum is $b=P_0^{-1/2}$. Write $\delta=h-b>0$. The normalized one-way action of the collapsing local well satisfies
\[
 J_h=C\delta+O(\delta^2),\qquad C=\pi P_0^{5/4}/\sqrt{-H}.
\]
Indeed $|B|=b+\tfrac12 |B|_{\varphi\varphi}(\varphi-\varphi_*)^2+\cdots$, with $|B|_{\varphi\varphi}=-H/(2P_0^{3/2})$, and $ds=\sqrt{P_0}\,d\varphi$ to leading order. The integral of the resulting half ellipse gives $C$. The parameter-dependent analytic Morse coordinate makes the expansion differentiable in the parameters. The odd part of the arclength density integrates to zero. In physical units a common constant multiplies $C$ at fixed mass and magnetic moment.

Suppose a smooth regular magnetic surface label $f$ makes this well family omnigenous throughout a neighborhood down to the trapped threshold, with a common threshold and first-well action on each leaf. Then $b$ and $C$ both factor through $f$. Their differentials must be dependent. Since the changes $P_0\mapsto b$ and $(P_0,H)\mapsto(b,C)$ are nonsingular for $P_0>0,H<0$, a necessary condition is $dP_0\wedge dH=0$. This also follows by differentiating the action along a leaf at fixed regular height, taking the limit at the bottom and then the first coefficient. Every smooth field-line invariant is locally a function of the two line labels in these coordinates.

This condition can be decided at one point. Put $r=\sqrt\lambda=2/5$, $t_*=-19/20$ and $\beta=13405922335989950/318797187683347443$. These labels lie in the published coordinate ellipse. With $F=P_\varphi$, exact arithmetic gives $F=0$ and $-2<H<-1$. By the implicit function theorem the maximum continues to neighboring labels. For each label coordinate $i$, its moving curvature derivative is
\[
 D_iH=P_{\varphi\varphi i}-P_{\varphi\varphi\varphi}P_{\varphi i}/H,
 \qquad D_iP_0=P_i .
\]
The program reconstructs $X$, differentiates, and obtains
\[
 1< P_rD_\beta H-P_\beta D_rH <2 .
\]
The explicit fraction is in the program output. This excludes a regular local foliation with label-independent action for **this well family at every sufficiently deeply trapped height**. The claim is local, conditional on the published Euclidean field chart, and has an exact computer algebra check and an informal derivation. It leaves open a chosen finite energy band, a finite-time population and confinement by action contours that depend on height. It supplies a quick rejection test for other explicit fields. [Reproduce the rank calculation](computations/lopez_well_rank.py) · [Coordinate map](https://arxiv.org/html/2610.29921v1)

## 2. Frozen action from enclosed area

On a vacuum Clebsch chart take $d\alpha\wedge d\beta=\iota_B{\rm vol}$ and $d\chi=B^\flat$. With $p=mv_\parallel/|B|$, the kinetic one-form is locally $q\alpha\,d\beta+p\,d\chi$ up to gauge. The reduced Hamiltonian is $H=p^2|B|^2/(2m)+\mu|B|$. Fix the slow labels $\ell=(\alpha,\beta)$ and let the chosen fast sublevel component be a disk with a regular compact boundary. In the fast canonical plane set $J(\ell,E)=\operatorname{area}(D_{\ell,E})$.

Holding $E$ fixed, the outward normal speed of the moving oval under variation of label $i$ is $-H_i/|\nabla_{\chi,p}H|$. Hamilton's equation converts arclength divided by that gradient norm to time. Hence $J_i=-\oint H_i\,dt$. An ordinary turning point has $p=0$ and $H_\chi\ne0$, so it is a regular point of the oval. Integrating the slow bracket for $\dot J$ on the frozen cycle now yields a multiple of $J_\alpha(-J_\beta)-J_\beta(-J_\alpha)=0$. Uniformity needs a regular compact family, a common real chart or compatible overlap maps, an energy convention, and quantitative comparison with the actual trajectory. The direction of slow time or charge convention changes an overall sign. This is a proposed route to the mean hypothesis in N-217. [Burby–MacKay–Naik, Proposition 1 and Appendix F](https://arxiv.org/html/2211.13367)

A counterexample identifies the missing radial hypothesis. For fast oscillator $H=p^2/2+\omega(\alpha)^2s^2/2$, $\omega=1+\eta\cos\alpha>0$, give the slow pair $(\alpha,\psi)$ Poisson scale $\varepsilon$. Its equations keep $\alpha$ fixed, so $J=2\pi E/\omega(\alpha)$ is exactly constant. Yet $\langle\dot\psi\rangle=-\varepsilon E\,\omega'/\omega$. At a generic $\alpha$ this gives secular radial motion. A separating pair of action levels or a direct physical excursion bound is an independent obligation. [Project moving-face criterion](../../../PlasmaLean/Theory/Geometry/MovingRadialFaces.lean)

## 3. Abel widths, shape directions and complex differentiation

Work at fixed flux surface, magnetic moment $\mu>0$ and physical arclength $s$. In a single well of $V=\mu|B|$ with a common nondegenerate floor $v_0$, let $s_\pm(u)$ be its monotone inverse branches and $W=s_+-s_-$. The full unnormalized mechanical action is $2\int_{s_-}^{s_+}\sqrt{2m(E-V)}\,ds$. Changing variables separately on the branches and integrating by parts yields
\[
 J(E)=\sqrt{2m}\int_{v_0}^E \frac{W(u)}{\sqrt{E-u}}\,du,\qquad
 |\Delta J(E)|\le 2\sqrt{2m(E-v_0)}\,\|\Delta W\|_\infty .
\]
The supremum covers the entire interval down to the floor. Moving floors require a separate estimate or extension by zero below the individual floors. Derivative estimates require corresponding uniform regularity. For $s=y+a(\ell)y^2$, $V=y^2$ and $2\|a\|_\infty\sqrt{E_{\max}}<1$, one finds $s_\pm=au\pm\sqrt u$. Thus $W=2\sqrt u$ and $J=\pi\sqrt{2m}\,E$ for the entire asymmetric family. Arbitrary shear preserves these well widths locally. Smooth seam matching, additional extrema, and Euclidean vacuum realization can constrain it globally. [Sengupta–Weitzner](https://arxiv.org/abs/1711.00059) · [Cary–Shasharina](https://doi.org/10.1063/1.872473)

For a real family with simple endpoints $l,r$, factor $E-V=(s-l)(r-s)G$ on the well, with $G$ uniformly positive. The affine substitution $s=(r+l)/2+(r-l)x/2$ puts every integral on $[-1,1]$ with the fixed weight $\sqrt{1-x^2}$. This is the economical first attempt at differentiation. If a uniform analytic collar exists, take the period of the momentum differential on the square-root cover and deform the cycle to a contour surrounding both roots. A positive distance to all competing roots, poles and complex metric zeros gives a Cauchy derivative bound. A separatrix can pinch the contour and make the period diverge. A low-degree vacuum potential by itself gives no algebraic formula for the arclength of its field lines. The López parametrization above supplies that missing feature.

## 4. A helical vacuum with a particle momentum

Let $z$ be periodic with pitch $L=2\pi/k$, $B_0,k>0$. The scalar potential on the cover is
\[
 \Phi=B_0z+(4a/k^2)I_2(kr)\cos(2\theta-kz).
\]
The Bessel equation gives $\Delta\Phi=0$ and $I_2(kr)\sim k^2r^2/8$ ensures smoothness on the axis. Although $\Phi$ is multivalued, $B=\nabla\Phi$ descends. The screw generator $K=\partial_z+(k/2)\partial_\theta$ preserves the field and the metric, and $K\Phi=B_0$. Its generic spatial period is $2L$. The two divergence-free fields commute. Therefore $B\times K$ is curl free. Its longitudinal period vanishes on the axis, so it has a potential $\psi$ on a small solid tube. The transverse Hessian of $\psi$ has eigenvalues $-B_0 k/2\pm a$ up to a common sign. For $0<|a|<B_0k/2$ it is definite, giving nested regular tube levels. Under the static Littlejohn model the helical Noether momentum is, up to conventions, $q\psi+mv_\parallel B_0/|B|$. Energy and a positive lower bound on $|B|$ bound the oscillation in $\psi$ at any time the orbit exists on the band.

For the transform, set $\omega=k/2$ and $D=\operatorname{diag}(1,-1)$. The linearized transverse field-line equation in a frame rotating through $\omega z$ has matrix $M=(a/B_0)D-\omega J_0$, with $J_0$ the quarter-turn. Then $M^2=((a/B_0)^2-\omega^2)I$. One pitch contributes a half-turn of the frame, giving the rotation branch near zero
\[
 \nu=\tfrac12(1-\sqrt{1-(2a/B_0k)^2}).
\]
For $B_0=1,k=2,a=1/2$ it is $(2-\sqrt3)/4$. This is the axial linearized transform of a flat periodic tube in a stated framing. A round Euclidean solid torus of revolution, by comparison, has longitudinal harmonic field proportional to $\nabla\varphi$ and zero transform in the ordinary meridional framing. [Spitzer, helical confinement](https://pubs.aip.org/aip/pfl/article-abstract/1/4/253/941214/The-Stellarator-Concept) · [Burby–Kallinikos–MacKay, guiding-centre symmetry](https://arxiv.org/abs/1912.06468)

## 5. Bending and harmonic projection

Fix one small regular flux tube from §4 and repeat its cell $N$ times. Bend its centre line to a circle with major radius $R=N/k$. On straight coordinates $(x,y,z)$ around the centre line the pulled-back Euclidean metric is $dx^2+dy^2+(1+x/R)^2dz^2$ up to the orientation of $x$. On a tube of radius $\rho\ll R$ the coefficient error is $O(\rho/R)$. The bent field is defined intrinsically as the tangent harmonic field with the same circulation per cell. The former screw symmetry is an auxiliary metric symmetry. Repeating the cell gives a common domain for estimates.

Here is an energy estimate for any such comparison on a smooth solid torus or periodic cell with boundary. Write $A_g=\sqrt{\det g}\,g^{-1}$ in fixed coordinates, and use subscripts $e,0$ for the physical and reference metrics. Their absolute harmonic one-forms in the fixed period class differ by $du$. The weak co-closed equations give
\[
 \|du\|_{A_e}^2=\int (du)^\top(A_0-A_e)\alpha_0,\qquad
 \|du\|_{A_e}\le
 \|A_e^{-1/2}(A_0-A_e)A_e^{-1/2}\|_\infty\,\|\alpha_0\|_{A_e}.
\]
This follows by testing both Neumann equations with $u$. For a prescribed circle action one can also take the reference metric to be its Haar average of the physical metric. Uniqueness of the fixed-period representative then makes the reference one-form invariant under the connected action.

This estimate controls an integrated field error. To use it on guiding centres, obtain uniform interior derivative bounds by elliptic regularity on a smaller band, transfer the one-form to the physical vector field, prove a nondegenerate guiding-centre denominator and control the momentum defect there. If $|dP/dt|\le\delta$ and the allowed momentum gap exceeds the bounded parallel term and $T\delta$, a first-exit contradiction gives a finite horizon. A new candidate also needs an independent trapped birth population, the physical radial interpretation and its embedded magnetic surfaces. Large $R$ can make an asymptotic theorem irrelevant at an intended aspect ratio. A nonvanishing axis transform alone does not supply twist or a second embedded invariant torus. [Roussel, shape variation](https://arxiv.org/abs/2406.08178) · [Constantin–Drivas–Ginsberg, auxiliary metric construction](https://arxiv.org/abs/2009.08860)

## 6. Population from outward flux

On a regular Poincaré section, let the first-return map preserve area $m$ and be injective on survivors. Choose an independent birth core $D$, with initial law $\nu\le M m$ there. Let $L\subset D$ consist of births whose next flight crosses the physical radial cap at any intermediate time, leaves $D$ at return, or fails the required existence/return condition. A first failure on flight $j+1$ lies in the surviving preimage of $L$ under $j$ iterations, of area at most $m(L)$. Subadditivity gives $\Pr(\text{failure by }n)\le nM m(L)$. For a time target choose enough flights using a positive lower bound on the return time, count the final partial flight, and account for births away from the section by disintegration and the initial partial flight.

Alternatively, take a smooth domain $D$ on a regular energy layer with a volume-preserving flow, invariant volume $\Omega$, birth density bounded by $M$, and negligible grazing exits. Sweeping the outward boundary backwards for time $T$ and applying the area formula gives the upper bound $MT\int_{\partial D}(\iota_X\Omega)_+$ for escape. Multiple crossings only overcount. The normal orientation selects the positive part. The boundary must place its full trajectories or states inside the physical radius tolerance, and the guiding-centre Liouville volume and the birth law need an explicit relationship. Singular birth laws require a different comparison. An exit from a smaller trial domain can still be safe, so this bounds the physical loss conservatively.

For $F(\theta,I)=(\theta,I+\varepsilon\sin\theta)$, $F^*(I\,d\theta)-I\,d\theta=d(-\varepsilon\cos\theta)$. Signed flux averages to zero. Uniform births in $S^1\times[0,1]$ escape by $n$ iterates with fraction $2n|\varepsilon|/\pi$ for $n|\varepsilon|\le1$. At fixed angle the escaping interval has length $n|\varepsilon\sin\theta|$. The bound from one-step outward mass is attained. Comparing an exit-return trajectory only at section endpoints can miss its maximum radial excursion. [MacKay–Meiss–Percival](https://doi.org/10.1016/0167-2789(84)90270-7) · [MacKay](https://arxiv.org/abs/2109.03580)

## 7. Evolving a proof object with an exact score

Use the section map $(\theta,r)\mapsto(\theta+\pi/2,r+\varepsilon f(\theta))$ with $f=\cos\theta+\tfrac12\sin2\theta+\tfrac18\cos4\theta$. A corrected radial label is $r-\varepsilon u(\theta)$. Its one-step defect divided by $\varepsilon$ is $f-\Delta u$ where $\Delta u=u(\theta+\pi/2)-u(\theta)$. Start with zero. Mutate two independent Fourier blocks on a rational grid. The fundamental parent $(-\cos\theta+\sin\theta)/2$ gives coefficient-sum bound $5/8$, and the second parent $-\sin2\theta/4$ gives $9/8$. Their crossover gives exactly $(1/8)\cos4\theta$, improving the seed bound $13/8$ to $1/8$. The four-step average of $\Delta u$ vanishes for **every** single-valued $u$ and that of $f$ is $(1/8)\cos4\theta$. This proves a uniform lower bound of $1/8$ on the best possible defect. The example distinguishes discovery of cancellable terms from an obstruction that requires changing the field or the radial label. [Exact finite search](computations/corrector_crossover.py)
