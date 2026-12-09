# A vacuum field on a bounded Euclidean torus with arbitrarily many prescribed mirror bounces

**Informal existence theorem.** For every integer `n≥1` there is a smooth bounded solid torus in Euclidean three-space with a smooth, nonvanishing, current-free magnetic field tangent to its boundary. The same prescribed open set of birth coordinates, repeated in each cell, gives guiding centres that stay within distance `1/20` of the geometric centre circle for a prescribed time `Tₙ` and undergo at least `n` complete mirror bounces during that time. The model is static, collisionless, electric-field-free Littlejohn dynamics in normalized units with mass and charge both one. The witness for a given `n` may have a larger major radius. The construction gives an existence threshold for that radius, with no numerical estimate of the threshold. All field lines close and the transform in the geometric framing is zero.

## An explicit straight periodic seed

Use Cartesian transverse coordinates `(x,y)`, `r²=x²+y²`, and longitudinal arclength `s mod 2π`. Take the harmonic potential and poloidal flux

\[
 Φ₀=2s+I₀(r)\sin s,\qquad
 Ψ=r²+r I₁(r)\cos s .
\]

`I₀,I₁` are modified Bessel functions. The first term in `Φ₀` has period increment `4π`; its differential `α₀` is single-valued. The modified Bessel equation makes `ΔΦ₀=0`. Smoothness at `r=0` follows from the even power series for `I₀`. With the product metric, the field has components

\[
 B_{0s}=2+I₀(r)\cos s,\quad B_{0r}=I₁(r)\sin s,\quad B_{0θ}=0.
\]

Using `(rI₁)′=rI₀` gives `Ψ_r=rB₀ₛ`, `Ψ_s=−rB₀ᵣ`, and `B₀Ψ=0`.

Use the inner component of `Ψ≤1/64` inside `r≤1/4` as the compact one-cell domain `D`. On this disk, the defining series bound `I₀≤exp(r²/4)<33/32`, `0≤I₁≤(33/64)r<1/7`, and `0<I₁′=I₀−I₁/r≤33/32` with the derivative at zero taken by continuity. In particular

\[
 31/32 < B_{0s}<97/32,\qquad
 (31/64)r² \le Ψ \le (97/64)r² .
\]

Thus the side is the smooth surface `r=d(s)` with `1/√97≤d(s)≤1/√31<1/4`. Radial monotonicity supplies the unique root at each phase. The core is a genuine disk bundle over the circle; the surface is a torus even though its cross-sectional radius varies.

Fix the following birth family **before choosing the radius or number of bounces**. In each cell take all azimuths and

\[
 1/100<r<1/50,\quad |s-π|<1/20,\quad
 19/20<μ<21/20,\quad 19/20<|v_∥|<21/20 .
\]

Its compact closure `K` lies in the interior. It has positive ordinary position–parallel-velocity–magnetic-moment volume, admits both parallel signs, and occupies the same positive coordinate fraction when repeated over any number of cells. Here `s` is interpreted modulo one cell.

### Seed orbit and the bounce clock

In a vacuum field with no nulls, `b·curl b=0` for `b=B/|B|`, so the modified parallel-field denominator in the Littlejohn equations is `|B|`. For the straight axisymmetric seed, the curvature and magnetic-gradient drifts are azimuthal. The `(r,s)` velocity is the corresponding projection of `v∥ b`, and `v̇∥=−μ b·∇|B|`. Consequently `Ψ` and `H=v∥²/2+μ|B|` are constants. A birth in `K` has `r(t)≤√(97/31)/50<1/25`. This is strictly inside the tube. The smooth flow continues for all time by energy boundedness. [Local vacuum velocity identities](../../../PlasmaLean/Theory/Kinetic/LabelDrift.lean) · [Parallel dynamics](../../../PlasmaLean/Theory/Kinetic/VacuumParallel.lean)

Every seed birth is mirror trapped. For `c=cos s`, write `A=I₀(r)`, `U=I₁(r)`. On a fixed positive flux level,

\[
 r_c=-U/(2+Ac),\qquad W=|B₀|²=(2+Ac)²+U²(1-c²).
\]

On the whole core the fixed-radius derivative `W_c≥2(31/32)−2/49`. Moreover `|W_r|≤2(1/7)(97/32+33/32)<5/4` and `|r_c|<1/6`. It follows that the derivative of `W` in `c` **along each flux level is greater than one**. At `s=π` the strength is `2−I₀≤1`; at `s=0` it is `2+I₀≥3`. At birth the longitudinal component lies between `31/32` and `1+1/800`, using the phase window, and the magnitude of the radial component is at most `1/140`. Thus `4/3<H/μ<5/3` on `K`. There are exactly two simple mirrors in the cell. The longitudinal field speed `b_s` is uniformly positive. The parallel force is nonzero at the mirrors, giving actual sign reversals of `v∥`.

The complete bounce time of the meridional motion equals twice the integral between the two mirrors of `1/(b_s √(2μ(h−|B₀|)))` in `s`, with `h=H/μ`. The mirrors stay separated and simple on `K`. Factoring the two simple zeros and substituting a sine coordinate between the moving endpoints removes the square-root singularities. Hence this period depends continuously on the birth data, and its maximum `P_max` on `K` is finite. Set `Tₙ=(n+2)P_max` before bending the field. It covers the first mirror and at least `2n` subsequent reversals with a positive time margin.

## A Euclidean vacuum field with the exact magnetic boundary

For an integer `N`, repeat the cell `N` times and embed the resulting solid torus by

\[
 E_N(x,y,s)=\big((N+x)\cos(s/N),(N+x)\sin(s/N),y\big),
       \qquad s\bmod 2πN.
\]

For `N≥1`, this is a smooth embedding: the cylindrical radius is positive, azimuth recovers `s mod 2πN`, and radius and height recover `x,y`. Distance to the geometric circle `R=N,Z=0` equals `r`. The Euclidean metric pulls back to

\[
 g_N=dx²+dy²+(1+x/N)²ds² .
\]

Each cell is isometric to every other by rotation through `2π/N`. On the fixed one-cell quotient `D` seek the harmonic representative `α_N=α₀+du_N` with vanishing normal component and the same period `4π`. This is a linear scalar Neumann problem with a constant gauge. Its lift to all cells is the differential of a multivalued potential of circulation `4πN` and descends by `E_N` to the embedded torus. Its Euclidean dual is curl-free, divergence-free, and tangent to the actual side boundary.

For completeness the smooth convergence to the seed follows on the fixed cell. For a metric `g` put `A_g=√det(g)g⁻¹` and use the product coordinate density. The correction solves

\[
 \operatorname{div}(A_{g_N}\,du_N)=\operatorname{div}w_N,\qquad
 \nu\cdot A_{g_N}\,du_N=\nu\cdot w_N,\qquad
 w_N=-(A_{g_N}-A_{g₀})α₀ ,
\]

where `ν` is the fixed product-metric normal on `∂D`. The right-hand sides are compatible by the divergence theorem. Periodicity accounts for the two ends of a coordinate cell. On functions of fixed mean zero the smooth-domain Poisson–Neumann operator at `g₀` is invertible onto compatible interior and boundary data, with the usual Hölder estimates. In the same spaces the operator difference has norm `O(1/N)`, by the displayed smooth metric coefficients. Invert the perturbation by a Neumann series. For each fixed finite `k`, smoothness of `D,α₀` and the same argument at the corresponding regularity give `‖du_N‖_{Cᵏ}≤C_k/N`. The constants concern a single fixed cell. This is also the Hodge characterization of the unique normalized physical field on the resulting magnetic-boundary domain. [Roussel on normalized vacuum fields and smooth deformations](https://arxiv.org/abs/2406.08178)

## Transfer of actual guiding centres

For sufficiently large `N`, the longitudinal component of the physical field in pulled-back cell coordinates stays strictly positive on `D`. Vacuum then keeps the modified parallel-field denominator nonzero. On compact sets of bounded velocity and `μ`, the pulled-back Littlejohn vector field converges in `C¹` to the seed at rate `O(1/N)`. Indeed its formula uses only the metric, orientation, field, their first derivatives, the smooth norm of a nonvanishing field, and the fixed nonzero charge. Use one consistent physical orientation in both descriptions. The order of coordinates in the displayed embedding reverses the conventional orientation of the written triple `(x,y,s)`; equip the straight seed with the orientation induced by `E_N` (or replace `y` by `−y` in the embedding). Only the sign of the seed's transverse azimuthal drift depends on that choice.

All seed states from `K` through `Tₙ` lie in a compact subset of the interior, with `r<1/25`. Smooth ODE dependence on this compact set gives a bound `C(Tₙ)/N` on trajectories and their time derivatives, uniformly over `K`, up to first exit from a fixed larger interior neighborhood. For instance, on a common compact extension one may use the ordinary Lipschitz–Grönwall bound `(C/N)(exp(LTₙ)−1)/L`. Choose `N` large enough that continuity excludes such a first exit and preserves `r<1/20` through `Tₙ`. The error in this argument includes the vertical drift and the change of the Euclidean metric. It compares complete trajectories; the orbit is allowed to move between cells.

Every seed trajectory has at least `2n+1` simple zeros of its parallel velocity inside the time interval. Their derivatives are bounded away from zero over `K`, since all these zeros occur at the two regular mirrors on a compact family. The zeros have uniform positive separation, and the birth speed is uniformly positive in magnitude. Choose small disjoint time windows around them with opposite signs at their endpoints. By the uniform `C¹` convergence, every corresponding bent trajectory has a simple parallel-velocity reversal in each of these windows when `N≥N₀(n)`. This proves the stated number of full bounces for each admitted birth. The prescribed support and excursion stay the same as `n` increases. The estimate allows `N₀(n)` to grow rapidly. A useful aspect ratio or an infinite-time orbit for one fixed `N` would need a stronger argument.

## Magnetic topology and an exact rejection under C1

Reflection `s↦−s` with fixed `x,y` is an isometry of the one-cell metric and preserves `D`. It reverses the prescribed harmonic circulation. Uniqueness of the normalized harmonic form gives `σ*α_N=−α_N`, so the reflection reverses the physical magnetic flow. It fixes both cut disks `s=0` and `s=π` pointwise on the cell quotient. Because the physical field advances strictly in `s`, reflect a first half-transit and run it backwards; uniqueness of the field-line equation gives the actual second half-transit. The transverse path retraces point for point. Hence the disk return after one cell is the identity, also after the `N` cells of one physical toroidal turn.

The field transports any smooth concentric disk foliation on the initial cut into a nested family of magnetic tori around the transported central line. The poloidal displacement relative to that line retraces in the same geometric framing during the second half, so its lift has zero winding. Thus this construction supplies a bounded **Euclidean mirror-confinement example** for a band of actual guiding centres with an independently chosen birth population, and settles the nonzero-transform question negatively for this reflection class. Achieving a nonzero transform while preserving a useful finite-bounce margin requires breaking the reflection through the whole meridional plane. A helical two-phase seed is one candidate. Exact field-line winding, acceptable aspect ratio, normalized operating scales, and the physical orbit-width comparison in the project's C2 review rule would then require their own checks.
