# When an auxiliary harmonic form gives a vacuum field

There are two separate existence questions. Can a chosen class give a Euclidean vacuum magnetic field by a specified map? Can that field control a population of trapped guiding centres? The first two constructions below answer the descent question for particular maps. Two explicit auxiliary fields at the end test the particle question. The calculations are mathematical arguments in normalized units. They have not been formalized in Lean.

## Which class could represent the physical field?

Let `M` be a smooth, compact, oriented solid torus embedded in Euclidean three-space, with magnetic boundary. Write `α = B♭` and `β = *_E α`. The equations are `dα = dβ = 0` and `β|∂M = 0`. Here restriction of a form means tangential pullback. The vacuum field is determined by a nonzero longitudinal circulation. Equivalently, its flux form is determined by a nonzero oriented meridian-disk flux. These two normalizations differ by a geometric factor. In particular, `H²(M) = 0` while `H²(M,∂M) ≅ ℝ`. The latter contains the Poincaré–Lefschetz dual of the longitudinal one-cycle. Fixing a *relative* class and taking its relative harmonic representative is already an exact field construction. It buys uniqueness and the vacuum equations. It leaves pointwise nonvanishing, interior invariant surfaces, and particle motion to be proved. [Roussel](https://arxiv.org/abs/2406.08178) · [Al-Zamil and Montaldi on absolute and relative harmonic fields](https://arxiv.org/abs/1004.2687)

## A Chern–Weil construction that descends exactly

Take the pair `(Y,∂Y) = (M × S², ∂M × S²)`, the product metric, and projection `π:Y→M`. Let `a ∈ H²(M,∂M;ℤ)` be dual to one longitude. Frame a complex line bundle on the boundary to realize the relative first Chern class `a`. The underlying line on the solid torus is trivial. A boundary framing with meridional winding gives a nontrivial relative class. Let `u ∈ H²(S²;ℤ)` be the first Chern class of a degree-one line bundle, and let `σ` be its normalized round area form with integral one.

The relative class `a ⊠ u ∈ H⁴(Y,∂Y;ℤ)` is dual to a longitude placed at one point of the sphere. Write `h` for the relative harmonic two-form representing the real image of `a`. For the product metric the pullback product `π*h ∧ pr₂*σ` is closed, coclosed, and vanishes tangentially at the boundary. This follows from the product Hodge star and the two separate harmonicity equations. By uniqueness it is the relative harmonic representative of `a ⊠ u`. Its integral along the sphere is exactly `h`. One can choose unitary connections realizing these normalized curvature forms: begin with any representatives of the specified relative and absolute classes and change the connections by primitives of the differences, respecting the boundary framing downstairs. The split rank-two bundle has the product of the two first Chern forms as its second Chern form. Boundary framing of the first factor supplies the relative information in this product. The absolute degree-four class alone vanishes on `Y`. [Freed and Hopkins on Chern–Weil forms](https://arxiv.org/abs/1301.5959)

This explicitly realizes the image of a harmonic representative of an auxiliary homology-dual class as the requested physical flux. Its product structure also identifies its limit as a design method: solving the auxiliary problem already solves the same transverse Hodge problem on `M`. Altering a connection within a fixed class cannot generate a second normalized vacuum solution on the same Euclidean torus. Changing the marked embedded domain can.

## A circle projection with an explicit obstruction

Let `π:X⁴→M³` be a principal circle bundle with connection `θ`, `∫fiber θ=1`, and `dθ=π*F`. Give it the invariant metric `G=π*g_E + ρ²θ²`, with positive smooth fiber length `ρ` on `M`. Choose the fiber-last orientation. Any absolute harmonic one-form on `X` is invariant: the isometric circle acts trivially on cohomology by isotopy and preserves its unique representative. Decompose it as `H = π*α + cθ`. Closure gives `dc=0` and `dα=−cF`. The relative harmonic three-form `*_G H` is dual to an upstairs one-cycle over real coefficients. In an orthonormal coframe with final covector `ρ θ`, fiber integration gives

\[
 β=π_!(*_G H)=ρ *_Eα,\qquad
 dβ=0,\qquad
 d(*_Eβ)=dρ\wedge α-ρcF .
\]

The horizontal volume term in `*_G(cθ)` integrates to zero along the fiber. Relative boundary conditions descend to `β|∂M=0`. Thus the last displayed two-form vanishing is **necessary and sufficient for the projected field to be vacuum** under these hypotheses. A constant fiber length and zero fiber period `c` suffice. A nonzero projected meridian flux is also needed for a nonzero field. The circle-bundle splitting is standard; the weighted vacuum test here follows by direct calculation. [Bouwknegt, Hannabuss and Mathai](https://arxiv.org/abs/hep-th/0412268)

Here is a wrong answer the test rejects. Take a round solid torus avoiding the cylindrical axis, its product with a circle, the flat connection, `H=dφ` for toroidal azimuth `φ`, and `ρ=R/R₀` for cylindrical radius `R`. This tangential one-form is closed. Its weighted dual is closed because the azimuthal field and its weight are axisymmetric, so it is harmonic upstairs. The projected Euclidean field is `eφ/R₀`, whose curl is `e_z/(R R₀)`. Even the sign and vanishing of a local electric current depend on the descent metric. This example also distinguishes a locally nonzero curvature defect from a cohomological obstruction: `d(*_Eβ)` is exact.

## One sphere cannot describe a dense magnetic torus; two spheres can encode its flux

For a smooth map `f:M→Σ²` and area form `ω`, if `β=f*ω` is nonzero then `rank df=2` and `ker β=ker df`. A magnetic line is mapped to a point. If it is dense on an embedded torus, continuity makes `f` constant on the entire torus. At every such point `df` kills the two tangent directions and has rank at most one, a contradiction. This rejects any global single-target area-form construction on an irrational torus with a dense line, including one using a monopole curvature on a sphere. It permits closed-line examples with two global line labels. [López, equations 24–26](https://arxiv.org/html/2610.29921v1)

A related failure occurs for the actual Hopf fibers. On the round unit three-sphere the one-form dual to their unit tangent is the contact form `η=Σ(xⱼdyⱼ−yⱼdxⱼ)`, with `η∧dη` nowhere zero. Stereographic projection is conformal. Consequently the Euclidean dual of every reparametrization of this projected orbit congruence is locally `vη`, pulled through the chart, for a nonvanishing scalar `v`. Then `(vη)∧d(vη)=v²η∧dη≠0`, which excludes a curl-free field even on an open subset. A Hopf-type field's linking and divergence constraints can coexist with this local curl obstruction. [Ross and Schroers](https://link.springer.com/article/10.1007/s11005-017-1023-2)

For a positive test take a toroidal shell with angles `θ,s` of period `2π` and radial coordinate `I` on a bounded interval. Choose each sphere's oriented area form to be `du∧dv` in latitude-height and longitude coordinates. These forms are harmonic, and positive constant multiples represent integral first Chern classes after division by the angular normalization. On a product of two spheres take their sum. With nonzero scale `a` sufficiently small, make two maps

\[
 f_1=(c_1+aI,θ),\qquad
 f_2=\big(c_2-a\int_{I_0}^I ι(j)\,dj, s\big).
\]

Choose the constants to keep the heights between the poles. The pullback of the sum is `a dI∧(dθ−ι(I)ds)`. Its null lines obey `dθ/ds=ι(I)`, including irrational slopes. To extend the first map across a disk axis use an endpoint height equal to a pole, with distance in height proportional to `I=(x²+y²)/2`; the horizontal sphere coordinates are smooth multiples of `(x,±y)`. The second map extends if its height stays strictly between the poles. This reproduces the closed flux-form ansatz of §3 of the supplied handoff up to orientation and scale. Testing `d(*_Eβ)=0` in a given embedding is still an independent equation. [Complex-geometry handoff, §§2–4](../../../sources/complex_geometry_handoff.pdf)

## Seed 1. A polynomial magnetic bottle with an all-time trapped region

In Euclidean cylindrical coordinates let `r²=x²+y²` and take

\[
 Φ=z+z³/3-zr²/2,\qquad
 B=∇Φ=-zr\,e_r+(1+z²-r²/2)e_z,\qquad
 Ψ=r²(1+z²)/2-r⁴/8 .
\]

All three expressions are smooth in Cartesian coordinates at the axis. The Laplacian of `z³/3` is `2z`, and the Laplacian of `−zr²/2` is `−2z`. This gives a vacuum field. The identities `Ψ_r=r B_z` and `Ψ_z=−r B_r` give `B·∇Ψ=0`, including on the axis by continuity.

**Finite-dimensional model and initial data.** Use the static collisionless, electric-field-free Littlejohn guiding-centre system with fixed mass `m>0`, charge `q≠0` and magnetic moment `μ>0`. For births in `r≤1/2, |z|≤1` impose `Ψ<1/10` and `6/5<H/μ<3/2`, where `H=m v∥²/2+μ|B|`. Every such birth has a guiding-centre solution for all positive and negative time, which stays in the interior of this spatial cylinder. To see there are genuine launches, at the origin choose either sign of `v∥` with `mv∥²/(2μ)=1/3`. By strictness and continuity an open neighborhood of these launches, including off-axis launches, works. Freezing `μ` gives positive volume in position and parallel velocity; allowing a small open interval of `μ>0` gives an open set in the corresponding enlarged birth coordinates.

**Proof.** Write `b=B/|B|`. The Littlejohn modified field is `B*=B+(m/q)v∥ curl b`. Since `curl B=0`, `curl b=∇(1/|B|)×B` is toroidal and `b·B*=|B|`. In the cylinder, `B_z≥7/8`, so the vector field is smooth on a neighborhood of its closure for bounded parallel velocity. The meridional projection of the spatial velocity is `v∥ b`: both the correction in `B*` and the magnetic-gradient drift are toroidal. The parallel equation reduces to `m v̇∥=−μ b·∇|B|`. Therefore `Ψ` is constant along the full guiding centre, and differentiating `H` gives zero. These formulas extend across the axis by smoothness. [Vacuum spatial velocity](../../../PlasmaLean/Theory/Kinetic/LabelDrift.lean) · [Vacuum parallel equation](../../../PlasmaLean/Theory/Kinetic/VacuumParallel.lean)

On the side `r=1/2` one has `Ψ≥15/128>1/10`. On the caps `|z|=1` one has `|B|≥B_z≥15/8>3/2`. The first invariant excludes the side, and energy positivity excludes both caps. The initial data therefore lie in the interior. At fixed initial values, the allowed states inside the closed cylinder form a compact subset of its interior with bounded `|v∥|`. Smooth ODE continuation in both time directions completes the proof. The core selection matters: the term `−r⁴/8` allows other points at large radius to satisfy `Ψ<1/10` outside the chosen cylinder.

**The two mirrors are regular.** Put `u=r², s=z²`. On the core branch, holding `Ψ` fixed gives `du/ds=−u/B_z`. One has

\[
 |B|²=(1+s)²-u+u²/4,\qquad
 \frac{d|B|²}{ds}=2(1+s)+(1-u/2)u/B_z>0 .
\]

For every allowed `Ψ≥0` the same root continues for `0≤s≤1`, since `∂Ψ/∂u=B_z/2>0`, `Ψ(0,s)=0`, and `Ψ(1/4,s)>1/10`. At the midplane `|B|=1-u/2≤1`; at the caps it exceeds the allowed mirror height. Consequently the energy determines exactly two mirror positions `z=±z_m` in the tube, simple since `0<z_m<1`. The field-line arclength and the axial coordinate are regular relative to one another as `B_z>0`. The transit-time singularity is proportional to the inverse square root of distance to a mirror, which is integrable, and the parallel force there is nonzero. These are actual repeated bounces in the model.

The cylinder is a spatial bottle. Its magnetic field lines pass through its ends, and a positive regular `Ψ` level within the cylinder is a side surface with two boundary circles. This example supplies an all-time **particle** result and a rejection fixture for confusing mirror confinement with an embedded family of magnetic tori. Closing the ends by identification would require the field and its derivatives to agree across the seam; the displayed polynomial already changes the sign of `B_r` between them.

## Seed 2. A helical vacuum field with an exact symmetry charge

On a straight flat periodic cylinder `z mod L=2π/k`, with `k,B₀>0`, take

\[
 Φ=B₀z+(4a/k²) I_2(kr)\cos(2θ-kz).
\]

Here `I₂` is the modified Bessel function regular at zero. Its differential equation gives `ΔΦ=0`, and `I₂(kr)=k²r²/8+O(r⁴)` gives smoothness on axis. The differential of this multivalued potential is single-valued. The Killing generator `K=∂z+(k/2)∂θ` preserves the field and satisfies `B·K=B₀`. The circle it generates has period `2L` on generic points. The magnetic flux two-form is invariant. Its contraction with `K` is closed, and its period on the axis vanishes because `B,K` are parallel there. Thus `B×K=∇ψ` for a single-valued function on a small solid tube.

Let `ω=k/2`, let `J` be the positive quarter-turn on the transverse plane, and put `A(z)=R(ωz) diag(1,−1) R(−ωz)`. The transverse Hessian of `ψ` on the axis is `−B₀ω Id−a J A(z)`. Its eigenvalues are `−B₀ω±a`, giving nested nearby flux tubes for `|a|<B₀ω`. The linear transverse field-line equation with clock `z` is `x′=(a/B₀)A(z)x`. In rotating coordinates its constant matrix is `(a/B₀)diag(1,−1)−ωJ`, whose square is `((a/B₀)²−ω²)Id`. Over one pitch the lab frame contributes a half-turn. The rotation number of this linearization on the branch continuous from zero is

\[
 ν=\tfrac12\big(1-\sqrt{1-(2a/(B₀k))²}\big).
\]

For `B₀=1, k=2, a=1/2` it equals `(2−√3)/4`. This is an exact small-radius benchmark. Helical multipoles as sources of transform are classical. [Spitzer](https://pubs.aip.org/aip/pfl/article-abstract/1/4/253/941214/The-Stellarator-Concept)

In the same static Littlejohn model the symmetry preserves the phase-space Lagrangian. To check the charge, choose a vector potential one-form on the tube and average it over the compact helical action, preserving its differential. For this gauge `d(A_pot(K))=−i_K dA_pot=−dψ`. Noether conservation gives `−qψ + m v∥ B₀/|B|` up to a constant. On a regular compact tube with `|B|≥b₀>0` and `|v∥|≤V`, the flux excursion up to first exit is at most `2mVB₀/(|q|b₀)`. A strict flux gap to both faces larger than this bound promotes it to an all-time bound by first exit and ODE continuation. Whether a desired trapped birth population fits the gap must be checked separately. [Burby, Kallinikos and MacKay](https://arxiv.org/abs/1912.06468)

**Proposed Euclidean transfer.** Take a small smooth helical flux level as side boundary, repeat `N` periods, and bend around a Euclidean circle of radius `R=N/k`. In Cartesian cross-section coordinates `x,y` and centreline arclength `z`, the induced metric is `dx²+dy²+(1+x/R)² dz²`. Its relative distortion on `|x|≤ρ` is of order `ρ/R`. Discrete rotation permits the harmonic comparison on a single periodic cell. Pull back the Euclidean metric, solve for its normalized tangent harmonic field, and compare it to the cylinder seed in the same cell. The weak-form energy estimate bounds the difference of the one-forms in `L²` by the norm of the difference of their elliptic coefficient matrices times the seed norm and the inverse coercivity constant. A uniform interior `C¹` bound, a physical quantitative radius gap for a stated population, and the drift of the seed charge along the bent field are the open transfer estimates. On a compact regular band with a proved charge residual `≤ε`, time `T` costs `εT` in addition to endpoint momentum corrections.

The helical tube lives in a flat quotient with translational holonomy. Bending it produces an actual bounded Euclidean domain and changes the vacuum solution. Continuous helical symmetry is lost in general. The proposed perturbative construction addresses a family of domains selected from a seed; it leaves the prescribed-domain strong-QS problem in §§3.4, 8–9 of the handoff open. The handoff also explains why replacing the physical metric by a circle-invariant one forces an unhelpful pure toroidal field on a bounded rotationally invariant solid torus (§6.1), and why the canonical conformal four-dimensional Kähler lift fails its integrability test (§6.2). Its affine minitwistor proposal retains additive longitudinal monodromy. The reverse projections above supply independent, directly testable conditions on auxiliary maps and metrics. [Complex-geometry handoff](../../../sources/complex_geometry_handoff.pdf) · [Constantin, Drivas and Ginsberg on metric deformation and forced equilibria](https://arxiv.org/abs/2009.08860)
