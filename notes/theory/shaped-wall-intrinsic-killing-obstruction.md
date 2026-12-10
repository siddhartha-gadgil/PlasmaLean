# The shaped wall has no local intrinsic Killing field

| Field | Value |
| --- | --- |
| ID | N-372 |
| Kind | Geometric obstruction and kinetic application |
| Addresses | G-1, G-2, G-8, Q-22, Q-39. Which rotating wall distributions can survive a finite operating interval? |
| Depends on | N-220 for the analytic wall and its finite packet, N-367 for smooth grazing transport, N-369 for rotated material templates and the incidence test |
| Dependency requirement | The actual one-cell wall graph and its derivative bounds, the classical collisionless specular trace, and the neutral-mixture wall law when converting isotropy to power |
| Produces | An intrinsic curvature certificate, a local single-template exclusion without an angular-degree bound, and a test for two species maintaining the same grazing profile |
| Difficulty | Moderate. The surface symmetry and the kinetic separation both have to hold locally. |
| Status | Complete mathematical proofs below. The packet intervals are reproducible exact outward bounds. Lean checks the frequency arithmetic, curvature-gradient linear algebra and transport identities. |
| Lean evidence | [IntrinsicWallKilling.lean](../../PlasmaLean/Design/IntrinsicWallKilling.lean) |
| Last updated | 11 December 2026 |

Every sufficiently weak member of the N-220 shaped-wall family has a material surface with **no nonzero local intrinsic Killing vector field**, even on a small open patch. Consequently a smooth collisionless shell whose grazing trace remains even under momentum reversal cannot display a single nonconstant rotated tangent-axis profile at any time in that interval, if its shape comes from a fixed countable collection and its local amplitude is free. These conclusions use neither an infinite operating time nor a bound on angular harmonic degree. The symmetry of the full distribution at one isolated launch does not impose the time hypothesis. [Actual N-220 geometry](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Grazing kinetic equation](shaped-wall-angular-degree.md) · [Rotated material templates](shaped-wall-rotation-orbits.md)

## Two independent invariants of the actual surface

Use one-cell coordinates \((\theta,s)\) and put the minor-length unit equal to one. The graph is \(r=1+\epsilon h+\epsilon^2 k\); the bending parameter \(1/N=O(\epsilon^2)\). Derivatives of every specified finite order of the metric and the graph admit the same expansion on the compact one-cell quotient. For the outward-normal shape operator \(S(X)=\nabla_X n\), in the limiting orthonormal meridional and longitudinal frame the meridional entry is \(1+O(\epsilon)\), the mixed entry is \(O(\epsilon)\), and the longitudinal entry is \(-\epsilon h_{ss}+O(\epsilon^2)\). The derivative of the base normal along the straight cylinder generator is zero. Thus, for the induced metric \(g\) and its Gaussian curvature \(K\),

\[
g^{-1}=I+O_{C^1}(\epsilon),\qquad K=\epsilon F+O_{C^2}(\epsilon^2),\qquad F=-h_{ss}.
\]

It follows in these coordinates that

\[
dK\wedge d|\nabla_g K|_g^2
  =\epsilon^3\,dF\wedge d|\nabla F|^2+O_{C^0}(\epsilon^4).
\]

The gradient on the right is for the limiting flat one-cell metric. Repeating the cell and dilating the entire device by any positive constant preserve whether this wedge is zero. [Graph and bending metric](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [One-cell wall frame](shaped-wall-gyrotropic-wall-compatibility.md)

Write the complex Fourier coefficients of \(F\) as \(F_i\) in the basis \(e^{i(i_1\theta+i_2s)}\). The contribution of an ordered triple \((i,j,k)\) to the coefficient of the flat wedge relative to \(d\theta\wedge ds\) is \(\det(i,j+k)(j\cdot k)F_iF_jF_k\). Indeed the gradient square contributes \(-(j\cdot k)F_jF_k\), and the remaining two differentiations supply the second minus sign. Set \(a=(2,-26)\), \(b=(2,-24)\). The largest first frequency in the packet is two. Reaching \(2a+b=(6,-76)\) therefore uses three modes with first frequency two. Their second frequencies are negative even integers of magnitude at most 26. Their absolute half-frequencies must sum to 38 and be at most 13 each. The three permutations of \((a,a,b)\) are the only possibilities. Their combined coefficient is

\[
2\det(a,b)(a\cdot b-|a|^2) F_a^2 F_b=-416 F_a^2F_b.
\]

For a potential mode \(c_{2,n} U_{2,n}(r)\sin(2\theta-ns)\), the prescribed wall primitive is \(c_{2,n}U'_{2,n}(1)\cos(2\theta-ns)/n\). Hence \(F_{(2,-n)}=n c_{2,n} U'_{2,n}(1)/2\), including the factor one-half from cosine to complex coefficients. In the N-220 [computations directory](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py), the existing integer-bound routine reproduces both full paired intervals with the following code. `device_coefficients` already includes the device amplitude factor. `radial_values` returns the radial value and its derivative, in that order.

```python
from fractions import Fraction
import finite_packet as packet

coefficients, _ = packet.device_coefficients()
denominator = 2 * packet.SCALE
for n, lower, upper in [(24, -24780836332, -24780836331),
                        (26,   9046442889,   9046442890)]:
    _, radial_derivative = packet.radial_values(2, n, Fraction(1))
    enclosure = (coefficients[2, n] * radial_derivative).times_nonnegative_integer(n)
    assert lower * denominator < enclosure.lo <= enclosure.hi < upper * denominator
```

In particular the leading wedge coefficient exceeds \(8\times10^{32}\). Its nonvanishing persists for all sufficiently small positive \(\epsilon\) because the error in that fixed Fourier coefficient is \(O(\epsilon^4)\). The argument supplies no numerical shaping threshold. The actual wall is a connected real-analytic surface, so the nonzero set of its analytic wedge is open and dense. Any local Killing field preserves \(K\) and \(|\nabla_g K|_g^2\) under its local flow. Wherever the differentials are independent, their common kernel in the two-dimensional tangent plane is zero. Continuity makes the field zero on its entire domain. The argument concerns **intrinsic** isometries of the surface and works without extending them to the surrounding gas. [Finite-packet evidence](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Related ambient symmetry computation](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md)

## What a single rotated profile would have to preserve

Fix a species and a shell of positive mechanical momentum magnitude. Let \(h(t,x,v)\) be its grazing distribution on the unit tangent bundle of an open material patch. The physical speed \(V>0\) is constant on the shell. Assume a fixed wall, a classical smooth specular trace, zero electric field there, tangent magnetic field, and zero net kinetic source at grazing. The Lorentz force at grazing is normal, and reflection makes the derivative in that angular direction vanish. The gas-side streaming equation at grazing reads \(\partial_t h+V Xh=0\), where \(X\) generates the intrinsic geodesic flow. If \(h(t,x,-v)=h(t,x,v)\) in a positive-length time interval, its time derivative is even and \(Xh\) is odd. Evaluation at both directions gives \(\partial_t h=Xh=0\) locally. Endpoint data inherit \(Xh=0\) when the first spatial derivatives extend continuously there. No assumption on the time behavior of the gas away from the material grazing set is involved. [Derivation of grazing transport](shaped-wall-angular-degree.md)

At a single time of this history suppose, on a small patch, that

\[
h(x,v)=w(x)F(\langle v,a(x)\rangle),\qquad w>0,
\]

with a fixed smooth angular profile \(F\) on \([-1,1]\) and a unit tangent director \(a\). The profile may vanish on parts of the shell. First assume the local director and weight are smooth. Put \(b=Ja\) for the positively oriented orthogonal unit vector, and write \(v=ya+zb\), \(\nabla_a a=A b\), \(\nabla_b a=B b\). Geodesic differentiation gives \(X\langle v,a\rangle=z(y A+z B)\). Adding and subtracting \(Xh=0\) at the two signs of \(z=\sqrt{1-y^2}\) gives, throughout \(-1<y<1\),

\[
y (\partial_a\log w) F+B(1-y^2)F'=0,\qquad
(\partial_b\log w)F+A yF'=0.
\]

If \(A\ne0\) anywhere, evaluate the second equation at that point. It has constant coefficients in the equation \(yF'=\lambda F\). On each of the two open half-intervals its solutions are multiples of \(|y|^\lambda\). Smoothness through zero forces a nonzero smooth solution to be \(c y^m\) with a nonnegative integer \(m\). Indeed the first nonvanishing Taylor term must have degree \(\lambda\), and a nonzero one-sided power cannot be flat at zero. The coefficients from the two half-intervals agree after accounting for the sign of \(y^m\). For a nonnegative profile or a reversal-even profile, \(m\) is even. If \(B\ne0\) anywhere, the first equation gives \(F=c(1-y^2)^k\) throughout the open interval. Smoothness of \(F\) at the endpoints gives a nonnegative integer \(k\), and continuity fixes the endpoint values. The zero solution is allowed in each case. If \(A=B=0\) throughout the patch, \(a\) is a nonzero parallel vector field, hence a local Killing field.

Each nonconstant power is impossible on this surface. For \(F=c y^m\), let \(Z=w^{1/m}a\). For \(F=c(1-y^2)^k\) use \(Z=w^{1/(2k)}b\), since \(1-y^2=\langle v,b\rangle^2\) at grazing. In either case \(h=c\langle Z,v\rangle^d\) for a positive integer \(d\). The identity \(Xh=0\) gives \(\langle\nabla_v Z,v\rangle=0\) wherever \(\langle Z,v\rangle\ne0\), then on the whole unit circle by continuity. Polarization gives the Killing equation. Each \(Z\) is nonzero on its open domain, contradicting the intrinsic curvature test. Thus a nonzero grazing profile of the stated form must be constant in angle, and \(Xh=0\) also makes the resulting radial amplitude spatially constant on each connected patch. A momentum-zero shell carries zero scalar kinetic pressure. An identically zero shell or vanishing local weight requires no division.

## Variable labels, two species and operating power

For an actual smooth nonnegative trace, the same result holds when at each wall point **one** profile from a fixed countable collection is selected and rotated, with any scalar amplitude. Restrict to a connected coordinate disk on which the grazing profile is nonconstant and fix a smooth orthonormal frame. Its positive tangent-circle average normalizes the profile. The map to \(C(S^1)/SO(2)\), with the minimum uniform distance over rotations, is continuous. This orbit space is metric because the rotation group is compact. Its image is countable by the profile prescription and connected by continuity, and so consists of one point. In a metric space distance from one endpoint of a connected set containing two distinct points would cover a real interval. A nonzero positive-order Fourier coefficient of the chosen nonconstant profile locally recovers a smooth rotation angle from the phase of that coefficient divided by its order. Distinct branches differ by finitely many rotations. Shrinking the disk and fixing a branch at its center gives a smooth lift of the orbit: the other inequivalent branch profiles are finitely many positive distances from the selected one. The tangent-circle average recovers the smooth positive amplitude. The preceding argument now applies. The construction uses no continuity of the original labels or director choices.

At a point with a full shell law \(wF(\omega\cdot a)\) about a *tangent* axis, its grazing restriction already samples all \(-1\le \omega\cdot a\le1\). Thus angular constancy at grazing forces full-shell isotropy there, including where the whole tangent circle has zero weight. If every pressure-bearing shell obeys these assumptions, then \(P_{nn}=p\) at the wall. At operating points with \(p\ge429000\) Pa the neutral-mixture one-way-power bound exceeds \(104\) MW/m², in conflict with the \(600\) W/m² area cap if such points occupy at least \(5.77\times10^{-6}\) of the wall. Each shell and species may have its own fixed countable profile bank. An arbitrary superposition of rotated profiles need not be a single rotated profile after normalization. The result applies to a sum when it meets the same hypothesis, or to components individually when each is separately transported. A freely varying angular shape, an independent spatially varying additive pedestal, an untracked source, or a trace with nonpersistent reversal do not meet the single-profile argument. [Neutral-mixture assumptions and area estimate](shaped-wall-rotation-orbits.md)

There is also an application without reversal symmetry. If two source-free grazing laws at the same positive momentum have a fixed nonzero proportionality throughout an open interval and their physical speeds differ, their equations, after dividing out the constant, read \(\partial_t h+V_1 Xh=\partial_t h+V_2 Xh=0\). Subtraction gives \(Xh=\partial_t h=0\). The conclusion for any nonnegative single profile follows and even a signed odd monomial would yield a forbidden local Killing field by the power argument above. If \(h_e=2h_D\) is prescribed only at launch, their first relative time derivative is \(-2(V_e-V_D)Xh_D\) there. For the N-369 repaired two-lobe preparation, on an occupied energetic shell the grazing function depends only on the normal and the tangent direction, has finite positive angular degree, and has a nonzero top harmonic at a normal with just one active lobe. N-369's leading-harmonic zero on the sphere of normals excludes \(Xh_D\equiv0\). Exact species pairing therefore already fails to first order somewhere on the material surface in **any** smooth source-free continuation from those data. This test for two lobes uses the N-369 topological argument. [Two rotation families and grazing modes](shaped-wall-rotation-orbits.md)

## Evidence boundary

`packet_triple`, `packet_wedge_multiplier` and `packet_wedge_lower` verify the integer frequency selection, signed three-term multiplier and conditional numerical lower bound. `invariant_direction_zero`, `persistent_even_grazing`, `paired_speed_grazing`, `director_equations` and `projected_power_rate` check the local linear algebra and separation steps. `countable_shape_rigidity` proves the connected countable image in the metric orbit space has at most one member. The wall expansion, analytic continuation, transport reduction, profile ODE classification and recovery of the local director are manuscript proofs. The integer interval assertions above use the existing N-220 checker. The class excluded here still permits unrestricted changes of shell occupancy away from grazing. It supplies no classification of general pressure-carrying mixtures or a verdict on stellarators in other geometries. [Lean module](../../PlasmaLean/Design/IntrinsicWallKilling.lean)
