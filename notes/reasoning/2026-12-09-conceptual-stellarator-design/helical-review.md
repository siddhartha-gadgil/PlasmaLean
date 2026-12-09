# Independent review of the two-harmonic vacuum mirror

**Result.** A second-order expansion of the straight one-cell field-line return gives a nonzero twist as well as elliptic rotation. This supplies a route to nested tori in the *same* bent Euclidean vacuum field. The local guiding-centre energy barrier uses a different calculation and survives bending independently. The claims below are analytic derivations. Five elementary coefficient and positivity lemmas have also passed the Lean kernel and axiom check. [Coefficient checks](lean/HelicalMirrorCheck.lean)

## Magnetic well

Work in the Euclidean cross-section with $z$ periodic modulo $2π$. Write $a=ε²/4$, and take the potential on the cover as

$$
Φ=z+a I_0(r)\sin z+
 ε[4I_2(r)\cos(2θ-z)+\tfrac12 I_2(2r)\cos(2θ-2z)].
$$

The modified Bessel equation gives harmonicity, and the power series give smoothness in $x,y$. On the axis $B_z=1+a\cos z$. At $z=π$ the two derivatives of the rotating quadrupole cancel in the transverse quadratic part of $B_z$. The isotropic contribution is $D_⊥² B_z=-aI/2$. The transverse field Jacobian is $ε\operatorname{diag}(-1/2,1/2)$. Thus at the central critical point the strength Hessian is diagonal with entries

$$
d_⊥=ε²/[4(1-ε²/4)]-ε²/8,\qquad d_⊥,\qquad d_z=ε²/4.
$$

All three are positive for $0<|ε|<2$. At $ε=1/2$ they are $17/480,17/480,1/16$. This explicit value establishes the local well. The small-parameter return-map result below is qualitative and supplies its own sufficiently small range.

## One-cell return and twist

Let $T=2π$, $f=\sum_{n=1,2}u_n(r)\cos(2θ-nz)$, where $u_1=4I_2(r)$ and $u_2=I_2(2r)/2$. Write $Φ=z+εf+ε²g$. The field line uses $z$ as a clock wherever $B_z>0$. Its first-order transverse polar velocity for one harmonic is
$$
v_r=u'_n\cos L,\qquad v_θ=-2u_n\sin L/r²,\qquad L=2θ-nz.
$$
Here $v_θ=dθ/dz$. At fixed initial coordinates, the coefficient of $ε²$ in the angular displacement divided by $T$ is the average of
$$
  r^{-2} g_θ-f_z v_θ+D_{(r,θ)}v_θ\int_0^z v(t)\,dt .
$$
The first term vanishes. Integration constants in the primitive of $v$ disappear since the derivative of each harmonic averages to zero. Products with different $n$ also disappear. The two relevant primitives within mode $n$ are $-u'_n\sin L/n$ and $-2u_n\cos L/(nr²)$. The radial component of the second-order displacement has zero mean by the same sine-cosine integrals. The angular component is the sum of
$$
 Ω_n(r)=\frac{n u_n²}{r²}
  +\frac1n\left(\frac{(u'_n)²}{r²}-\frac{2u_nu'_n}{r³}+\frac{4u_n²}{r⁴}\right).
$$
With $s=r²$, $u_n=r²v(s)$, this is $nsv²+(4v²+4svv'+4s²v'²)/n$. The Bessel series gives $v=c+cn²s/12+O(s²)$. Hence $Ω_n=4c²/n+2nc²r²+O(r⁴)$. For $c_1=1/2,c_2=1/4$, the sum is $9/8+(3/4)r²+O(r⁴)$.

The $z$-period map in Cartesian coordinates consequently has the jet
$$
P(X)=X+Tε²[9/8+(3/4)|X|²+O(|X|⁴)]JX+O_{C^4}(ε³),
$$
where $J(x,y)=(-y,x)$. For a fixed small transverse disk, smooth dependence of the finite-time ODE on initial conditions and $ε$ gives the remainder estimate. The analytic Cartesian equations and the removable polar expressions justify taking derivatives at the axis. The invariant section measure is $B_z(x,y,0)\,dx\,dy$. Its density is even and $1+O(ε)$. For example, the coordinate change $(x,y)\mapsto(x,\int_0^y B_z(x,t,0)dt)$ is odd, flattens this density, and is $C^4$-close to the identity. Such a conjugation preserves the displayed coefficient at order $ε²$.

The central linearization is symplectic. Its determinant equals one, and $det(DP-I)=(9T/8)^2ε^4+O(ε^5)>0$ for sufficiently small $ε>0$, giving an elliptic angle $9Tε²/8+O(ε³)$. A symplectic linear change $I+O(ε)$ conjugates this linearization to a rigid rotation. The return commutes with $X\mapsto-X$, so there are no quadratic terms. In complex notation the leading cubic term is $i(3T/4)ε²|w|²w$. At cubic order a change of variables removes the nonresonant monomials and leaves the resonant projection unchanged. After division by the linear phase the angular coefficient per $|w|²$ is $3π ε²/2+O(ε³)$. Uniform normalization at arbitrary orders is unnecessary. Fix a sufficiently small positive $ε$ before any bending. Its nonzero rotation avoids roots of unity of orders one through four. The first nonzero Birkhoff coefficient then gives analytic invariant circles accumulating the axis by the invariant curve theorem. [Moser’s invariant curve theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=mat&option_lang=eng&paperid=236&wshow=paper) · [Rüssmann’s elliptic-map analysis](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/stability-of-elliptic-fixed-points-of-analytic-areapreserving-mappings-under-the-bruno-condition/D29E15156F2F5A518C6DF7A7ADB8EDA7)

## Bending and the two uses of the field

Take one such smooth invariant tube as side boundary and choose a smaller ball around its interior strength minimum. Bend $N$ identical cells onto the circle of radius $N$, yielding one-cell metric $dx²+dy²+(1+x/N)²dz²$. Carry the period of $dΦ$ on the one-cell quotient into the normalized harmonic Neumann problem. The potential difference is a periodic scalar with fixed zero mean. Uniform ellipticity and Neumann regularity on this fixed smooth domain give convergence of the harmonic fields on compact interiors in every finite derivative norm as $N\to\infty$. In a smaller disk, positivity of $B_z$ and ODE continuous dependence give $C^3$ convergence of the one-cell return. The straight fixed point continues by the implicit function theorem. Ellipticity, low-order nonresonance and the nonzero first Birkhoff coefficient persist. Small divisors from Birkhoff normalization are harmless in this step because $ε$ has already been fixed. Moser gives nested invariant circles accumulating the continued elliptic orbit. Suspending them through a cell and repeating the cells gives nested tori in one Euclidean field. On a circle the lifted rotation per full toroidal circuit is $N$ times the one-cell rotation in the untwisted bending frame. Choose the invariant circles sufficiently near the continued axis to retain a positive lower transform in that frame. The existence argument for nested *interior* circles does not require the bent boundary's own rotation to remain Diophantine.

On a fixed sufficiently small ball about the original minimum, the seed strength has a positive gap between an inner birth neighborhood and the ball boundary. $C^0$ convergence preserves that gap for all sufficiently large $N$, using a birth set and energy-to-moment interval fixed before bending. In the static Littlejohn vacuum model $H=mv_∥²/2+μ|B|$ is conserved. For $μ>0$, births in this interval can never cross the boundary. Nonvanishing field and bounded velocity there give continuation for all time. A slightly smaller birth population has two regular frozen mirrors by the positive axial second derivative and continuity at simple crossings. An all-orbit assertion about repeated actual reversals would need more than the energy argument. The transported certified set is local in space and energy. The proof gives no numerical thermal fraction, finite aspect ratio threshold, stability at finite pressure, or coil realization.

The [fixed-radii argument](fixed-radii.md) provides separated common-field tori before bending. Particle [recurrence](mirror-recurrence.md) and a [whole-device Maxwellian bound](thermal-scaling.md) supply the reversal and population results.
