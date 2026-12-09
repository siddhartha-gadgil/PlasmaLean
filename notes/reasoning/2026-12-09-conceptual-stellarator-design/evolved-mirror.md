# A degree-seven mirror obtained by recombination

The cubic magnetic bottle in the [auxiliary construction](auxiliary-candidates.md) has an exact radial flux and a positive open set of bounded guiding-centre orbits. We used it as a parent for a search over fields that preserve the vacuum equations and the same conserved quantities. This gives a direct test of whether recombination changes a physical observable.

## Fixed test and field family

Use normalized $m=\mu=1$, nonzero charge, cylinder $r\le 1/2,\ |z|\le1$, and the launch set $r<1/10,\ |z|<1/10,\ |v_\parallel|<3/2$. The spatial and velocity cuts precede the coefficient search. Nearby ranges of $m/\mu$ also work by strictness. The objective is a lower bound on $B_z$ over the two endcaps with $B_z>4/5$ throughout the cylinder. Within this experiment choose a unit on-axis field and a fixed quadratic axial mirror curvature. Write
\[
 \Phi=z+H_3+bH_5+cH_7,\qquad
 H_3=z^3/3-zr^2/2,\quad H_5=z^5/5-z^3r^2+3zr^4/8,\quad
 H_7=z^7/7-3z^5r^2/2+15z^3r^4/8-5zr^6/16.
\]
Each zonal polynomial is harmonic by the cylindrical Laplacian. The constraints on the two new coefficients are $b,c\in\frac18\mathbb Z,\ |b|+|c|\le1$. For $u=r^2,\ w=z^2$, the axial field is
\[
 B_z=1+w-u/2+b(w^2-3wu+3u^2/8)
       +c(w^3-15w^2u/2+45wu^2/8-5u^3/16).
\]
The exact radial flux is $\Psi(u,z)=\frac12\int_0^u B_z(v,z^2)\,dv$. Axisymmetry, regularity on the axis and $\operatorname{div}B=0$ give $B\cdot\nabla\Psi=0$. The field has no azimuthal component. Its vacuum drift is azimuthal in the static Littlejohn equations, so $\Psi$ and $H=v_\parallel^2/2+|B|$ are conserved along the actual guiding centre.

## Selection and certificate

We used mutations by one or two eighths of a coefficient, block crossover, and an archive of eight parents scored by the exact lower Bernstein bound on the whole face. The search made 82 distinct proposals. A separate enumeration checked its score against all 145 coefficient pairs satisfying the coefficient budget.

| Stage | $b$ | $c$ | Proved lower bound on endcap $B_z$ for the final candidate; rational scores for earlier stages |
| --- | ---: | ---: | ---: |
| Cubic parent | 0 | 0 | $15/8$ |
| Best seed | 1 | 0 | $275/128$ |
| Intermediate | $3/4$ | $-1/4$ | $9061/4096$ |
| Winner | $5/8$ | $-3/8$ | $18383/8192$ |

The winner's full-volume floor is $7303/8192$. Both of its lower bounds are attained at the rim, at the midplane and cap respectively. The Lean draft checks a tensor-product Bernstein expansion, its nonnegative coefficients and both corner equalities. The finite enumeration establishes optimality for the chosen coefficient grid and enclosure score only. [Search and exhaustive comparison](computations/evolve_bottle.py) · [Lean inequalities](lean/HarmonicBottle.lean)

## Does the improved score actually contain more particles?

Yes, for this auxiliary mirror and the specified model. On the entire launch box $|B|<11/10$. One way to verify this is to bound each monomial by absolute value for $r,|z|\le 1/10$ in $\partial_z\Phi$ and $\partial_r\Phi$. The result is $|B_z|<1.016,\ |B_r|<0.011$, hence $|B|\le |B_z|+|B_r|<11/10$. Therefore $H<11/10+9/8=89/40<18383/8192$, excluding cap hits. Initially $\Psi<(11/10)(1/100)/2=11/2000$. At the side $\Psi\ge(7303/8192)/8>1/10$, excluding side hits. Positive $B_z$ prevents a field zero. Fixed energy bounds $|v_\parallel|$, and compact containment and smoothness of the vacuum Littlejohn vector field give a global solution. The inequalities in the Lean file concern $B_z$. The invariant and ODE argument here is informal.

The improvement has a physical negative control. On the axis of the cubic parent $|B|=1+z^2$. A birth at $z=0$ with $\sqrt2<|v_\parallel|<3/2$ has $H>2$ and crosses an endcap. Its crossing is transverse. By continuous dependence, nearby off-axis births in the same prescribed box escape under the parent as well. The winner retains every birth in that box. This is a strict gain in retained phase-space volume under any birth density positive on these open sets. The observable is staying in a specified spatial cylinder. Confinement in this bottle supplies neither a toroidal flux-surface family nor a finite-pressure equilibrium.
