# Thermal transport with a fixed rate

## Question and scope

Research seed from Paper B. Track the change of a scalar height \(\chi(X)\) during a thermal history with births and deaths. Can the field reduce **transverse** displacement at a prescribed rate?

A charged particle in a uniform magnetic field circles its field line. Scattering changes its direction and therefore the centre of that circle. In a device it matters whether the new centre stays on the same side of a magnetic surface.

## Objects

Use `Gross.Tree.Kinetic.Covariant D y i Q` and `occupied D y i 0 10`. The measure \(Q\) counts histories, including later births. The first and last states record the active interval. Use `SI.speed i p`, `Collar.coupling i` and `frequency y i z`. On the inverse cube law the last expression is \(\alpha_i/|p|^3\) for \(p\ne0\). A rate on a fixed momentum sphere and the coefficient \(\alpha_i\) have different units.

For a smooth real height and smooth vector correction \(F(x)\) test \(\chi(X)+p\cdot F(X)\). The existing `Orbit.Magnetic.moment` has drift \(\dot p_{\rm drift}\cdot F+p\cdot DF\,v\) and angular coefficients \((e_j\times p)\cdot F\). Seek a bound retaining the electric field, alignment, geometry, angular variance and endpoint correction. Keep errors when the field or momentum changes. A scalar varying along the field need not give a transverse bound.

Benchmark the local coefficient at a thermal deuteron speed with a prescribed direction decay. The experiment tests a term in an estimate. Its numbers do not set the collisionality of the installation.
