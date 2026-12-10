# A pressure variation at zero net toroidal sheet current

Let a smooth separating magnetic torus of the N-220 vacuum field \(H\) bound a core and an exterior shell inside the given wall. Assume that on the interface the nonzero field is a smooth positive time change of a Diophantine linear field on a two-torus, at sufficient differentiability for the losses below. Fix the wall. This calculation permits a first-order change in the difference of the two *longitudinal* periods. Both meridional periods stay zero. It gives a pressure jump to first order in an independent parameter at a fixed nonzero wall amplitude.

Write \(n\) towards the shell. With the same base field on both sides and radial displacement \(t\eta n\), the Eulerian variations are \(c_\pm H+\nabla u_\pm\). Closedness and the period choices give this decomposition, and harmonicity gives the Neumann equations. Tangency differentiated on the interface gives \(\partial_n u_\pm=g=\operatorname{div}_S(\eta H)\); here \(\partial_n(H\cdot n)=-\operatorname{div}_S H\) follows from divergence freeness. The outer wall has zero Neumann variation. Let \(N=N_{\rm core}+N_{\rm shell}\) be the sum of the two outward Neumann-to-Dirichlet operators at the shared surface. They act on mean-zero data with potential traces modulo constants. The shell outward normal points towards the core. Thus \(u_- -u_+=Ng\) on the interface modulo constants.

Let \(d=p'_--p'_+\) be the desired first pressure jump. Evaluation on the moved surface gives identical geometric terms from the two original fields. Differentiating continuity of total pressure yields

\[
 H\cdot\nabla_S w=(c_+-c_-)|H|^2-\mu_0 d,\qquad w=Ng .
\]

Write the tangential field in linearizing angles as \(H=vD\), \(D=\iota\partial_\theta+\partial_\zeta\), \(v>0\), with surface area \(J\,d\theta d\zeta\). Denote by \(\langle\cdot\rangle_v\) the normalized mean with weight \(1/v\). Solvability requires and is ensured by

\[
 c_+-c_-=\frac{\mu_0 d}{\langle |H|^2\rangle_v}.
\]

Solve for \(w\) by zero-mean Fourier inversion of \(D\) after division by \(v\). The operator \(N\) is positive and elliptic of order minus one on the quotient: its energy pairing sums the two Dirichlet energies, its principal symbol is \(2/|\xi|_S\), and the nullspace on mean-zero data vanishes. Its self-adjoint Fredholm alternative therefore gives \(g=N^{-1}w\) with zero surface mean. The second cohomological equation is \(D(Jv\eta)=Jg\), whose right side has zero angular mean. This determines \(\eta\) up to a multiple of \(1/(Jv)\). At finite regularity the two inversions of \(D\) cost derivatives controlled by the Diophantine exponent. One may use N-220 at any fixed sufficiently high regularity. [Steklov operator and symbol](https://doi.org/10.4171/JST/399)

For a fixed such torus, use the actual displaced graph and its exact harmonic representatives with the indicated linear period variation. Taylor's theorem for the fixed-cell Neumann pullback gives pointwise jump residual \(O(t^2)\) in a lower fixed norm. Both bulk fields are exactly harmonic and divergence-free and the meridional period is exactly zero. The constants can depend on the chosen field, torus and its rotation in the cell. Small divisors and the degenerate principal symbol at the equal-field base prevent this argument alone from providing an exact nonlinear continuation. A fixed exterior longitudinal period can be enforced by taking \(c_+=0\).

**An exact topological obstruction.** If the two tangent harmonic one-forms have the same periods on both generators of the *moving* interface, their difference restricts to the differential of a single-valued function there. At an extremum the tangential traces coincide. A constant total-pressure jump then forces equality of the two gas pressures. This proves that a pressure step supported by vacuum bulk with zero meridional current must change the longitudinal period across the interface. It does not require a perturbation or a prescribed flux surface.
