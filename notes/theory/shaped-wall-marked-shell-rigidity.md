# A finite stack of pressure steps on the original magnetic surfaces

| Field | Value |
| --- | --- |
| ID | N-248 |
| Kind | Obstruction and formalization |
| Addresses | G-4, G-8, Q-20 |
| Depends on | N-220 magnetic twist and marked surfaces, N-236 annular harmonic-field and Fourier row reduction |
| Dependency requirement | Current-free bulk regions, magnetic boundaries inherited from the same guide, free sheets with constant regional pressures and a current-free gap all the way to the magnetic outer wall |
| Produces | A finite-stack rank obstruction, a uniform limiting test on the whole band from 15/32 to 17/32, and a generic-radius extension |
| Difficulty | Moderate. The thin-shell Neumann response requires cancellation before bounding the determinant. |
| Status | Physical reduction and the measure statement proved below; induction from measured modes formalized |
| Lean evidence | PlasmaLean.Equilibrium.MarkedShellRigidity |
| Audit evidence | Standalone warning-strict check and standard axioms |
| Last updated | 2026-12-10 |

**No finite subdivision into magnetic guide surfaces across the two original marks can carry a pressure staircase within the following family.** Fix any finite set of distinct limiting inner radii in \([15/32,17/32]\), with an actual smoothly converging N-220 invariant torus for each and the original vessel as the last outer boundary. For all sufficiently small positive wall amplitudes for these fixed choices, arbitrary harmonic regional fields and unbounded sheet currents still give zero pressure jump on every interface. An exact interval certificate covers every possible next outer radius \(b\in[a,1]\). KAM supplies the invariant tori in particular for every fixed eligible Diophantine choice in the certified twist collars. No numerical pressure cutoff is needed.

## The measured shell condition

Fix a finite stack of disjoint magnetic tori of the original filled guide \(H\) inside the N-220 wall, ordered from the axis out. Each region has an isotropic constant pressure and harmonic magnetic field tangent on its boundaries. The sheets are free and transmit continuous normal total pressure. Toroidal and poloidal periods are arbitrary, and the sign or size of the core field is unrestricted. A prescribed traction from a mechanically supported conductor changes this problem.

Hodge theory gives the field \(cH\) in the central solid torus, and \(aH+bK\) in the next annulus, where \(K^\flat\) has meridional period \(2\pi\) and zero longitudinal period in the circular marking. At their interface the jump in squared field strength is
\[
  (a^2-c^2)|H|^2+2ab\,H\cdot K+b^2|K|^2=2\mu_0(p_{\rm in}-p_{\rm out}).
\]
Test against three zero-mean angular Fourier weights. If the three columns have rank three, all coefficients vanish, \(b=0,\ a^2=c^2\), and the pressure is unchanged. This uses no division by \(c\); a zero central field forces zero in the next shell as well. Repeating the test on each successive interface forces the same pressure everywhere and a signed multiple \(\pm cH\) in each region. A sign-reversal sheet may still carry surface current. If the last region is vacuum with zero material pressure, every regional pressure is zero. Currents beyond the last sheet can set its two periods but cannot change this conclusion within a source-free gap. [Two original interfaces and the Fourier row formulas](../reasoning/2026-12-10-shaped-wall-equilibrium/fixed-shell-rank.md)

## Dependence on both shell radii

Let \(a,b\) be the limiting round radii of an adjacent inner magnetic torus and the next outer magnetic boundary, in unit minor length. For a nonzero packet mode \((j,n)\), let \(U=U_j(n,r)>0\) be its normalized regular Bessel solution with \(U'>0\), and \(\lambda(r)=n^2+j^2/r^2\). The row below measures the first shape variations, divided by the mode's nonzero signed packet coefficient and \(U(a)\). With \(z=k(a)/U(a)\), where \(k\) is the poloidal harmonic field's Neumann potential amplitude, it is
\[
  \left(-2n,\quad j/a^2-nz,\quad 2jz/a^2-2U'(a)/(n a^3 U(a))\right).
\]
In the published reduction set \(t(r)=U(a)^2/[rU(r)U'(r)]\). The apparent zero divided by zero as \(b\downarrow a\) disappears because the Bessel equation gives
\[
 {d\over dr}\left[\int_a^r {U(a)^2\,dx\over xU(x)^2}+t(r)\right]
 =-{U(a)^2\lambda(r)\over rU'(r)^2}.
\]
Thus, for all \(0<a\le b\le1\), use
\[
 C=-\frac{j}{n}\frac{a+b}{a^2b^2}
     \left(\int_0^1\frac{U(a)^2\lambda(r)}{rU'(r)^2}\,dy\right)^{-1},
 \quad r=a+(b-a)y,\qquad z=-\frac j{na^2}-C\,\frac{U(a)}{aU'(a)} .
\]
The positive integrand has a real-analytic extension near every such pair. Compactness of \(0\le y\le1\) allows the integral to be differentiated or holomorphically extended on a smaller parameter neighborhood. In particular the resulting row is analytic even at a positive diagonal point. Taking \(b=a\) here describes the *limiting coefficient*, without positing a physical shell of zero width.

Use the triple \((1,1),(1,15),(2,2)\), whose packet coefficients are nonzero. Let \(\Delta(a,b)\) be the determinant of its three normalized rows. The already certified positive value at \((A_2,1)\) supplies a nonzero value on the boundary \(b=1\), and by continuity there are nonzero values on the open triangle. Hence \(\Delta\) is a nontrivial real-analytic function on that connected triangle and \(\Delta(a,1)\) is a nontrivial analytic function of \(a\). Their zero sets have respectively planar and linear Lebesgue measure zero and empty interior. For \(k\) free ordered radii \(a_1<\cdots<a_k<1\), the finite union of the adjacent-pair exceptions \(\Delta(a_i,a_{i+1})=0\) and the last exception \(\Delta(a_k,1)=0\) likewise has zero \(k\)-dimensional measure, by Fubini. A zero of this selected minor can still have rank three using another triple. [Mityagin, zero sets of real-analytic functions, Proposition 0](https://arxiv.org/abs/1512.07276) · [Original endpoint certificates](../reasoning/2026-12-10-shaped-wall-equilibrium/invariant-torus-sheet.md)

For the physical conclusion, fix the radius tuple first. In the compact interiors of the two N-220 twist collars the limiting map has strictly nonzero shear. The transform as a function of radius is a smooth local diffeomorphism there. For any fixed Diophantine exponent above the one-dimensional threshold, almost every limiting transform is Diophantine with some positive constant; pulling back by the twist and using Fubini preserves this full-measure assertion for finitely many radii. The fixed-frequency invariant-circle theorem gives the selected tori converging to those radii in the required smooth norms on each sufficiently small device. Finite separation ensures their order. Taking the minimum of finitely many individual thresholds and using first-variation convergence makes every selected physical three-row matrix invertible. **For almost every fixed finite ordered tuple in these twist collars, all sufficiently small positive amplitudes therefore exclude a nonzero pressure staircase on those actual guide surfaces.** At any other proposed radii the algebraic obstruction is conditional on existence and convergence of the guide tori with the required regularity. The claim selects radii before amplitude; it supplies no common amplitude threshold for all tuples, no assertion that almost every geometric radius is an actual surface at a fixed amplitude, and no bound for a growing number of layers. [Full-turn twist and fixed-frequency KAM argument, N-220 §3](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## A direct test across the full marked band

The following strict enclosures hold for *every* \(b\in[a,1]\), with the inner limiting radius \(a\) in the indicated set. The values are dimensionless determinants of the three normalized limiting rows.

| Inner limiting radius | Lower bound | Upper bound |
| --- | ---:| ---:|
| Original \(A_1\) | 1323 | 2618 |
| Original \(A_2\) | 884 | 1586 |
| Entire inner collar \([15/32,31/64]\) | 163 | 4219 |
| Between the collars \([31/64,33/64]\) | 235 | 3514 |
| Entire outer collar \([33/64,17/32]\) | 291 | 2485 |

There are **no determinant exceptions** in the whole marked band. In particular, putting further free sheets outside either original pressure edge cannot transmit a pressure jump at that edge if its interior field is proportional to \(H\) and the next boundary is an original guide surface at a fixed larger limiting radius. The leading determinant stays positive all the way to the diagonal, but passing to a physical simultaneous limit \(b-a\to0\) with \(\epsilon\) would additionally require thin-annulus bounds on the Neumann shape remainder. Keeping the outer boundary on an invariant torus of the *new exterior field*, allowing a supported conductor to transmit force, putting currents in the bulk or moving the free plasma interface changes the measured rows. In particular the N-238 positive branch adds a supported winding and a compatible nearby conducting liner and falls outside this exclusion. Its two original plasma-side transforms remain those of the harmonic guide. The aspect-ratio floor for the N-220 wall is a separate geometric bound; a low aspect ratio is not imposed by C1–C5. [Tilted sheet construction](shaped-wall-tilted-sheet.md) · [Aspect ratio calculation](shaped-wall-size-bound.md) · [Contract criteria](../formalization/00-model-contracts.md)

In Lean, **propagate** verifies the one-interface inference allowing different inner and outer poloidal harmonic representatives. **finite_stack** proves the induction over any fixed number of interfaces with measured nonsingular matrices. The Bessel reduction, KAM passage and zero-set theorem are manuscript arguments. The bounds in the table were checked by the rational-arithmetic replay below. [Lean source](../../PlasmaLean/Theory/Equilibrium/MarkedShellRigidity.lean)

**Cost of moving one free edge.** For a single fixed pair with positive limiting gap, the N-236 dual estimate gives a pressure residual at least \(c_{a,b}\epsilon|\Delta p|\) on the original edge, even after optimizing both periods. Suppose a nearby candidate has the same prescribed jump, source-free bulk, and reference-period and trace bounds that give \(C^0\) errors at most \(L\delta B_*\) in both one-sided fields after pulling them back to the original edge. Here \(\delta\) is a dimensionless shape error, \(B_*\) bounds both reference and candidate field strengths, and the reference fields are the harmonic representatives of the candidate's own periods on the original domains. Then the magnetic-pressure jump changes by at most \(2L\delta B_*^2/\mu_0\), by the difference of two squares on each side. Exact balance consequently requires \(\delta\ge c_{a,b}\epsilon\mu_0|\Delta p|/(2L B_*^2)\). Smooth Neumann dependence on fixed separated one-cell domains provides such a Lipschitz comparison for a bounded set of periods and sufficiently small smooth periodic shape changes. This conditional estimate allows displaced solutions and gives no uniform \(L\) as shell widths shrink. [Dual pressure residual](shaped-wall-invariant-sheet.md)

For a mesh cell \(k\) of the outer-radius interpolation, the mean of the positive integrand up to any point in that cell is a convex combination of the mean on the first \(k\) complete cells and the mean on its partial cell. The latter has weight at most \(1/(k+1)\). The original radial routine uses a positive Bessel series with a rigorous tail. For the two-dimensional sweep, monotonicity of \(U'\) lets adjacent boxes reuse endpoint enclosures. Run from the repository root; interval endpoints have a common positive dyadic scale.

[Run the standalone exact interval checker](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/marked_shell_rigidity.py) with Python 3. It verifies both original marks and every two-dimensional radius box in the stated bands.
