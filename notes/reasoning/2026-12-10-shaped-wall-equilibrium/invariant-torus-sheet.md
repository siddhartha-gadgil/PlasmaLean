# One pressure sheet on an existing N-220 invariant torus

Choose either designated Diophantine torus, retain the original rigid wall, and put one static pressure sheet on that fixed surface. Curl-free fields in the two bulk regions cannot support a nonzero pressure jump for sufficiently small positive N-220 amplitude, even with independent guide periods and arbitrary net toroidal current. The zero-current result follows from an earlier harmonic-period argument. The direct annulus from the **inner** designated torus to the wall requires a different Neumann calculation from the previous three-region partition. Its newly checked normalized determinant lies in \([1364,1672]\).

## Periods and the optimal zero-current mismatch

Let \(\Sigma\) bound a solid torus \(U\) in the physical vessel \(D\), with \(A=D\setminus\overline U\) diffeomorphic in its interior to \(T^2\times(0,1)\). The N-220 graph tori have this topology. Assume both field traces are tangent, the bulk fields are smooth, curl-free and divergence-free, pressures are constants \(p_-,p_+\), and the sheet carries no independent material stress. The original filled guide \(H\) is tangent to \(\Sigma\), has nonzero longitudinal period and vanishing meridional period. In \(A\) choose its second tangent harmonic field \(K\) with meridional period \(2\pi\) and longitudinal period zero in the original marking. With lengths in metres \(K\) has units \(\mathrm m^{-1}\).

Harmonic representatives of prescribed periods are unique. A difference with zero periods is the gradient of a single-valued harmonic potential with homogeneous Neumann data, so its Dirichlet energy vanishes. To obtain \(K\), correct any closed representative of the required periods by a single-valued Neumann potential; compatibility follows by the divergence theorem. Counting the one independent core period and the two annular periods gives

\[
 B_-=aH,\qquad B_+=bH+cK,\qquad c=\mu_0 I_{\rm tor}/(2\pi).
\]

Here Ampère's law measures the current crossing a meridional disk ending on the plasma side of the physical wall, including the internal sheet. Both annular meridians are homologous. The longitudinal amplitudes \(a,b\) are free unless constrained separately. Diophantine rotation is unnecessary for this classification. [Earlier Hodge argument and strength variation](stability.md) · [Sheet traction law, Enciso, Luque and Peralta-Salas, Lemma 2.1](https://ems.press/journals/jems/articles/13816001)

On \(\Sigma\) put \(h=|H|^2,\ m=H\cdot K,\ k=|K|^2\) and \(P=2\mu_0(p_--p_+)\). Continuity of normal traction requires

\[
 P=(b^2-a^2)h+2bc\,m+c^2 k.                                      \tag{1}
\]

Denote the sup norm of the difference by \(E\), in \(\mathrm T^2\). The peak pressure mismatch is \(E/(2\mu_0)\). At zero net current, (1) requires constant \((b^2-a^2)h\). On either designated torus \(h=1+2\epsilon f_s(r_i,\theta,s)+o(\epsilon)\) in the original units. Each nonzero packet mode has its own longitudinal frequency and nonzero Bessel value at \(r_i>0\), so \(0<h_{\min}<h_{\max}\) for sufficiently small positive amplitude. Thus \(P=0,\ b^2=a^2\). The local sheet current is \(\boldsymbol K_\Sigma=n\times(B_+-B_-)/\mu_0\), with \(n\) outward from the core. Reversal \(b=-a\ne0\) carries a sheet current even at zero net toroidal current. Requiring zero **local** sheet current forces equal tangential traces and hence equal pressure directly on any such interface. On a different constant-strength torus, independent scalings with nonzero sheet current can support a pressure jump.

In fact independent longitudinal periods give the exact zero-current optimum

\[
 \inf_{a,b} E=|P|\frac{h_{\max}-h_{\min}}{h_{\max}+h_{\min}}.       \tag{2}
\]

The maximum of \(|P-\gamma h|\) occurs at one of the two strength extrema. Choosing \(\gamma=2P/(h_{\max}+h_{\min})\) makes the errors there opposite. The matching lower bound follows by subtracting \(h_{\min}\) times the error at the maximum from \(h_{\max}\) times the error at the minimum. Every real \(\gamma\) is \(b^2-a^2\).

## Quantitative current tests on a fixed surface

The triangle inequality and (2) give

\[
 |P|\frac{h_{\max}-h_{\min}}{h_{\max}+h_{\min}}
 \ \le E+2|bc|\|m\|_\infty+c^2\|k\|_\infty .                       \tag{3}
\]

This tests an allowance on \(|I_{\rm tor}|\) when the longitudinal drive \(|b|\) is bounded. A small \(c\) alone does not bound \(bc\) for an unrestricted drive. A second bound eliminates both longitudinal amplitudes. Use the sup norm in \(C(\Sigma)\), in fixed physical units, and \(S=\operatorname{span}(h,m)\). Taking distance from \(S\) gives

\[
 |P|\operatorname{dist}(1,S)\ \le E+c^2\operatorname{dist}(k,S).    \tag{4}
\]

If \(\operatorname{dist}(1,S)>0\), the exact pressure jump is at most a surface-dependent constant times \(I_{\rm tor}^2\), independently of either longitudinal drive. Finite trace measurements can give lower bounds on the first distance. For the two designated interfaces a stronger rank test rules out exact pressure at any current.

## The direct inner-to-wall annulus

The previous calculation treated shells \((r_1,r_2)\) and \((r_2,1)\). Its latter result already applies to a single sheet at \(r_2\). For a single sheet at \(r_1\) the outer field need not be tangent to \(r_2\). Its poloidal harmonic field must be computed on \((r_1,1)\). [First shape variation and previous enclosures](fixed-shell-rank.md)

Take the nonconstant cosine coefficients of \((h,m,k)\) in the three helicities \((1,1),(1,15),(2,2)\). After division by the nonzero \(\epsilon f_{j,n}(r_i)\), the limiting row in the original units is

\[
 \left(-2n,\ \frac{j}{r_i^2}-nz_i,\
 \frac{2jz_i}{r_i^2}-\frac{2 f'_{j,n}(r_i)}{n r_i^3 f_{j,n}(r_i)}\right).
\]

Here \(z_i=k_{j,n}(r_i)/f_{j,n}(r_i)\), where the perturbed poloidal Neumann potential has derivative conditions at **\(r_i\) and 1**. The earlier one-cell derivation applies with these endpoints. Invariance under a cell shift follows from magnetic area and minimality of the full-turn irrational return. The oscillatory part of the interface graph follows from tangency, allowing an unknown longitudinal mean without taking an amplitude derivative of the KAM circle. The limiting radii and mode coefficients come from the original finite packet.

The rational checker encloses the determinant for \((r_1,1)\) strictly between **1364 and 1672**. The determinant for \((r_2,1)\) lies strictly between **910 and 1074**. Invertibility of the physical matrix of three nonconstant coefficients follows for each sufficiently small positive amplitude by convergence. Projecting (1) gives \(b^2-a^2=2bc=c^2=0\), so \(c=0,\ P=0\). The interval arithmetic checks the limiting determinants; there is no explicit finite-amplitude threshold. [Rational enclosure routine with strict assertions](computations/shell_pressure_rank.py)

Replay all three enclosures from the repository root:

~~~bash
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/shell_pressure_rank.py
~~~

**Robustness.** On either surface the constant one is outside the finite-dimensional span of \((h,m,k)\) by the rank test. Therefore \(E\ge|P|\operatorname{dist}(1,\operatorname{span}(h,m,k))\) at every current and pair of longitudinal periods. In fixed units, the three nonconstant measurements bound the coefficient vector \((b^2-a^2,2bc,c^2)\) in norm by \(C E/\epsilon\). Indeed the three limiting normalized rows form an invertible matrix and each Fourier measurement is a bounded linear functional on \(L^\infty\). The functions \(h,m,k\) are uniformly bounded on the interfaces. Substituting the coefficient bound into (1) with error \(E\) gives \(E\ge c_*\epsilon|P|\). Formula (2) realizes \(E\le C_*\epsilon|P|\) at zero current. Thus with freely adjustable periods the best peak traction error for a prescribed jump is of order \(\epsilon|p_--p_+|\). The constants are unevaluated.

**Scope.** Prescribing total toroidal magnetic flux through a cut disk adds a linear constraint on the coefficients; it differs from prescribing meridional Ampère circulation. Total flux alone need not fix both longitudinal amplitudes. Separate core and shell fluxes can remove further freedom. All such restrictions retain the impossibility above but may increase the optimal mismatch. With several sheets zero wall-encircled current need not imply zero meridional period in each shell. The earlier rank induction covers the particular *two designated fixed surfaces* together. Moving interfaces, additional sheets, bulk currents, independent mechanical support and choosing the exterior vacuum boundary after solving an inner Cauchy problem change the available fields. [Moving-interface first variation](linear-moving-interface.md) · [Moving current-neutral sheets](neutralized-sheets.md)
