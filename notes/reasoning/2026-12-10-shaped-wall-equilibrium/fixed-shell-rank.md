# The two original magnetic tori cannot carry a pressure staircase with vacuum bulk

Use the actual degree-five wall, its two selected KAM tori and its nonvanishing harmonic field \(H\) from N-220. Consider the three regions they bound inside the prescribed wall. Allow arbitrary harmonic tangent magnetic fields in each region, independent toroidal and poloidal periods wherever the topology allows them, discontinuous tangential fields, and constant pressures in each region. The magnetic permeability \(\mu_0\) is positive. The weak interface law with no material membrane is continuity of \(p+|B|^2/(2\mu_0)\).

**Obstruction.** For every sufficiently small positive wall amplitude in N-220, both pressure jumps vanish. This holds even if the surface currents may be large. Thus the natural proposal to use the *two already constructed surfaces* as pressure steps fails. The proof applies to this specific partition. A smooth current in a bulk region, a displaced interface, or extra current sheets changes the boundary-value problem.

## Three independent measurements of an interface trace

The innermost solid torus has only one tangent harmonic period, hence its field is \(cH\). The adjacent shell has two. Choose its second field \(K\) with one-form \(d\theta+du\) and \(u\) single-valued, so its meridional period is \(2\pi\) and its longitudinal period in the circular marking is zero. A shell field is \(aH+bK\). At its inner boundary the jump in squared strength is

\[
(a^2-c^2)|H|^2+2ab\,H\cdot K+b^2|K|^2 .
\]

If three nonconstant Fourier harmonics of the three functions have an invertible coefficient matrix, this expression can be constant only when all three coefficients vanish. Then \(b=0,\ a^2=c^2\) and the constant is zero. Apply the argument on the first interface. Its conclusion reduces the inner field at the second interface to another multiple of \(H\), so the same argument applies there. Either sign of the field is allowed.

## First variation in a repeated cell

Write \(r=A,D\) for the limiting inner and outer shell radii, with \(D=1\) for the outermost shell. For one helical mode write the first-order scalar potential as \(f(r)\sin(j\theta-ns)\), including its signed nonzero coefficient. In one cell \(H^\flat=ds+\epsilon\,d\sum f\sin(j\theta-ns)+O(\epsilon^2)\). The bending curvature is \(O(\epsilon^2)\).

Both KAM surfaces can be considered on the one-cell quotient. Indeed the one-cell map commutes with its full-turn iterate. Its image of either chosen KAM circle has the same enclosed magnetic area and remains a Jordan curve enclosing a common central point. If disjoint the two circles would be strictly nested, contradicting equal area. Their intersection and minimality under the irrational full-turn map give equality. Suspending yields the one-cell invariant surface. The cell shift acts trivially on the shell periods: both closed generators ds and dθ are fixed under the shift in the graph coordinates. Uniqueness of the harmonic representative of each period class therefore makes every admissible bulk field invariant under that shift as well.

The two magnetic graphs converge in any fixed required finite smooth norm to their selected cylinders by the fixed-frequency twist construction. Separate each graph into its exact longitudinal mean and its longitudinal oscillation. Magnetic tangency gives, on each inner or outer boundary of the shell,

\[
r_{\rm osc}=\epsilon\,\frac{f'(r)}{n}\cos(j\theta-ns)+o(\epsilon)
\]

mode by mode. In fact \(R_s=(H^r-H^\theta R_\theta)/H^s\), \(R_\theta=o(1)\) and \(H^\theta=O(\epsilon)\). The same relation holds for the prescribed wall. Longitudinal integration on zero-mean functions is bounded in these fixed norms. This reasoning takes no amplitude derivative of the KAM family. In each shell, solve the poloidal harmonic Neumann problem first on the two *mean* graphs. This field and its squared strength have zero Fourier coefficients at every nonzero longitudinal frequency. On domains converging in smooth norms to the circular annulus, the mean-zero Neumann inverse on a single periodic cell is uniformly bounded. Its first shape derivative depends continuously on the reference graphs, by pullback to a fixed domain and differentiation of the elliptic variational problem. Its response to the \(O(\epsilon)\) oscillation therefore converges, after division by \(\epsilon\), to the round-shell response. Base fields in all zeroth-order factors converge as well. Nonzero longitudinal coefficients produced by evaluating the mean base on the displaced graph are included in the following formulas.

For \(K^\flat=d\theta+\epsilon\,d(k(r)\sin(j\theta-ns))+\cdots\) in this response, \(k\) solves

\[
k''+k'/r-(n^2+j^2/r^2)k=0,\qquad
k'(r_i)=-\frac{j}{nr_i^2}f'(r_i),\quad r_i=A,D .
\]

This follows from \(K_0^\theta=1/r^2\) and the angular derivative of the radial graph. Evaluating the three squared or mixed products *on the displaced inner surface*, the cosine row divided by \(\epsilon f(A)\) converges to

\[
\left(-2n,\quad \frac{j}{A^2}-n z_A,\quad
      \frac{2jz_A}{A^2}-\frac{2 f'(A)}{n A^3 f(A)}\right),\qquad z_A=k(A)/f(A).
\]

The last term comes from moving the trace of \(1/r^2\). No two first-packet harmonics share a longitudinal frequency.

## Exact certificate

Write \(v(r)=f(r)/f(A)\) and \(\ell_r=f'(r)/f(r)\). Reduction of order gives \(r v^2(k/f)'=C\), with

\[
t_A=(A\ell_A)^{-1},\quad t_D=(D v(D)^2\ell_D)^{-1},\quad
C=\frac{(j/n)(A^{-2}-D^{-2})}{\int_A^D dr/(r v(r)^2)+t_D-t_A},
\qquad z_A=-\frac{j}{nA^2}-Ct_A .
\]

The script encloses the limiting radii by \(0.4727775906<A_1<0.4727775907\) and \(0.5216421740<A_2<0.5216421741\) using the certified monotone twist, not by selecting approximate tori. It uses positive Bessel series with explicit tails, interval rectangles for the remaining one-dimensional integral, and the signed coefficients from N-220. The following outward integer enclosures are for determinants after the row normalization described above.

| Inner interface | Shell | Modes \((j,n)\) | Determinant |
| --- | --- | --- | --- |
| \(A_1\) | \((A_1,A_2)\) | \((1,1),(1,15),(2,8)\) | \([2877,2914]\) |
| \(A_2\) | \((A_2,1)\) | \((1,1),(1,15),(2,2)\) | \([910,1074]\) |

All selected physical coefficients and all radial factors \(f(A)\) are nonzero. Invertibility is open, so the actual trace matrices have rank three for all sufficiently small positive \(\epsilon\). This establishes the two-step induction. The amplitude threshold is existential, consistently with the N-220 KAM theorem. The rational arithmetic certificate checks the limiting determinants. The PDE and KAM passage to the physical field is an informal analytic proof. [Replay script](computations/shell_pressure_rank.py) · [N-220 harmonic packet and winding bounds](../2026-12-09-shaped-wall/packet-certificate.md)
