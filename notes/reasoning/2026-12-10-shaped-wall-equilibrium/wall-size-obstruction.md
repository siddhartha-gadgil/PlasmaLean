# The original N-220 wall requires at least 1,013,916,310 cells

The degree-five N-220 device has radial wall \(\rho=1+\epsilon h(\theta,s)+\epsilon^2k(\theta,s)\), \(0<\epsilon\), and repeat count \(N=\lceil 2^{-37}/\epsilon^2\rceil\). Nonnegative radius at a single point forces \(N\ge1{,}013{,}916{,}310\). The result uses the prescribed wall, independently of the equilibrium, invariant tori, or particle model. [Original wall specification and coefficient normalization](../2026-12-09-shaped-wall/packet-certificate.md)

## Exact wall evaluations

| Wall point | Integer enclosure for \(h\) | Integer enclosure for \(k\) | Necessary \(N\) |
| --- | --- | --- | ---: |
| \(\theta=0,\ \cos s=-29/400\) | \([198346955,198346956]\) | \([-140757348412320146287,-140757348412320146286]\) | \(1{,}007{,}165{,}155\) |
| \(\tan(\theta/2)=1/19,\ \tan(s/2)=85/79\) | \([110664957,110664958]\) | \([-140657966128602994358,-140657966128602994357]\) | \(1{,}013{,}916{,}310\) |

In the first row the weights are Chebyshev polynomials \(T_n(-29/400)\). In the second, write \(e^{i\alpha}=(1-t^2+2it)/(1+t^2)\) for \(t=\tan(\alpha/2)\) and take \(\Re(e^{ij\theta}e^{-ins})\). All weights are rational. The checker recomputes the 26 coefficients of \(h\) and 114 coefficient locations of \(k\) with the original outward 384-bit enclosures. It asserts every integer endpoint in the table. [Exact checker](computations/wall_size_obstruction.py)

At the second point \(y=1/\epsilon>0\) must satisfy \(P(y)=y^2+110664958y-140657966128602994357\ge0\). This upper bounding polynomial is strictly increasing on \(y\ge0\). For \(Y=11804727715\),
\[
 P(Y)=-6531962162,\qquad
 Y^2=1013916309\cdot 2^{37}+8136146377 .
\]
Hence \(\epsilon<1/11804727715<8.472\,10^{-11}\), and the cell count follows. At the first point the analogous reciprocal cutoff is \(11765361228\). The Lean theorem proves the real positivity implication from the second row's two upper endpoints. The rational checker supplies those endpoints from the prescribed wall data. [ShapedWallSize.lean](../../../PlasmaLean/Design/ShapedWallSize.lean)

The single Fourier coefficient test gives the independent weaker bound \(N\ge77{,}296{,}835\). In the \(\cos(j\theta-ns)\) convention the \(h\) coefficient at \((j,n)=(-1,21)\) vanishes. The \(k\) cosine coefficient is bounded below by \(5980552868617083604693989464520890/2^{48}\). Its complex Fourier coefficient has half that value. Every complex coefficient of a nonnegative radius is bounded in absolute value by its normalized mean, here exactly one. These statements give the bound after applying the repeat law.

There is a margin for changes to the wall. With the same repeat law, even an additive error at most \(+1/100\) of the reference radius at the second point still forces \(N>10^9\). Otherwise \(y^2\le10^9\,2^{37}\) and \(y\le11723436078\). Substituting these upper bounds into \(1.01y^2+110664958y-140657966128602994357\) gives a negative rational number. This test includes a uniform error of one per cent in either direction.

## Physical dimensions

With reference length \(\ell\) the centerline is \(\ell(N\cos(s/N),N\sin(s/N),0)\). Its major radius \(R=N\ell\), circumference \(2\pi N\ell\), and cell arclength \(2\pi\ell\) follow directly from the embedding. At \(\ell=1\) m the major radius exceeds \(1.0139\) million km and the circumference exceeds \(6.3706\) million km. Retaining a major radius of at most 10 m would require \(\ell<9.87\) nm.

The ratio \(N\) uses the reference minor radius, equal here to the mean radial graph value in physical units. The upper bound on \(\epsilon\) gives \(r_{\max}<2.1536\ell\) by the absolute coefficient sum. For \(a_V=\sqrt{V/(2\pi^2 R)}\), the volume-equivalent minor radius, integrating the toroidal Jacobian gives
\[
 a_V^2/\ell^2=\langle\rho^2\rangle+\frac{2}{3N}\langle\rho^3\cos\theta\rangle .
\]
Parseval bounds the first term by \(1+\tfrac12\sum_{j,n}(\epsilon |h_{jn}|+\epsilon^2|k_{jn}|)^2\). The cubic correction is at most \(2(\max\rho)\langle\rho^2\rangle/(3N)\). The checked result is \(a_V<1.0292\ell\). Before rounding the radii, the checker verifies \(R/r_{\max}>470{,}810{,}612\) and \(R/a_V>985{,}229{,}228\).

Allowing a signed polar parameter would not rescue an embedded wall of the displayed form. In a fixed meridional section, radii of both signs force at least two different meridional angles to attain zero and map to the same point. At a zero without a sign change, \(\partial_\theta\rho=0\) and the parametrization fails to be an immersion. Thus an embedding has one sign throughout, and the mean value one selects the positive sign.

The earlier \(\epsilon\le2^{-35}\) condition is a sufficient certificate for \(3/4<\rho<5/4\) and smooth embedding. The present result excludes cell counts below the stated threshold even when only nonnegativity is imposed. It gives no such sufficiency at the limiting count. To reproduce all rational comparisons, run from the repository root:

~~~sh
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/wall_size_obstruction.py
~~~
