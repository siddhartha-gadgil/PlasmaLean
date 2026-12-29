# A fourth-order stability radius for both pressure interfaces

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-503` |
| Title | A fourth-order stability radius for both pressure interfaces |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-497](circular-nonlinear-minimum.md), [N-500](circular-ideal-motion.md) |
| Dependency requirement | The two reference faces, the coercive magnetic trace estimate and the smooth ideal equations |
| Produces | One-cutoff stability in the fourth Fourier moment and a direct bound on slope and displacement |
| Difficulty | Research. The cubic remainder costs three powers of the uniform first derivative. A density multiplier and a frequency split recover the missing powers. |
| Status | Proved in Lean for supplied smooth solutions. Chart and tail hypotheses are imposed only at possible exits. |
| Lean evidence | [fourth](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedFourth.lean), [control](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedControl.lean), [Slope.no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedBarrier.lean), [Slope.no_exit_fifth](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedExplicit.lean), [weighted_no_exit](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedWeighted.lean) |
| Audit evidence | Circular and full checks at [33d263c4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/33d263c4) covering 61,034 circular and 125,615 total project declarations. |
| Last updated | 2026-12-29 |

## What is controlled

For $k\in\mathbb Z^2$ put $R_k=1+|k_1|+|k_2|$ and write
$S_j(f)=\sum_k R_k^j|\widehat f_k|$, $d_j=S_j(f)+S_j(g)$ for the two normal displacements. The Fourier coefficients use normalized area on the angular cell. Use the same energy convention as [N-500](circular-ideal-motion.md) and let $K_0$ denote the initial kinetic energy in those units.

There are constants $\delta>0$ and $B\ge0$, depending only on the initial wall configuration, such that for a smooth ideal solution starting in the reference geometry, at every time with an admissible graph chart and $d_4\le\delta$,

$$
 d_1^3 \le B\, d_4 K_0.
$$

In particular the [sum of the two pointwise maxima](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedExplicit.lean) of absolute height and angular derivative norm obeys the same cubic inequality. One may use any pair of points. The order-seven test in [N-500](circular-ideal-motion.md) is still available when control in that stronger distance is desired. Here order seven need only be finite for the smooth synthesis at the times tested. Its size does not enter the constants.

## Recovering the half derivative

The positive magnetic estimate naturally controls the Fourier coefficients of $w=Jaf$, where $J$ is the area density and $a$ is the positive speed on a reference face. It gives

$$
 \sum_{k\in S} R_k|\widehat w_k|^2\le2H_i(f)
$$

for every finite set $S$, where $H_i$ is the face cost `loadHalf`. For $b=(Ja)^{-1}$ the smoothness and periodicity of the reference data give finite $S_1(b)$. Expand $f=bw$ by convolution. The estimate $R_k\le 2R_j R_{k-j}$ and weighted Cauchy–Schwarz give

$$
 \sum_{k\in S}R_k|\widehat f_k|^2
 \le 4 S_1(b)^2 H_i(f).
$$

The [product formula](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedProduct.lean) interchanges the uniformly converging series for $b$ with the angular integral. The [multiplier proof](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedMultiplier.lean) truncates the convolution before summing over $S$, so it needs no a priori half-order bound on $f$.

## The cutoff for the cubic error

Write $x=S_1(f)$, $y=S_4(f)$ and $M=\sum R_k|\widehat f_k|^2$. If $x>0$, set $L^3=2y/x$. The contribution of $R_k>L$ to $x$ is at most $y/L^3=x/2$. The [number of low modes](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedCount.lean) is at most $9L^2$. The square of their contribution is at most $9L^3 M$. Consequently

$$
 x^3\le72 y M.
$$

The [finite version](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedSplit.lean) passes to the limit with no logarithmic loss. Applying it on each face bounds the cube of the uniform size of the common lift by a constant times $d_4(H_i(f)+H_o(g))$.

The smaller chart retains $7/8$ of the local response in the [integrated inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedResponse.lean). The [summed energy](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedMargin.lean) retains $3/8$ of the magnetic response $E$ before paying the cubic cost. Since $H_i+H_o\le C E$, shrinking $\delta$ once makes this cost at most $E/8$. This leaves the [same trial estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedTrial.lean) used in N-500. Conservation and nonnegativity give $E\le4K_0$, proving the stated slope bound.

## One cutoff suffices

Let $0<\epsilon\le\delta$. Suppose $d_4$ varies continuously, starts below $\epsilon$ and at a possible crossing both labels and the vacuum chart satisfy the [regularity and matching conditions](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedControl.lean). Fix $L>0$ and $0<r\le\epsilon$ in advance. If the part of $d_4$ on $R_k>L$ is at most $\epsilon-r$ at a crossing, then $r\le L^3d_1$, hence

$$
 r^3 \le L^9 B\epsilon K_0.
$$

The [strict reverse inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedBarrier.lean) excludes exit. Given a common fifth-moment bound $d_5\le D$ with $D>0$ at possible crossings, choose $r=\epsilon/2$ and $L=2D/\epsilon$. A sufficient condition becomes

$$
 4096\,D^9 B K_0<\epsilon^{11}.
$$

[Bounds on $R_k^4$ times any diverging nonnegative weight](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedWeighted.lean) yield a common cutoff. [Examples](../../PlasmaLean/Design/CircularMovingGraphWallFiniteReducedExamples.lean) include $\log R_k$ and $R_k^\alpha$ for every $\alpha>0$. No estimate proved here propagates that bound from initial data.
