# A local existence proof for symmetrizable systems in three dimensions

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-508` |
| Title | A local existence proof for symmetrizable systems in three dimensions |
| Kind | proof |
| Addresses | `G-4`, `G-7`, `G-8`, `Q-28` |
| Depends on | [N-504](circular-interior-evolution.md) for the application |
| Dependency requirement | Smooth coefficients with common compact spatial support, a positive diagonal symmetrizer, and compact smooth initial data |
| Produces | Two-sided local classical solutions, uniqueness and joint continuity of spatial derivatives through order four on bounded energy sublevels |
| Difficulty | Research. The leading differentiated flux has one excess derivative, and the metric itself changes with the state. |
| Status | Verified directly in Lean by smooth centered differences and a compactness argument. |
| Lean evidence | [solve](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyExistence.lean), [wellposed](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyTheorem.lean), [unique](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyUnique.lean), [increment](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyGrowthEstimate.lean), [work_bound](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyVariation.lean) |
| Audit evidence | Circular and full checks at [3f5141d4](https://github.com/siddhartha-gadgil/PlasmaLean/tree/3f5141d4) covering 62,861 circular and 127,442 total project declarations. |
| Last updated | 2026-12-29 |

## Statement

Let $u$ have finitely many real components on $\mathbb R^3$ and consider

$$
 \partial_t u_i=\sum_{a=1}^3\sum_j A^a_{ij}(x,u)\,\partial_a u_j.
$$

The [hypotheses](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyData.lean) are smoothness, a common compact spatial support of the coefficients for all states, and smooth scalar functions $\nu_i(u)\ge c>0$ for which $\nu_i A^a_{ij}=\nu_j A^a_{ji}$. For every compact smooth datum there is a classical solution on $|t|<T$ for some $T>0$. It is jointly $C^2$ in spacetime. The [uniqueness theorem](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyUnique.lean) compares classical solutions throughout their common time interval.

The whole construction can be made uniform on each fixed energy sublevel. If $w$ is a word in the three coordinate directions, let $D_w$ denote the corresponding iterated derivative. Include the empty word and set

$$
 E(u)=\sum_{|w|\le8}\sum_i\int \nu_i(u)|D_w u_i|^2\,dx.
$$

The common time, derivative bounds and dependence on the data are [formalized together](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyTheorem.lean). On this sublevel the pointwise topology on data suffices for joint continuity of the spatial derivatives of order at most four as functions of the datum, time and position. The positive lower bound on the metric is used to control the ordinary Sobolev norm. There is no common support requirement on the data.

## A smooth scheme with a two-sided time step

Keep space continuous. Replace $\partial_a$ by the centered difference $\nabla_{h,a}$ with mesh $0<h\le1$. Denote the resulting right side by $F_h(u)$ and perform the update $u'=u+\delta F_h(u)$, where $\delta=\pm h^2$. These operations preserve smoothness and compact support. Derivative estimates are needed before any limit is taken.

For $E(u)\le R$, the [coercive estimate](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyEnergy.lean) and a [mixed derivative inequality](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyEmbedding.lean) give uniform square bounds through order eight and supremum bounds through order five. The chain rule transfers these bounds to the localized coefficients. The corresponding low derivatives of the metric are uniformly bounded as well. For centered differences use the next derivative when available. At top order $h\nabla_{h,a}$ is uniformly bounded on $L^2$ by translation invariance.

Write $f_i=D_w u_i$ and $g_i=D_w F_h(u)_i$. The differentiated right side is

$$
 g_i=\sum_{a,j} A^a_{ij}\nabla_{h,a} f_j+R_i.
$$

Each [remainder](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFlux.lean) has a uniform square bound. A derivative has fallen on the coefficient. In the two resulting factors the total order, counting the difference, is at most nine. Neither order exceeds eight, so one can be estimated in the supremum norm. Also $h g_i$ is uniformly square bounded.

To estimate $\sum_i\int\nu_i f_i g_i$, pair the leading terms in $(i,j)$ and $(j,i)$. For $V=\nu_i A^a_{ij}=\nu_j A^a_{ji}$ their integrals sum to

$$
 -\int f_j\big(\nabla_{h,a}(V f_i)-V\nabla_{h,a} f_i\big).
$$

The bracket contains only translates of $f_i$ multiplied by first differences of $V$. A uniform bound on $\partial_a V$ pays for the denominator. This is the [cancellation](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyVariation.lean) that avoids requiring nine derivatives of the state.

## The change of metric

For a fixed $(w,i)$ abbreviate $\nu=\nu_i(u)$, $\nu'=\nu_i(u')$, $f=f_i$, $g=g_i$. The [exact identity](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyIncrement.lean) is

$$
 \frac{\nu'(f+\delta g)^2-\nu f^2}{\delta}
 =2\nu f g+\frac{\nu'-\nu}{\delta}(f+\delta g)^2
   +\frac{\delta}{h^2}\nu(hg)^2 .
$$

The first integral is controlled after pairing. Since $F_h$ is bounded in the supremum norm, the middle difference quotient is uniformly bounded by the mean value theorem on a fixed state ball. The last coefficient has absolute value $\nu$. All three integrals are therefore controlled after summation. This proves $|E(u')-E(u)|\le C_R h^2$ for both signs.

## Passage to the limit

Run the [iteration](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyIterate.lean) outwards from time zero on the integer grid. For initial energy at most $R$ use the bound on $R+1$ and take the common time small enough that the total possible increase is at most one. The fifth-order spatial bounds and fourth-order bounds on the rates give compactness of the lower spatial derivatives, with a time error of order $h^2$ from the integer part of the time coordinate. Passing the derivative identities and the time sums to the limit gives the differential equation. Differentiating that equation supplies the joint second derivatives.

The [comparison argument](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyUnique.lean) uses the energy of the difference with the first solution's symmetrizer. On the common compact coefficient support the coefficient difference is bounded by the state difference times a fixed constant. Outside the support the two solutions retain their initial values. The zero-data estimate and time reversal give uniqueness on the overlap. Applied to limits of varying data, uniqueness identifies every compactness limit and gives [continuous dependence](../../PlasmaLean/Design/CircularMovingGraphWallFiniteCauchyFamilyDepend.lean).

The proof specializes to a localized system. In particular it makes no claim about the boundary conditions of an arbitrary free interface. The exact solution in a band and comparison on either side of that band are what make the [moving example](circular-translating-contact.md) possible.
