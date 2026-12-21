# Bounce return maps near a definite extremum of the longitudinal action

## Metadata

| Field | Value |
|---|---|
| ID | N-bounce-map-log |
| Kind | Conditional proof for collisionless guiding centres |
| Addresses | G-10, Q-35, Q-39 |
| Depends on | Model law below. [N-218](helical-mirror-and-twist.md) for motivation only |
| Dependency requirement | A smooth embedded field-line tube, a compact regular family of two-sided bounces and a definite action extremum. The all-time conclusion additionally uses the classical invariant curve theorem and twist. |
| Produces | Exact symplectic return section, leading drift, all algebraic times, conditional invariant island |
| Difficulty | Research, especially realization and effective thresholds |
| Status | Proved informally under stated assumptions |
| Lean evidence | None for this argument |
| Audit evidence | Not audited |
| Last updated | 21 December 2026 |

## Model and claim

Work in fixed dimensionless units with a time-independent smooth nonvanishing divergence-free field on an embedded tube of finite length. Choose transverse labels $u=(x,y)$ constant along field lines, with magnetic flux two-form $\beta=dx\wedge dy=d\lambda$, and arc length $s$ along $b=B/|B|$. Such labels are obtained on a small transversal and extended by the field flow since magnetic flux is preserved. In Euclidean coordinates $X=X(u,s)$ we have $b\cdot dX=ds+A_i\,du_i$ since $\partial_s X=b$. Assume the first-order Littlejohn model **as an exact dynamical system** for the argument, with fixed $\mu>0$, mass one, signed $\epsilon\ne0$ and
$$
\alpha_\epsilon=\lambda/\epsilon+v(ds+A_i\,du_i),\qquad
H=v^2/2+\mu |B|,\qquad \iota_{\dot z}d\alpha_\epsilon=-dH.
$$
Vacuum is allowed. The arguments do not require zero curl. Higher-order corrections, collisions, time-dependent fields and electric potentials are excluded.

Fix energy $E$. Over an open label disk with compact closure inside the chart assume smooth simple left and right turning points $s_-(u)<s_+(u)$ of $E-\mu |B|$, with strict positivity between them, uniformly away from the tube ends. Assume these properties on a neighborhood of the closure. Write
$$
J(u)=2\int_{s_-(u)}^{s_+(u)}\sqrt{2(E-\mu|B(u,s)|)}\,ds.
$$
This is the **full** action. If $J$ has an interior critical point with positive or negative definite Hessian, a fixed smaller open set of initial conditions stays inside the tube for times at least $C|\epsilon|^{-k}$ for any prescribed finite $k>0,C>0$ once $|\epsilon|$ is sufficiently small depending on them. If additionally the Hamiltonian of $J$ with respect to $\beta$ has nonzero twist on an enclosing regular annulus as specified below, a fixed smaller open set stays inside for all times for sufficiently small $|\epsilon|$. The sets can include nontrivial intervals in $E,\mu$ by shrinking around a regular example. These are local results with no claim to include passing particles, all trapped classes or a prescribed fraction of the plasma.

## 1. The mirror section removes the varying area form

In Hamilton's equations multiply only the two transverse rows by $\epsilon$. The resulting coefficient matrix at zero is block triangular with invertible diagonal blocks from $\beta$ and $dv\wedge ds$. In particular the vector field extends smoothly to zero. There $\dot u=0,\dot s=v,\dot v=-\mu\partial_s|B|$. The fast trajectories are periodic, including the two simple turning points. Their periods are positive, bounded above and bounded below on compact disks. This also follows by factoring $E-\mu|B|=(s-s_-)(s_+-s)g(u,s)$ with $g$ smooth strictly positive on the closed interval, then mapping it to a fixed interval. The same factorization proves smooth dependence of $J$.

Use the section at $v=0,\ s=s_-(u)$ on the energy shell. It is transverse since $\dot v>0$ there at zero and uniformly so nearby for small parameter. Smooth dependence of flows and the implicit function theorem give a smooth return time and label map $P_\epsilon$ near one complete period. The other zero near $s_+$ has the opposite crossing sign. Away from small neighborhoods of the two crossings, compactness bounds $|v|$ away from zero. Hence these are genuine consecutive returns to the chosen section. The map is a local diffeomorphism, injective by backwards uniqueness of the previous crossing. After shrinking the disk all estimates below hold in any fixed finite $C^r$ norm. Return times stay between fixed $0<T_-<T_+$ and during a return the transverse excursion is $O(|\epsilon|)$ because $\dot u=O(\epsilon)$.

On this section the scaled primitive $\epsilon\alpha_\epsilon$ restricts **exactly** to $\lambda$. Let $S_\epsilon$ denote its integral over the return trajectory. Variation through trajectories of the same energy gives
$$
d S_\epsilon=P_\epsilon^*\lambda-\lambda .
$$
Indeed after reparametrizing each trajectory to the unit interval the interior variation is the integral of $d(\epsilon\alpha_\epsilon)(\delta z,z')$, which vanishes since $dH(\delta z)=0$. This accounts for the moving return time. Thus $P_\epsilon$ preserves $\beta$ exactly. With $P_\epsilon=\mathrm{id}+\epsilon Y+O(\epsilon^2)$,
$$
S_\epsilon=\epsilon(\lambda(Y)+J)+O(\epsilon^2).
$$
For the first term in the primitive use $\dot u=O(\epsilon)$ and freeze $\lambda$ at the initial label. In the other term evaluate the bounce at zero. The mixed term $vA_i du_i$ has zero leading integral. Comparing derivatives and using Cartan's formula gives
$$
\iota_Y\beta=dJ .
$$
This fixes the sign for the conventions above. Reversing the charge reverses the leading drift. All Taylor estimates follow from smoothness on compact sets.

## 2. Finite and arbitrary algebraic horizons

Take nested small disks around the critical point bounded by regular contours of $h=\pm(J-J_*)$, with sign chosen for a minimum. The Morse lemma supplies these. Pick the working outer disk strictly inside a larger such disk so one-step overshoots stay in the chart. Write $\Delta>0$ for the gap of $h$ between the inner and working outer contours. Since $dJ(Y)=0$, the per-return change of $J$ is at most $K\epsilon^2$ on the working disk for some finite $K>0$. Thus all starts inside the inner contour stay within the working disk through $\lfloor\Delta/(2K\epsilon^2)\rfloor$ returns, by summing to a possible first exit using the larger disk. This already gives a physical time lower bound by multiplication by $T_-$.

For larger powers the following local formal proof avoids any assumption of convergence of a logarithm. On smooth germs over the larger open disk take the Taylor series $U=P_\epsilon^*$ on functions. Composition is formal about the identity, so no globally invariant disk is required. Set
$$
D=\log U=\sum_{j\ge1}(-1)^{j+1}(U-1)^j/j .
$$
Each degree involves finitely many derivatives. For every nonnegative integer $t$, $\exp(tD)=U^t$ preserves products and the Poisson bracket of $\beta$. In each degree these identities are polynomial in $t$, so they hold identically. Differentiate at zero. The coefficients of $D$ are derivations of functions and of the Poisson bracket. They are vector fields (apply the local first-order Taylor decomposition at each point) preserving $\beta$. On the disk their contractions with $\beta$ are exact by the Poincaré lemma. Hence
$$
\iota_D\beta=\epsilon\,d\widehat J,\qquad
\widehat J=J+\epsilon J_1+\epsilon^2 J_2+\cdots .
$$
Skew symmetry implies $D\widehat J=0$, hence $U\widehat J=\widehat J$. Truncating after $\epsilon^m$ gives a smooth function $J^{[m]}=J+O(|\epsilon|)$ with one-step defect $O(|\epsilon|^{m+2})$, since $U-1$ starts at degree one. Taylor's theorem on a compact disk turns the finite cancellation into a uniform bound. Choose $m+2>k$. The accumulated defect over $\lceil C|\epsilon|^{-k}/T_-\rceil+1$ returns and the two endpoint changes of observable are then smaller than $\Delta$ for small enough parameter. The same first-exit proof applies. Inverse returns obey the same bounds on slightly smaller compact sets. This argument provides neither a uniform threshold in $k$ nor an exponential estimate.

## 3. Infinite-time island under twist

On a closed subannulus of regular contours, choose action $I$ equal to enclosed $\beta$-area divided by $2\pi$, and periodic angle $\theta$ of period $2\pi$ proportional to travel time around each contour measured from a smooth transverse arc. These are one-degree-of-freedom action-angle coordinates. Indeed the flow preserves area, so the area density in $(I,\theta)$ is independent of $\theta$ and has absolute value one by the definition of $I$. Let $\omega(I)$ be the signed angular velocity of $Y$. Assume $|\omega'(I)|\ge c>0$ on the chosen annulus. Equivalently $|d^2J/dI^2|\ge c$. A definite Hessian alone does not give this. The round quadratic Hamiltonian in area coordinates is isochronous.

Fix $\tau>0$, take $n=\lfloor\tau/|\epsilon|\rfloor$ and let $\Phi$ denote the flow of $Y$. On a disk bounded by a regular contour outside the annulus, with room to spare, one has for every fixed finite $r$
$$
\max_{0\le j\le n}\|P_\epsilon^j-\Phi_{j\epsilon}\|_{C^r}=O(|\epsilon|).
$$
Indeed the local one-step difference is $O(\epsilon^2)$ in $C^{r+1}$. On the compact enlarged disk the first derivative of each step is $\mathrm{Id}+O(|\epsilon|)$ and higher derivatives are $O(|\epsilon|)$. At order zero the error recurrence is $e_{j+1}\le(1+C|\epsilon|)e_j+C\epsilon^2$. The positive margin to the enlarged boundary closes the estimate by first exit. Differentiating compositions, derivatives of iterates stay bounded inductively by the same recurrence with forcing $O(|\epsilon|)$ from lower orders. For derivative differences the forcing is $O(\epsilon^2)$ by the inductive lower-order error bounds and the higher-derivative estimates. Discrete Grönwall gives the displayed statement.

Consequently $P_\epsilon^n$ approaches the **fixed** twist $(I,\theta)\mapsto(I,\theta+\operatorname{sgn}(\epsilon)\tau\omega(I))$ in all required finite norms, treating the two signs separately. The exact area-preserving iterate has the intersection property near interior circles. It extends injectively over their interiors, whose areas are preserved. Both the original and image curves enclose the central point for sufficiently small perturbation, by their winding and closeness to the chosen interior circle. Disjoint curves would be strictly nested, contradicting area equality. Use the local invariant curve theorem of Moser on a slightly smaller strip, choosing an interior Diophantine rotation in the fixed frequency interval and reflecting angle if needed. For sufficiently small parameter an essential invariant Jordan curve exists there for the **iterate**. Its interior maps onto itself by injectivity and the Jordan curve theorem. It contains a fixed smaller disk and lies inside a fixed larger disk. Intermediate returns stay in the tube by the displayed convergence, and intermediate continuous times by the single-bounce bounds. Repeating the block in both directions proves confinement. Invariance under the single return map was never required.

## 4. Size, scope and checks

A compact subdisk of positive area inside the proved region can be flowed for a fixed short interval from the transverse left mirror to obtain an open set (use its interior) of positive three-dimensional measure on the regular energy shell. This flow box persists uniformly by transversality and smooth convergence of the vector field at zero. Shrinking once gives a common open subset for all small parameters. Energy is regular since $H_s\ne0$ at that mirror. Varying $E,\mu$ slightly gives intervals by persistence of simple roots and the definite critical point. For the twist conclusion one may fix an interior Diophantine angle at the central parameters, and use the same strip and integrable comparison there. The perturbation induced by small parameter variation is uniformly small after the finite slow-time estimate. Thus the threshold may be taken uniform on sufficiently small closed parameter intervals. These measure statements concern ordinary smooth local coordinates, with any fixed smooth positive density, and do not specify a thermal weighting.

A separatrix, grazing mirror, chart overlap, or loss of a proper enclosing contour defeats steps of this proof. In particular an extremum of action in one label at fixed other label is insufficient. No numerical value of the threshold $\epsilon_0$, current limit, support fraction or loss rate follows here. Arbitrarily long validity in this model says nothing by itself about the truncation error relative to full Lorentz dynamics on the same interval.

## Literature and next checks

* [Burby, MacKay and Naik, Isodrastic magnetic fields for suppressing transitions in guiding-centre motion](https://arxiv.org/abs/2211.13367), §§1–2 and 5, gives the guiding-centre framework and distinguishes reduced longitudinal-action dynamics from exact transitions. This note works strictly inside a regular bouncing class.
* [Gelfreich and Vieiro, Interpolating vector fields for near identity maps and averaging](https://arxiv.org/abs/1711.01983) develops adiabatic invariants for symplectic maps. Their [Nekhoroshev theory and discrete averaging](https://arxiv.org/abs/2411.02190) treats exponentially accurate Hamiltonian embedding under stronger assumptions. The finite-order cancellation above needs no analytic extension.
* J. Moser, *On invariant curves of area-preserving mappings of an annulus* (1962), as stated in [Berglund, Perturbation Theory of Dynamical Systems, §3.3.3, Theorem 3.3.4 and remarks](https://arxiv.org/abs/math/0111178), supplies the external invariant curve theorem. The only application is to a fixed nondegenerate twist with the intersection property.
* First quantitative target for [finite bounce bounds](trapped-alpha-status.md) is a certified single-step $K$, $T_-$, domain margin and $\Delta$ for one common physical field and population. The all-time argument is qualitative. No novelty claim is made.
