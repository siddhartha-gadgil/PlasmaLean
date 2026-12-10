# Four tangent planes exclude an axisymmetric field on each original magnetic torus

| Field | Value |
|---|---|
| ID | N-315 |
| Kind | Fixed-surface obstruction and a lower bound on the three-dimensional field correction |
| Addresses | G-1, G-8, Q-30, Q-39 |
| Depends on | N-220 for the field and the two marked tori, N-236 for the one-cell graph expansion, N-254 for the meridional-period test, N-305 for the axisymmetric pressure core, N-307 for its lifted winding |
| Status | Lean proves the four-normal obstruction for the native field-torus predicate and the finite-error inequalities. A rational interval certificate checks the two limiting matrices. The passage from the limiting magnetic graphs to the actual vessel is an analytic argument below. |
| Last updated | 11 December 2026 |

On either of the two original N-220 magnetic tori, four points at the same cylindrical radius and height have tangent planes that admit no common nonzero vector in co-rotating cylindrical coordinates. An axisymmetric field therefore fails the project's C1 test on **either marked surface**, for any winding value and any enclosed current allowance. Both surfaces lie inside the hot plateau of the N-305 five-tesla pressure core. Modifying the field only outside that core cannot recover the original marks. The result also bounds the size of the nonaxisymmetric field needed *inside* the core. [Original marked surfaces](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Pressure core](shaped-wall-dirichlet-pressure-pedestal.md) · [Lean module](../../PlasmaLean/Design/MarkedNormalCrossings.lean)

## Four points on one circle

Use polar coordinates in the meridional disk and cell coordinate \(s=N\phi\). The metric in minor-length units is \(dr^2+r^2d\theta^2+h^2ds^2\), with \(h=1+r\cos\theta/N\). Write \(r=w_\epsilon(\theta,s)\) for either original mark, \(\bar w_\epsilon(\theta)\) for its mean in \(s\), and \(A\) for its limiting radius. The magnetic graph equation gives, in \(C^1\) on the cell,
\[
  (w_\epsilon-\bar w_\epsilon)/\epsilon\longrightarrow
  G_A(\theta,s)=\sum_{j,n}\frac{f'_{jn}(A)}{n}\cos(j\theta-ns).
\]
Here the signed radial potential \(f_{jn}\) includes the corresponding coefficient of the degree-five wall packet. This convergence follows by integrating the zero-mean part of the tangency equation over one cell. The longitudinal mean and its angular derivative may have changes larger than \(\epsilon\). [One-cell derivation](../reasoning/2026-12-10-shaped-wall-equilibrium/fixed-shell-rank.md) · [Signed packet and amplitude convention](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

Fix \(\theta=0\) and set \(r_\epsilon=\bar w_\epsilon(0)\). The certificate below isolates two simple positive-phase roots \(s_1,s_2\in(0,\pi)\) of \(G_A(0,s)=0\). Evenness gives two further roots \(2\pi-s_i\). A change of sign and the nonzero derivative in each bracket give four actual phases \(s_{i,\epsilon}^\pm\) at which \(w_\epsilon(0,s)=r_\epsilon\). The positive and reflected phases converge separately as \(\epsilon\) decreases. All four points have **exactly** \(R=R_0+\ell r_\epsilon,\ Z=0\) at every sufficiently small positive amplitude. Their laboratory azimuths differ.

For each pair take the difference of the graph slopes at its two actual phases,
\[
 (a_i,b_i)=\frac1{2\epsilon}
 \big(w_\theta(s_{i,\epsilon}^+)-w_\theta(s_{i,\epsilon}^-),
      w_s(s_{i,\epsilon}^+)-w_s(s_{i,\epsilon}^-)\big).
\]
The mean cancels exactly. Both \(G_\theta(0,s)\) and \(G_s(0,s)\) are odd. Hence \((a_i,b_i)\to(G_\theta(0,s_i),G_s(0,s_i))\). With \(x=\cos s\), the checker uses a rational bracket of half-width \(10^{-7}\) about each listed center. It bounds \(\sin s\) by integer square roots, evaluates the trigonometric polynomials by recurrence, checks opposing endpoint signs and encloses the slopes across the whole bracket. The radius intervals and the radial Bessel factors include the signed coefficient uncertainties.

| Mark | Centers in \(x\) | Lower bound on \(a_1b_2-b_1a_2\) in the limit | Upper bound on \(\lvert a_1\rvert+\lvert a_2\rvert\) in the limit |
|---|---|---:|---:|
| Inner | \(-0.05947431,\ -0.25329619\) | 600,000,000 | 110,000 |
| Outer | \(-0.05848933,\ -0.24612345\) | 3,000,000,000 | 240,000 |

Each interval inequality is strict, so the same bounds hold for the actual paired slopes for sufficiently small shaping. This limiting argument gives an existential amplitude threshold. The bounds use the packet normalization of N-220. [Executable certificate](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/marked_normal_crossings.py)

## A lower bound on the field correction

The normal equation at each sample in the orthonormal cylindrical frame co-rotating with that sample is
\[
       B_r-w_\theta B_\theta/r_\epsilon-w_s B_\phi/h=0 .
\]
For an axisymmetric field all three components are shared at the four points. Subtract the two equations in each pair. The nonzero determinant forces \(B_\theta=B_\phi=0\), and a single original equation then gives \(B_r=0\). A field torus in the project's cylindrical parametrization has nonzero toroidal angular speed everywhere, including these four points. This contradiction survives every reparametrization of the marked image and includes rational trial windings. In Lean the angular speed is \(B\cdot\nabla\phi\), and \(B_\phi/h=R_0(B\cdot\nabla\phi)\) at the samples. The defining function may be taken to be \(\ell(r-w)\) in a neighborhood of the torus, with a cutoff supported in its coordinate chart. [Field-torus and embedded C1 definitions](../formalization/00-model-contracts.md)

For a three-dimensional field tangent to the mark let \(V\) be any proposed common co-rotating comparison vector. Let \(d\) be the largest Euclidean distance from \(V\) to the four sampled vectors, using the co-rotating frames. Since \(w_\theta,w_s\to0\) and \(r_\epsilon\to A>0\), each of the four graph covectors has norm at most two. Subtract the two residuals in each pair to obtain
\[
   \epsilon |a_i V_\theta/r_\epsilon + b_i V_\phi/h|\le 2d .
\]
Eliminating \(V_\theta\) gives \(\epsilon |a_1b_2-b_1a_2|\,|V_\phi|/h\le 2d(|a_1|+|a_2|)\). Inserting \(h\le 1.01\) yields
\[
 d\ \ge\ 2600\epsilon |V_\phi|\quad\text{on the inner mark},\qquad
 d\ \ge\ 6100\epsilon |V_\phi|\quad\text{on the outer mark}.
\]
For a reference with **5 T toroidal component at the sampled radius**, at least one sample requires \(13{,}000\epsilon\) T on the inner mark and one requires \(30{,}500\epsilon\) T on the outer mark. The N-305 calibration of 5 T is on its magnetic axis. Applying the inequality to that specific field uses its toroidal component at each sampled radius. These are local vector differences at fixed coordinates. Converting them to a volume-integrated energy or a current density would require additional estimates.

The original harmonic guide provides a positive control. It is tangent to both original marks. In the normalized one-cell metric its deviation from the constant longitudinal comparison field is \(O(\epsilon)\) by regularity of the Neumann solution at the circular cell, with curvature \(O(\epsilon^2)\). Thus the order of the local lower bound is attained for tangency and a nonzero longitudinal field. It gives no prescribed pressure change. The N-305 candidate has its own admissible surfaces under the general C1 definition. The four-point obstruction applies when an original geometric surface is retained. [Original Neumann construction](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Earlier winding comparison](shaped-wall-finite-transform-ordering.md)
