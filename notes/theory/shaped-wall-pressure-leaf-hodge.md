# The marked tori require a change of field or pressure-surface spacing

| Field | Value |
|---|---|
| ID | N-250 |
| Kind | Equilibrium obstruction and a necessary condition for warped pressure surfaces |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220, N-235, N-237, N-238 |
| Dependency requirement | The actual harmonic N-220 field, its two embedded marked tori, their fixed-cell convergence and the signed finite packet |
| Produces | A positive field-change floor for distance-stratified scalar pressure and an alternative in terms of angular variation of normal spacing |
| Status | Manuscript proof for the surface geometry and packet limit. Lean proves the regular-leaf tangencies, coordinate flux reduction, integral estimates, numerical margin implication and orbitwise spacing bound. |
| Last updated | 10 December 2026 |

**Around either marked N-220 torus, a smooth scalar-pressure equilibrium with pressure varying solely with signed distance must change the magnetic field by more than \(4B_0\epsilon\) somewhere on each sufficiently close active pressure surface.** Here \(B_0\) is the guide-field scale and \(\epsilon>0\) is the original sufficiently small wall amplitude. The comparison is to the actual core guide \(H\) continued into its vacuum collar. The pressure slope can be arbitrarily small, the current can be distributed throughout the pressure gradient, and the proof permits both magnetic periods to change. Warping the pressure surfaces gives an alternative, with a quantitative requirement on their normal spacing. [Actual marked tori and field expansion](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [KAM embedding regularity budget](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

## Two conditions on a regular leaf

Let \(z\) be signed Euclidean distance to a smooth closed reference surface \(\Sigma\), let \(p=P(z)\), and suppose \(P'(z_0)\ne0\). Throughout an open band about \(z_0\), static scalar ideal MHD gives
\[
J\times B=\nabla p,\qquad B\cdot n=J\cdot n=0,\qquad
\operatorname{div}B=0,\qquad \mu_0J=\operatorname{curl}B .
\]
Use normal coordinates \((q^1,q^2,z)\) with area density \(A(q,z)\) on the parallel leaves. Their volume density is also \(A\). Ambient divergence in these coordinates has numerator \(\partial_i(A B^i)+\partial_z(A B^z)\), where the first term sums over the two tangent coordinates. The second term vanishes because \(B^z=0\) on a **band**. Thus \(\operatorname{div}_{\Sigma_z}B=0\). The normal curl identity gives \(d_{\Sigma_z}(B^\flat|_{\Sigma_z})=0\) from \(J\cdot n=0\). The tangential one-form on each active leaf is therefore closed and co-closed for its induced Euclidean metric. In particular every smooth periodic test \(\varphi\) satisfies
\[
\int_{\Sigma_z}\langle B,\nabla_{\Sigma_z}\varphi\rangle\,dA=0. \tag{1}
\]
Tangency on just one invariant torus implies neither co-closure nor (1). For general toroidal first integrals the invariant surface measure and physical area differ. [Perrella, Pfefferlé and Stoyanov, *Rectifiability of divergence-free fields along invariant 2-tori*](https://doi.org/10.1007/s42985-022-00182-3)

## The actual guide fails the co-closure test

Use the N-220 unit minor length and unit guide field. The dimensionless straight-cell coordinates are \((x,y,s)\) with \(s\) of period \(2\pi\) per cell. The embedded bent metric is \(dx^2+dy^2+(1+\kappa x)^2ds^2\), with \(\kappa=O(\epsilon^2)\). On the compact annular collar, the magnetic potential is \(s+\epsilon f+O_{C^2}(\epsilon^2)\) modulo its period. A marked torus in a cell tends in \(C^2\) to \(r=A\); the two limiting radii are about 0.47278 and 0.52164. This uses convergence of the rotation-conjugated section in fixed high finite norms and smooth single-cell suspension. It does not differentiate the KAM torus with respect to \(\epsilon\). The repeated surface is invariant under the one-cell isometry. [Field expansion and actual radii](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Fixed-norm estimates and one-cell symmetry](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md)

On the marked torus itself, \(H\) is tangent. For its outward Euclidean unit normal \(n\), the orthonormal divergence trace gives
\[
\operatorname{div}_{\Sigma} H=-\langle\nabla_nH,n\rangle,\qquad
\epsilon^{-1}\langle\nabla_nH,n\rangle\ \longrightarrow\ f_{rr}(A,\theta,s)
\quad\text{uniformly in one cell}. \tag{2}
\]
Indeed the Hessian of the unperturbed potential \(s\) in the bent metric costs \(O(\kappa)\); \(n\to e_r\) uniformly, and the \(C^2\) expansion controls the perturbed Hessian. No first-order normal displacement of the torus needs to be computed. The trace of \(H^\flat\) is closed because the ambient field is vacuum.

The same test persists on actual parallel offset leaves. At fixed \(z\), \(H\) can have a normal component. With \(H^\top=H-(H\cdot n)n\),
\[
\operatorname{div}_{\Sigma_z}H^\top=-\langle\nabla_nH,n\rangle
                 -(\operatorname{div}_{\Sigma_z}n)(H\cdot n).
\]
The second fundamental forms are bounded uniformly in a fixed small tubular interval by the \(C^2\) convergence and the normal-graph formula. Since \(H\cdot n=0\) at \(z=0\), the ambient \(O(\epsilon)\) derivative bound on \(H\) and parallel transport of \(n\) on a normal segment give \(H\cdot n=O(\epsilon |z|)\). In these normal coordinates the first term divided by \(\epsilon\) differs from \(-f_{rr}(A,\theta,s)\) by \(O(|z|)+o(1)\), uniformly for small \(|z|\). This uses smoothness of the **known finite packet** on the collar, and the fixed-cell remainder of the potential in \(C^2\). Thus the order-\(\epsilon\) signal survives offset motion. The unknown equilibrium never enters these derivative estimates.

## One Fourier test, two field-change bounds

Use \(\varphi(q)=\sin(2\theta-2s)\) on the marked torus and transport it unchanged along its unit normals. The sine is defined by physical cell coordinates, hence single-valued over the full device. Write \(\langle\cdot\rangle_\Sigma\) for **physical area average**. On the unit cylinder \(A\,d\theta\,ds\) is the area measure. The finite packet uses the basis \(U_j(n,r)\sin(j\theta-ns)\), where \(U_j=2^j j!I_j(nr)/n^j\). Orthogonality over a cell selects the single actual coefficient \(a_{22}>0\); no cancellations with the other helicities occur. Integration by parts with (2) gives the limits on the marked surface
\[
\begin{aligned}
\epsilon^{-1}\langle H\cdot\nabla_\Sigma\varphi\rangle_\Sigma
   &\longrightarrow \tfrac12 a_{22}U_2''(2,A),\\
\langle|\nabla_\Sigma\varphi|\rangle_\Sigma
   &\longrightarrow \tfrac{2}{\pi}k_A,\qquad
\langle|\nabla_\Sigma\varphi|^2\rangle_\Sigma^{1/2}
   \longrightarrow k_A/\sqrt 2,\quad k_A=\sqrt{4/A^2+4}.
\end{aligned}
\]
A prime on \(U_2\) differentiates the physical radial argument \(r\). The \(O(|z|)+o(1)\) estimates and the area and tangential-metric convergence give these same limits with that error on small offsets. Repetition multiplies numerator and physical area by the same cell count.

The existing rational Bessel-series checker gives \(8.5728<a_{22}<8.5730\). On the two certified radius intervals its output for \(a_{22}U_2''(2,A)\) lies, respectively, in \((25.36105,25.36106)\) and \((27.29767,27.29768)\). To reproduce, take the first dictionary from \(\texttt{device_coefficients()}\), its element \((2,2)\), and the intervals \(\texttt{radius(f,4727775906,8)}\) and \(\texttt{radius(f,5216421740,2)}\). With \(U,U'\) from \(\texttt{radial(2,2,A)}\), apply the Bessel equation \(U''=(4+4/A^2)U-U'/A\) in the same outward interval arithmetic. [Actual signed coefficients](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py) · [Radius and radial evaluation](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/shell_pressure_rank.py)

By (1), the entire measured pairing is carried by \(H-B\). Its absolute value is at most \(\|H-B\|_\infty\langle|\nabla\varphi|\rangle\); it is also at most the product of the area-RMS field change and area-RMS test gradient. On the marked tori, the respective asymptotic lower coefficients are

| Mark | Uniform change divided by \(B_0\epsilon\) | Area-RMS change divided by \(B_0\epsilon\) |
|---|---:|---:|
| Inner | \(\pi a_{22}U_2''/(4k_A)\simeq4.25676\) | \(a_{22}U_2''/(\sqrt2\,k_A)\simeq3.83243\) |
| Outer | \(\pi a_{22}U_2''/(4k_A)\simeq4.95788\) | \(a_{22}U_2''/(\sqrt2\,k_A)\simeq4.46366\) |

For a common strict constant, first choose a sufficiently small dimensionless offset bound \(z_0>0\), then take \(\epsilon>0\) sufficiently small. On either mark and all \(|z|<z_0\), the normalized signed pairing exceeds \(12.5\epsilon\) and the mean normalized test gradient is below \(3.1\). Every field satisfying (1) obeys \(\|B-H\|_\infty>4 B_0\epsilon\) there. Physical dilation by a factor \(D\) with template minor length \(\ell_0\) scales the physical gradient and the area-normalized signed pairing by \((D\ell_0)^{-1}\), the latter also by \(B_0\). Their ratio is unchanged. The physical offset restriction becomes \(|z_{\rm phys}|<z_0D\ell_0\). The unnormalized surface \(L^2\) bound carries an additional square root of area.

This excludes any fixed-geometry, diminishing-pressure family that converges uniformly to \(H\) through the active, distance-stratified layer. It also excludes a continuous match to \(H\) on a nearby parallel lip if active leaves accumulate at that lip, regardless of the field elsewhere in the transition. The test on the marked torus itself can only be imposed if it is active or an active limit. A force-free buffer of finite field change between the protected core and pressure gradient is a different boundary value problem. More generally on a fixed torus the ordinary Hodge decomposition identifies the gradient component of \(H^\top\) as the least surface-\(L^2\) correction needed to enforce co-closure. On the magnetic marked torus this correction can preserve all periods because \(H^\flat\) is already closed. Recovering a full smooth equilibrium in a neighborhood adds the normal force equation.

## What the spacing of freely moving leaves must do

Write a general regular geometric foliation as \(X(q,t)\) with positive normal spacing \(u=n\cdot\partial_t X\). Tangential motion of these coordinates does not change the identity \(dV=u\,dA\,dt\). On active leaves scalar force balance still makes \(B\) and \(J\) tangent, giving
\[
d_{\Sigma_t}(B^\flat|_{\Sigma_t})=0,\qquad
\operatorname{div}_{\Sigma_t}(uB)=0,\qquad B(\log u)=-\operatorname{div}_{\Sigma_t} B . \tag{3}
\]
When pressure is flat at the lip, \(t\) may be a regular geometric transverse coordinate with \(p=P(t)\). Its spacing need not be \(1/|\nabla p|\) at the limiting lip. A reparametrization of the leaf label multiplies \(u\) by a positive constant on each leaf. Normalize this freedom, for example by \(\langle u\rangle_{\Sigma_t}=1\). When the trace is \(H\) on the marked torus, the ratio of two smooth positive solutions of (3) is constant along its dense irrational flow and hence constant everywhere. A positive invariant density does exist on this torus from its physical-flow conjugacy. In physical-flow linearizing coordinates \(H=X_*\omega\) its area density is \(A(q)\), so the unique normalized spacing is proportional to \(1/A(q)\). In a suspension with \(H=cX_*(\iota,1)\) the corresponding formula is proportional to \(1/(Ac)\). The field direction alone does not set this normalization. [Physical magnetic time on the marked torus](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md) · [Surface pressure-jet equation](../reasoning/2026-12-10-shaped-wall-equilibrium/pressure-continuation.md)

On any such leaf, (3) makes \(\int_\Sigma u B\cdot\nabla_\Sigma\varphi\,dA=0\). Consequently the one measured pairing of \(H\) pays for either a field change or an angular variation of spacing:
\[
\frac{\big|\int_\Sigma H\cdot\nabla_\Sigma\varphi\,dA\big|}
     {\int_\Sigma|\nabla_\Sigma\varphi|\,dA}
\ \le\ \|H-B\|_\infty+\|1-u\|_\infty\,\|B\|_\infty .
\]
On the actual marked torus, or on parallel leaves as above, the left side exceeds \(4B_0\epsilon\). In particular, a warped foliation passing through the marked torus with trace exactly \(H\) requires \(\|1-u\|_\infty>4B_0\epsilon/\|H\|_\infty\). The weak pairing requires only \(C^0\) control of \(B,u\); its continuity under movement of a test leaf uses \(C^1\) control of that leaf and of the pulled-back test. At a fixed shaped device the same strict test persists on sufficiently \(C^1\)-close warped leaves with a strict margin. If shaping tends to zero simultaneously, arbitrary \(C^1\) movement must be small enough relative to the order-\(\epsilon\) signal; the offset result used the stronger parallel geometry to establish uniformity.

The angular spacing variation also has a local interpretation. On any positive physical-flow time interval where \(-\operatorname{div}_\Sigma H\ge a>0\), one has \(u(T)/u(0)\ge e^{aT}\). Such intervals exist by (2) and the nonzero packet mode, whose mean in \(s\) vanishes. Transfer across a short segment is enough. Equations (1)–(3) give a necessary trace and spacing test even when the permissible toroidal current changes. They do not exclude smooth equilibria with appropriately warped leaves, establish existence of those equilibria, or transfer the sharp-sheet C3 theorem to a volume current. [Ideal stability assumptions for the sharp sheet](shaped-wall-tilted-sheet.md) · [Lean surface tests and growth inequality](../../PlasmaLean/Theory/Equilibrium/PressureLeafHodge.lean)

[The warped construction](shaped-wall-warped-pressure-jet.md) realizes the required spacing to all transverse orders at either original torus. [The integrated pressure equation](shaped-wall-poloidal-current.md) fixes the required circulation change over a finite pressure drop.
