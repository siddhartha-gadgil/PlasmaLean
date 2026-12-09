# A common vacuum field with a magnetic well and rotational transform

A mirror term can trap particles but leave the field-line return map equal to the identity. A single helical quadrupole generates transform but has constant field strength on the axis. Combining two helical modes with a specified relative amplitude changes both conclusions on the same field.

## Straight periodic model

Use cylindrical coordinates $(r,\theta,s)$ with $s$ of period $2\pi$. Work in the flat product metric. For small $\epsilon>0$ take $a=\epsilon^2/4$ and
\[
 \Phi=s+a I_0(r)\sin s+
 \epsilon\left[4I_2(r)\cos(2\theta-s)+\tfrac12 I_2(2r)\cos(2\theta-2s)\right].
\]
The modified Bessel equation gives $\Delta\Phi=0$ term by term. The field $B=\nabla\Phi$ is single-valued with period $2\pi$ in the potential around the tube. In a small tube $B_s>0$. The straight axis is a magnetic line.

**Why these parents combine.** To quadratic order in the transverse coordinate $v=(x,y)$, the traceless Hessian of $\Phi$ is $\epsilon[S_1(s)+\tfrac12 S_2(s)]$ where
\[
 S_j(s)=\begin{pmatrix}\cos(js)&\sin(js)\\ \sin(js)&-\cos(js)\end{pmatrix}.
\]
At $s=\pi$ their sum is $-\tfrac12\operatorname{diag}(1,-1)$, while the $s$ derivative of the sum vanishes. The factor $1/2$ is forced by the derivative-cancellation equation for these frequencies. Consequently the quadrupole produces transverse restoring curvature of $|B|$ through $|B_\perp|^2$ without an indefinite transverse quadratic term from $\partial_s\Phi$ at this phase. The trace part of the transverse Hessian also vanishes at $\pi$.

At $(0,\pi)$ write $b=1-a>0$. The quadratic part of $|B|-b$ there is
\[
 \tfrac a2(s-\pi)^2+
 \left(\frac{\epsilon^2}{8b}-\frac a4\right)(x^2+y^2).
\]
Mixed axial–transverse terms vanish because the field strength is even under $v\mapsto-v$. For $0<\epsilon<2$ the point is a strict nondegenerate three-dimensional minimum. Only small $\epsilon$ will be used in the return-map proof. A sufficiently small surrounding sphere therefore has strictly greater strength than its centre. The energy inequality $|B(X(t))|\le H/\mu$ gives a compact particle trap for an open set of low-parallel-energy births. This argument tolerates arbitrary azimuthal drift.

**Why the axis is elliptic.** Linearize $dv/ds=B_\perp/B_s$ at $v=0$. The coefficient matrix is
\[
 -\frac{b'(s)}{2b(s)}\,I+
 \frac{\epsilon}{b(s)}(S_1(s)+\tfrac12 S_2(s)),\qquad b(s)=1+a\cos s .
\]
The scalar term integrates to zero on one circuit and commutes with everything. In the remaining term replacement of $1/b(s)$ by 1 costs $O(\epsilon^3)$ uniformly. The first-order mean vanishes. In the second-order time-ordered integral the symmetric product part is zero because the total first-order integral is zero. In the commutator part $[S_n(t),S_m(u)]=2\sin(nt-mu)J_0$ with $J_0$ the positive quarter-turn. Integration over $0<u<t<2\pi$ eliminates the cross frequencies and gives $2\pi/n$ at frequency $n$ after the factor $1/2$. Thus the derivative of the one-cell return has
\[
 M=I+(9\pi/4)\epsilon^2J_0+O(\epsilon^3),\qquad \det M=1.
\]
The determinant statement also follows directly from the trace of the original equation. Since $\det(M-I)=2-\operatorname{tr} M>0$ at order $\epsilon^4$ and the trace is close to 2, the fixed point is elliptic. Its signed small rotation in turns is $9\epsilon^2/8+O(\epsilon^3)$. The angle varies continuously and reaches an interval of positive values. Choose a value with a Diophantine rotation number. This choice is existential.

## Transfer to an embedded Euclidean solid torus

The following is an informal existence argument using published elliptic fixed-point theory and elliptic regularity. It yields a finite-aspect-ratio member existentially. It gives no numerical aspect ratio or thermal fraction.

1. The straight field-line map is real analytic and preserves the positive transverse area $B_s\,dx\,dy$. A local analytic change of planar coordinates straightens that area. For a selected Diophantine angle, the elliptic fixed point is accumulated by smooth invariant Jordan curves with quasiperiodic dynamics. Choose one sufficiently close to the axis that its rotation in the natural lift remains positive. It surrounds the axis and its flow-out gives a smooth invariant boundary. Its enclosed periodic solid tube $D$ is fixed from here on. One needs smoothness for the elliptic boundary problem; smooth invariant curves suffice. [Rüssmann](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/stability-of-elliptic-fixed-points-of-analytic-areapreserving-mappings-under-the-bruno-condition/D29E15156F2F5A518C6DF7A7ADB8EDA7) · [Fayad–Krikorian](https://www.numdam.org/item/?id=ASENS_2009_4_42_2_193_0)
2. Repeat the cell $N$ times and bend its axis around a Euclidean circle of radius $N$. In the cell coordinates the induced metric is $g_N=dx^2+dy^2+(1+x/N)^2ds^2$. For all sufficiently large integers $N$ the swept tube embeds, since its fixed transverse extent is less than $N$ and the toroidal angle advances monotonically. Specify circulation $2\pi$ per cell. The physical field is the metric dual of the corresponding harmonic Neumann one-form on the same smooth cell. Periodic continuation makes it a smooth Euclidean vacuum field tangent to the boundary of the full torus. The straight seed is the normalized tangent harmonic form at $1/N=0$.
3. For clarity, solve for a mean-zero correction $u_N$ in the potential $\Phi+u_N$. In weak form,
\[
 \int_D A_N du_N\cdot dv=-\int_D (A_N-A_0)d\Phi\cdot dv .
\]
Here $A_N$ is the uniformly elliptic coefficient density. This is a compatible conormal Neumann problem. Coercivity modulo constants gives $H^1$ convergence. Standard smooth Neumann estimates on the fixed compact cell and smooth convergence of the coefficients and boundary conormal give convergence of any fixed finite number of derivatives, including up to the boundary. Constants can depend on the chosen straight tube. The convergence is uniform on each of its $N$ copies because the data repeat. [Harmonic fields and smooth dependence on geometry](https://arxiv.org/abs/2406.08178)
4. Choose a closed coordinate ball $U$ around the straight field-strength minimum, strictly inside $D$, with $\inf_{\partial U}|B_0|>|B_0(0,\pi)|$. Choose a smaller spatial birth ball and a nonempty parallel-velocity interval so that the supremum of $H/\mu$ on their closure lies strictly below this boundary value. Fix a compact positive magnetic-moment interval and fixed mass/charge, shrinking the velocity interval if needed. By the field convergence the same choices and strict gap work for all sufficiently large $N$. The embedded images of the birth data have positive volume. For each actual guiding-centre orbit energy and magnetic moment exclude first contact with $\partial U$. On the vacuum band $B^*_\parallel=|B|$ because $b\cdot\operatorname{curl}b=0$ for $b=B/|B|$. The nonvanishing field, bounded parallel velocity and smooth ODE on this compact set yield confinement for all time in the static collisionless model. The finite spatial excursion follows from the diameter of $U$ in the physical metric.
5. On the boundary the physical flow retains a positive $s$ velocity and its one-cell circle map converges to the straight boundary map. Rotation number is continuous for orientation-preserving circle homeomorphisms with continuously chosen lifts. The positive lifted one-cell turn therefore persists, and in the transported periodic framing the full $N$-cell return has $N$ times that translation number. Rational rotation after bending remains possible. A prescribed Diophantine condition or two nested certified physical tori receives no quantitative estimate from this argument.

This provides a common mechanism for three desirable properties: Euclidean vacuum on a bounded embedded torus, winding on its magnetic boundary, and all-time spatial confinement of an open set of mirror births on the same field. An orbit localized near one magnetic-strength minimum can cover very little of a predeclared thermal distribution. The tube and magnitude of its margins depend on an existential KAM boundary. The current-free witness, transform framing, regular first-well interpretation and birth population would each need translation to the project's contracts before making a candidate-level Lean claim. Finite pressure, coil realization and operating performance remain separate problems. [Project band acceptance criteria](../../theory/band-form-fixed-inputs.md)

The [independent twist calculation](helical-review.md) and the [fixed-radius proof](fixed-radii.md) strengthen the boundary argument above to two separated interior invariant tori in the same field. The [Maxwellian estimate](thermal-scaling.md) bounds how much of a specified full-device distribution reaches the local well and how quickly the selected particles reverse.
