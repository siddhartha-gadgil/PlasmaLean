# A coil-count estimate from wall clearance

The [surface-current construction](coil-realization.md) gives an explicit rule for placing equally driven closed coils on the outer magnetic wall. The number needed to preserve the inner field can be estimated without tracing particles or solving an inverse coil problem. The estimate uses the wall area visible from the observation point and its distance.

Use the oriented equipotential contours \(\Gamma_t\) of the tangential vacuum potential on the outer wall \(\Sigma\). Its circle-valued period is \(L\), the spacing in that potential is \(\Delta=L/J\), and the current in each of the \(J\) contours is \(\Delta/\mu_0\). In physical units \(t\) has units of field times length. Let \(X\) be an interior point and \(e\) a unit Cartesian vector. With \(k_X(y)=(X-y)/|X-y|^3\), set \(f_e(t)=\oint_{\Gamma_t}(k_X\times e)\cdot dy\). Orient the contours so the sheet field in direction \(e\) is \((4\pi)^{-1}\int_0^L f_e(t)\,dt\). The finite-coil field \(B_J\) in that direction replaces the integral by the midpoint sum.

The tangential vector field \(V=\nabla_\Sigma\Phi/|\nabla_\Sigma\Phi|^2\) transports one level to the next at unit potential speed. Cartan's formula for the derivative of a closed curve integral gives only the exterior-derivative term; the integral of the exact term vanishes. In Euclidean coordinates \(\operatorname{curl}_y(k_X\times e)=(D_y k_X)e\) away from \(X\), and the operator norm is \(2/|X-y|^3\). Thus
\[
 \int_0^L |f_e'(t)|\,dt
 \le 2\int_0^L\int_{\Gamma_t}
       \frac{d\ell\,dt}{|\nabla_\Sigma\Phi|\,|X-y|^3}
 =2\int_\Sigma\frac{dA(y)}{|X-y|^3}.
\]
The midpoint error for a scalar function of bounded variation is at most \((\Delta/2)\int|f'|\). This follows by integrating the difference from the midpoint separately on the two half-intervals. Taking the supremum over \(e\) yields
\[
 \boxed{\ |B_J(X)-B(X)|\le
       \frac{\Delta}{4\pi}\int_\Sigma |X-y|^{-3}\,dA(y)\ } .
\]
The analogous bound for each Cartesian derivative of order \(p\) has right side \(C_p\Delta\int_\Sigma |X-y|^{-3-p}dA\), by differentiation of the same kernel. The estimate has no inverse wall-field factor, since the coarea Jacobian cancels it. It applies to the vacuum continuation on the inside, a positive distance from the source.

**Uniformity in the torus size.** In normalized units \(L=2\pi N\). Place \(M\) coils per cell, so \(J=NM\) and \(\Delta=2\pi/M\). Use the two inner collars and a small surrounding compact set separated from the outer wall by a fixed clearance \(d>0\). [Fixed annuli](fixed-radii.md) supplies this clearance uniformly for small amplitudes and sufficiently gentle bends. The outer KAM curves are uniformly \(C^1\)-close to a fixed circle on their narrower strip. The length and derivative of their one-cell suspension are bounded there. The bending metric on each cell consequently gives a uniform area bound \(A_0\). Number wall cells by their cyclic distance \(j\) from the section of \(X\). Outside a fixed number of neighboring cells the distance \(|X-y|\) is bounded below by \(c j\): the circular-axis chord is \(2N\sin(|\phi_X-\phi_y|/2)\), and both transverse displacements are bounded. The nearest cells contribute at most \(C A_0d^{-3-p}\). The others give a constant times \(A_0\sum_{j\ge1}j^{-3-p}\). All constants are independent of \(N\).

It follows that the interior field error in each required fixed \(C^p\) norm is \(O_p(1/M)\). The same estimate holds in a fixed smaller complex neighborhood of the inner collars. There the real-source kernel has a holomorphic branch because the imaginary displacement is less than a small fraction of the clearance. Its differentiated modulus is bounded by a constant times the same real-distance power. The bending coordinates and their first derivatives have uniform complex bounds on one translated cell. This gives the norm for the analytic invariant-circle argument as well.

**Sufficient scaling.** Fix the three radial collars first, then choose \(\epsilon\) small as in the common-field construction. Choose \(N\ge N_0(\epsilon)\) so that the cell Neumann field has the required errors on the inner compact set and collars. In particular the bent and straight fields can be made \(O(\epsilon^4)\)-close there on a narrower complex collar for each fixed amplitude. Choosing \(M\ge C\epsilon^{-4}\) with a sufficiently large constant supplies the strict strength margin in the \(O(\epsilon)\) ball. It also supplies a one-cell return-map error \(O(\epsilon^4)\). The straight map on the working collars has derivative \(I+O(\epsilon^2)\); this bound persists for the small perturbation. Accumulating the one-step error for \(m=\lfloor1/(2\pi\epsilon^2)\rfloor\) steps costs \(O(m\epsilon^4)=O(\epsilon^2)\) by discrete Grönwall on a narrower collar. The two fixed-rotation KAM inequalities therefore remain strict for the **field actually produced by the coils**. The interior magnetic tori and the Maxwellian mirror experiment can use an inner magnetic torus as their physical boundary. Positive standoff also permits smooth finite-cross-section currents giving exactly the filament field on the interior. [Coil construction](coil-realization.md) · [Thermal estimate](thermal-scaling.md)

## Fewer coils when the bend radius can be chosen last

The first-variation bound needs only one phase derivative. Periodic equal spacing also cancels low Fourier modes exactly. This gives a stronger **joint existence bound** if \(N_0(\epsilon)\) may be increased to control more boundary derivatives after fixing the amplitude. In normalized units, \(M=\lceil C(1+|\log\epsilon|)\rceil\) per cell suffices with that order of choices. This statement gives no fixed numerical bend radius at which the improvement takes effect.

Here are the regularity details. Write \(\alpha=(k_X\times e)\cdot dy\). Differentiating an integral over a closed level curve \(p\ge1\) times gives the integral of
\[
    (\mathcal L_V)^{p-1}\iota_V d\alpha .
\]
The first derivative follows by Cartan's formula modulo exact forms, and the subsequent derivatives follow by transport by \(V\). The formula depends only on the tangential restriction; to estimate the derivatives one can use the interior smooth field jets up to the wall. The derivative already present in \(d\alpha\) gives integrable spatial decay along the repeated device.

As comparison field take the pushforward \(\widetilde V_N\) of \(B_0/|B_0|^2\) from the straight periodic tube under the geometric bending map. Here \(B_0\) denotes the straight seed at the chosen amplitude. This field extends holomorphically to balls of fixed radius around every wall point, with bounded norm and bounded first derivative independent of small \(\epsilon\) and large \(N\). Indeed the seed is an explicit analytic Bessel series uniformly close to the longitudinal unit field on a fixed disk and a small complex collar. The denominator continues as \(B_0\cdot B_0\), uniformly away from zero. In local Euclidean coordinates translated and rotated at the centre of each cell the circular bending charts and their inverses have uniform analytic bounds. With fixed clearance the complex flow of \(\widetilde V_N\) stays in such a ball for \(|t|<a\) with uniformly bounded derivative for some \(a>0\). There the one-form \(\iota_{\widetilde V_N}d\alpha\) is bounded by \(C|X-y|^{-3}\), uniformly also for the complex observation collar used above. Cauchy estimates applied to its pullback by this flow bound the displayed order-\(p\) integrand by \(C A^p(p-1)!|X-y|^{-3}\) for the comparison field.

For each *finite* \(p\) the actual integrand is a polynomial expression in wall jets of \(V_N=B_N/|B_N|^2\) up to order \(p-1\), and in derivatives of \(d\alpha\) up to order \(p-1\). For that \(p\), all derivatives of the kernel on the clearance collar are bounded by a finite constant \(D_p |X-y|^{-3}\). All cells have identical pulled-back field jets. For each fixed \(\epsilon,p\), smooth Neumann convergence up to the fixed straight wall makes \(V_N-\widetilde V_N\) arbitrarily small in these jets as \(N\) increases. Choose \(N_0(\epsilon,p)\) to make the error in the integrand at most \(|X-y|^{-3}\). This argument needs control of finitely many actual derivatives at a time. Coarea contributes only the bounded factor \(|B_N|\). The summable wall integral already proved therefore gives
\[
    \int_0^L |f_e^{(p)}(t)|\,dt \le C_0 A_0^p p!
\]
for this \(p\), with \(C_0,A_0\) independent of \(\epsilon,p,N\) after the corresponding choice of \(N_0\). The constants used to decide *how large to take \(N\)* may grow freely with \(p,\epsilon^{-1}\).

For \(p\ge2\), Fourier integration by parts and midpoint aliasing bound the quadrature error by \(2\zeta(p)(\Delta/(2\pi))^p\int_0^L|f_e^{(p)}|\,dt\). In the present units this is at most \(C_1(A_0p/M)^p\). Choose an integer \(p\ge 5|\log\epsilon|+2\), for example the ceiling of that expression, then \(M=\lceil e A_0p\rceil\) with a sufficiently large fixed prefactor. The error is \(O(\epsilon^5)\), smaller than the required \(\epsilon^4\) margin for sufficiently small amplitudes. Only then take \(N\ge N_0(\epsilon,p)\). This is why the uniform logarithmic *sufficient count* does not require asserting analytic phase convergence for a previously fixed bent device. For \(p\) fixed in advance the same argument gives the simpler sufficient count \(C_p\epsilon^{-4/p}\).

## A conductor limit on a fixed winding surface

Let \(b_*=\inf_\Sigma |B|>0\) in physical units. The next equipotential is within path length \(\Delta/b_*\) along the surface phase flow. Disjoint equal-radius round conductor tubes about neighboring centre lines therefore have radius at most \(\Delta/(2b_*)\). Each carries current \(\Delta/\mu_0\). Integrating normal current density over a cross-section gives the necessary bound
\[
     \|j\|_\infty\ \ge\ 4b_*^2/(\pi\mu_0\Delta).
\]
One-layer refinement at a fixed size thus consumes a physical current-density margin. Under the dilation \(x\mapsto \lambda x\), fixing field strength preserves transform, multiplies all lengths and each circuit current by \(\lambda\), and divides both current density and curvature by \(\lambda\). Coil count, footprint and circuit current must be assessed together. All sufficient counts above have uncomputed constants. [Boundary current-potential construction in the literature](https://arxiv.org/html/2604.12339v1) · [Approximation by wires](https://arxiv.org/pdf/1602.03142#page=9)

The [uniform aspect-ratio estimate](aspect-ratio.md) obtains the same logarithmic count at a sufficient aspect ratio of order ε⁻⁴ for the two-mode seed by estimating the strip swept between actual and transported contours.
