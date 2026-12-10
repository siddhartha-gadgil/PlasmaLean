# How close must the ideal liner be?

Fix one tilted N-220 sheet, its two fields, and the full bent torus. A positive compression margin and a Diophantine **physical-time** exterior surface flow give a sufficient upper bound on the maximum gap to a rigid perfect conductor. The bound uses norms on the actual sheet. A numerical clearance would require numerical upper bounds on those norms and a lower bound on the full-flow Diophantine constant.

## Physical energy and the compression margin

Use physical area \(dA\), core volume \(U\), area \(S\), outward normal pointing into the vacuum, and \(Q=\partial_n q_+-\partial_n q_-\) with \(q=p+|B|^2/(2\mu_0)\). Let \(q_-^\ast=\|(-Q)_+\|_\infty\), \(\Gamma\) be the adiabatic index, and \(p>0\) the constant core pressure. For a real interface displacement \(\eta\), twice the ideal potential energy satisfies

\[
 K=2\delta W\ \ge\ \mu_0^{-1}(\|b_-\|_2^2+\|b_+\|_2^2)
          +\langle T\eta,\eta\rangle,\qquad
 T\eta=Q\eta+\frac{\Gamma p}{U}\mathbf1\int_\Sigma\eta\,dA .
\]

This uses a current-free core and vacuum, the rigid liner condition \(b_+\cdot n_{\rm liner}=0\), and Cauchy–Schwarz on core compression. The two magnetic norms use physical volume. Normalize \(\|\eta\|_{L^2(dA)}=1\), equivalently work with the Rayleigh quotient per squared surface trace. Then \(Q,m,B\) below have the dimensions of a pressure per length. The estimate scales homogeneously to any nonzero trace. [Energy identity and trace conventions](close-tilted-conductor.md)

Let \(F:(\mathbb R/2\pi\mathbb Z)^2\to\Sigma\) conjugate the constant vector \(\Omega\) to the actual exterior trace \(V\), so \(DF\,\Omega=V\circ F\). Normalize Haar measure \(d\lambda=d\theta_1d\theta_2/(2\pi)^2\) and write \(F_*d\lambda=\rho\,dA\). Thus \(\rho>0\), \(\int_\Sigma\rho\,dA=1\), and \(e=\rho/\|\rho\|_2\) has unit surface norm. Set

\[
 m=\frac{\Gamma p}{U}\left(\int_\Sigma e\,dA\right)^2+
         \int_\Sigma Qe^2\,dA>0,\quad
 B=\frac{\Gamma pS}{U}+\|Q\|_\infty,\quad
 g=\frac m4,\quad r=\min\left(\frac12,\frac{m}{8B}\right).
\]

Here \(\|T\|\le B\), since the rank-one operator uses the constant function of squared norm \(S\). In particular \(0<m\le B\). For any normalized trial with \(K\le g\), each magnetic norm is at most \(M=\sqrt{\mu_0(g+q_-^\ast)}\).

## Surface estimates and the thickness exponent

Fix the units of length and the surface Sobolev norms once. For example, use SI coordinates measured in metres and the graph norm induced by \(1-\Delta_\Sigma\), with derivatives taken with respect to these coordinates. Switching the reference unit requires recomputing the inhomogeneous norm constants. Use the following upper bounds in these same norms.

* \(C_{\rm in},C_{\rm out}\) bound the \(H^{-1/2}\) normal traces by the corresponding \(L^2\) magnetic norms, using the fixed core and a fixed exterior collar extension. The outer zero-flux condition permits the same constant at every smaller gap.
* \(C_F\) is the estimate for \(\|\eta\|_{H^{1/2}(\Sigma)}\) by \(\|\eta\|_2+\|\operatorname{div}_\Sigma(\eta H)\|_{H^{-1/2}}+\|\operatorname{div}_\Sigma(\eta V)\|_{H^{-1/2}}\). The noncollinear tangent fields give a frame. Put \(J=C_F[1+(C_{\rm in}+C_{\rm out})M]\).
* \(U_1\) bounds \(\psi\mapsto\psi\circ F^{-1}\) from \(H^1(d\lambda)\) to \(H^1(dA)\). \(U_{1/2}\) bounds \(\eta\mapsto z=(\eta/\rho)\circ F\) from \(H^{1/2}(dA)\) to \(H^{1/2}(d\lambda)\). These constants include the physical area, chart derivatives and, for \(U_{1/2}\), the density multiplier.

Suppose the whole vacuum gap is inside an injective outer normal tube of width \(d\), with \(d\|{\rm II}\|_\infty\le1/2\), using the principal-curvature operator norm. A test function extended constantly along normals has gradient bounded by \(2|\nabla_\Sigma\varphi|\), and the volume Jacobian per unit normal length is at most \(9/4\). Its gradient norm on the actual gap is at most \(3\sqrt d\,\|\nabla_\Sigma\varphi\|_2\). Green's formula, \(\operatorname{div} b_+=0\), the interface relation \(b_+\cdot n=\operatorname{div}_\Sigma(\eta V)\), and zero outer flux therefore give

\[
 \|\Omega\cdot\nabla z\|_{H^{-1}(d\lambda)}\le 3U_1 M\sqrt d.
\]

Indeed, testing the left derivative against \(\psi\) amounts to integrating \(-\eta V\cdot\nabla_\Sigma(\psi\circ F^{-1})\) against \(dA\). This also explains the division by \(\rho\). The normal-extension estimate needs neither a lower bound on the local thickness nor uniform derivatives of the liner.

Let \(w_k=(1+|k|^2)^{1/2}\), and use \(\|z\|_{H^s}^2=\sum_k w_k^{2s}|\hat z_k|^2\). Assume that for **every** \(0\ne k\in\mathbb Z^2\),
\[
 |\Omega\cdot k|\ge\gamma w_k^{-\tau},\qquad \gamma>0,\quad \tau\ge0 .
\]
Then \(\|z-\bar z\|_{H^{-(\tau+1)}}\le3U_1M\sqrt d/\gamma\), by squaring each directional frequency and summing. Hölder on the nonzero modes interpolates this with \(\|z-\bar z\|_{H^{1/2}}\le U_{1/2}J\). The fraction of the low norm is \(\theta=1/(2\tau+3)\). Consequently

\[
 \operatorname{dist}_{L^2(dA)}(\eta,\mathbb R\rho)
 \le \sqrt{\rho_{\max}}(U_{1/2}J)^{1-\theta}
          (3U_1M\sqrt d/\gamma)^\theta .
\]

The first factor follows by testing the distance with \(\bar z\,\rho\) and changing variables. A rotation number per cell gives only a slope. The full physical-time frequency includes the period of the flow around the entire device, and the Fourier estimate covers perturbations varying between cells.

## A sufficient standoff

With \(A=\sqrt{\rho_{\max}}(U_{1/2}J)^{1-\theta}\) and \(D=3U_1M/\gamma\), impose the tube conditions above and

\[
               0< d\ \le\ d_*=\left(\frac{(r/A)^{1/\theta}}{D}\right)^2 .
\]

The distance is then at most \(r\). Let \(u\) be the orthogonal projection of \(\eta\) onto \(\mathbb R\rho\). Pythagoras gives \(\|u\|^2\ge1-r^2\). The energy along this line is \(m\|u\|^2\), and changing a unit-ball argument of the quadratic form changes it by at most \(2B\|\eta-u\|\). Hence \(K\ge m(1-r^2)-2Br\ge m/2\), contradicting \(K\le m/4\). The result for all admissible displacements is \(2\delta W\ge (m/4)\|\eta\|_2^2\), strictly above this floor for nonzero traces. Zero-trace perturbations have nonnegative bulk energy.

The distance estimate scales as \(d^{1/(4\tau+6)}\). Fix the shaping, nonzero current, sheet and conjugacy before taking the gap small. The inverse frame bound can grow as the tilt shrinks. A compatible magnetic liner must actually exist inside the allowed tube; an accumulation of enclosing magnetic tori suffices for existence, while an engineering lower bound on clearance would require a separate comparison. Finite conductivity changes the outer flux condition. [Choice of magnetic liners](close-tilted-conductor.md) · [Finite-conductivity pulse model](tilted-resistive-pulse.md)

The Lean companion proves the squared small-divisor estimate, infinite-series interpolation, inversion of the standoff inequality, and control of the bounded quadratic form near its density line. Conjugacy, normal-trace extensions, frame and chart bounds, and the physical energy inequality are geometric inputs to the calculation. [QuantifiedLinerGap.lean](../../../PlasmaLean/Theory/Stability/QuantifiedLinerGap.lean)
