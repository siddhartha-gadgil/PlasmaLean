# Can the cold gas sustain a force-free current around the pressure core?

| Field | Value |
|---|---|
| ID | N-309 |
| Kind | Kinetic current obstruction, magnetic departure at ignition and anisotropic stress requirement |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-275 common-rate relativistic collision model and shaped conducting wall, N-294 vacuum obstruction, N-297 odd current carriers, N-299 dilute launch, N-305 pressure pedestal |
| Status | The manuscript derives the kinetic moment, boundary identities and relative vector potential. Lean verifies the neutral target cancellation, magnetic projection, spatially integrated current derivative, anisotropic stress budget, Maxwell derivative and cubic departure estimate. |
| Last updated | 11 December 2026 |

Consider a smooth magnetic field that extends the N-305 current-free collar to the conducting wall through a **constant-pressure, current-carrying mantle**. Grant existence of this force-free field. An odd adjustment to the cold deuteron and electron momentum distributions can supply its Ampère current at ignition while preserving both species' even moments. Under the N-275 collision law, the same magnetic field cannot remain static on any positive time interval starting at that launch. In fact, a signed integral of the actual magnetic field changes at **third order in time**, even when the subsequent electric field and displacement current are free to evolve. Neither a lower bound on current density nor an upper bound on machine size is required. [Cold species and collision model](shaped-wall-causal-burn.md) · [Odd current preparation](shaped-wall-reactive-field-slew.md) · [Interior pressure equilibrium](shaped-wall-dirichlet-pressure-pedestal.md) · [Lean proofs](../../PlasmaLean/Design/ColdMantleCurrent.lean)

## Hypotheses at ignition

Let \(M\) be the physical mantle, diffeomorphic to \(T^2\times[0,1]\), between an inner magnetic torus and the actual stationary perfectly conducting outer wall. Suppose \(B_0\) is a smooth solenoidal field tangent to both boundaries and
\[
 J_0=\mu_0^{-1}\operatorname{curl}B_0,\qquad
 J_0\times B_0=0,\qquad J_0\cdot n=0\quad\hbox{on }\partial M,\qquad
 \mathcal J=\int_M |J_0|^2\,dV>0 .
\]
Tangency of \(J_0\) follows where \(B_0\) is nonzero on the boundary. It also holds in the current-free inner collar. Both original N-299 cold densities are \(10^{13}\ {\rm m}^{-3}\), at \(0.1\) keV, giving \(p_c=0.0003204353268\) Pa. The proof permits any positive densities with local neutrality, and needs only the moment hypotheses below. Assume \(E_0=0\) in \(M\) and that the actual kinetic conduction current equals \(J_0\) there.

Use the reaction-free two-species equation **at ignition** with the common positive N-275 collision frequency \(\nu=1\ {\rm s}^{-1}\); there are initially no tritons, alphas or neutrons in the cold gas. Take sufficiently regular Maxwell and particle data and evolution that the first moment can be differentiated, momentum integration by parts has vanishing terms at infinity, the spatial divergence theorem applies, and the time derivatives of the paired Maxwell equations below exist continuously from the right. Smooth compatible Maxwell–Jüttner data with the N-297 compact-momentum adjustment meet the moment and decay assumptions. Existence of a regular solution for a newly proposed global magnetic preparation remains a separate requirement. The inner torus is a fixed control surface. Particles may cross it.

## The moment that detects the relaxation of a field-aligned current

For species \(s\), let \(p\) be physical momentum, \(K_s\) relativistic kinetic energy, \(v_s=\nabla_pK_s=p/(\gamma_s m_s)\). Define
\[
 J=\sum_s q_s\int v_s f_s\,d^3p,\qquad
 A_{ij}=\sum_s q_s\int v_{s,i}v_{s,j} f_s\,d^3p.
\]
The second moment \(A\) is weighted by **charge and velocity squared**. Scalar MHD pressure measures the trace of the different tensor \(\sum_s\int p\otimes v_s f_s\,d^3p\). An isotropic part of each \(f_s\) plus any odd-in-momentum part has \(A=C(x)I\), by parity, irrespective of the current carried by its odd part. N-297 adds \(g(x)\cdot p\,k(|p|)\) to deuterons and subtracts it from electrons. This gives the prescribed \(J_0\) at sufficiently large dilation, with \(A\) still isotropic. At a specular wall a perturbation of this form is compatible when \(g\cdot n=0\). Higher-order boundary compatibility is included in the regularity hypothesis.

At each point the adopted collision gain is \(n_s M_s\) with \(M_s\propto\exp[-\beta K_s+u\cdot p]\), \(\int M_s=1\). Integrating its momentum derivative gives \(\beta\int v_s M_s=u\). Thus the total target current is exactly \((u/\beta)\sum_s q_s n_s=0\), even when the target has a common nonzero drift. The common frequency makes the loss \(-\nu J\). Direct multiplication of the kinetic equation by \(q_s v_s\) gives
\[
 \partial_t J+\operatorname{div} A
   =D E+L_B-\nu J,\qquad
 D=\sum_s q_s^2\int (D_p v_s)f_s\,d^3p,\qquad
 L_B=\sum_s q_s^2\int \frac{v_s\times B}{\gamma_s m_s} f_s\,d^3p. \tag{1}
\]
Indeed \(D_pv_s=(I-v_s\otimes v_s/c^2)/(\gamma_s m_s)\) and \(v_s\cdot(v_s\times B)=0\). The magnetic term has zero projection on \(J_0\) at the force-free launch, including points where \(B_0=0\). The model specifies a laboratory-frame BGK operator. Different relaxation rates, an electric force or particle sources enter the current equation separately. [Precise local closure and Maxwell conventions](shaped-wall-causal-burn.md) · [Relativistic BGK mixture literature](https://arxiv.org/abs/2306.05349)

If \(A(0)=C(x)I\), \(E_0=0\), the integral of \(J_0\cdot\nabla C\) vanishes by solenoidality and tangency of \(J_0\). Testing (1) yields the exact signed derivative
\[
 \int_M J_0\cdot\partial_tJ(0)\,dV=-\nu\mathcal J. \tag{2}
\]
For a core carrying some perpendicular current, only its surrounding force-free mantle enters (2). If both electromagnetic fields were stationary on a positive prefix, static Ampère would require \(\partial_tJ=0\), in contradiction with (2). Isotropy of \(A\) is required at just one instant. Literal N-275 populations are even and have \(J(0)=0\); the result also tests the stronger launch that supplies the correct current at \(t=0\).

## A cubic departure in the magnetic field itself

Maxwell evolution gives \(\epsilon_0\partial_tE=\mu_0^{-1}\operatorname{curl}B-J,\ \partial_t B=-\operatorname{curl}E\). The matched launch gives \(\partial_tE(0)=\partial_tB(0)=0\) throughout the mantle. Differentiating Ampère and using (2) gives
\[
 \epsilon_0\int_M J_0\cdot\partial_t^2E(0)\,dV=\nu\mathcal J.
\]
To see the effect on \(B\), put \(\omega=\iota_{J_0}dV\). This two-form is closed, with zero pullback to the inner torus. In any smooth product coordinate \(s\in[0,1]\) from inner torus to wall, write \(\omega=\beta_s+ds\wedge\gamma_s\). Closedness gives \(\partial_s\beta_s=d_{T^2}\gamma_s\), and \(\beta_0=0\). Hence \(a_s=\int_0^s\gamma_\sigma\,d\sigma\), with zero \(ds\) component, satisfies \(da=\omega\). Its Euclidean dual \(V=a^\sharp\) has \(\operatorname{curl}V=J_0\), with zero tangential trace on the inner torus. No cut-flux side condition is necessary.

Set \(Z(t)=\int_M V\cdot[B(t)-B_0]\,dV\). Integrating Faraday by parts gives \(Z'(t)=-\int_M J_0\cdot E(t)\,dV\). On the inner boundary the tangential trace of \(V\) vanishes. On the outer boundary the perfect conductor supplies \(E_t=0\), where the subscript denotes tangential projection. These conditions remove the two surface terms without imposing any particle reflection or electric boundary condition on the internal control surface. Therefore
\[
 Z(t)=-\frac{\nu\mathcal J}{6\epsilon_0}\,t^3+o(t^3),\qquad
 \|B(t)-B_0\|_{L^2(M)}
 \ \ge\ \frac{\nu\mathcal J}{12\epsilon_0\|V\|_{L^2(M)}}\,t^3 \tag{3}
\]
for all sufficiently small \(t>0\). The second estimate follows by Cauchy–Schwarz after taking half the initial coefficient. The \(L^2\) norm integrates the true Euclidean volume and is not volume-normalized. In SI, \(J_0\) is in A/m², \(V\) in A/m. No numerical duration is deduced from the coefficient alone. This argument allows later nonzero electric fields, evolving anisotropy, and displacement current. Departure from \(B_0\) does not by itself imply a failure of kinetic confinement, excessive particle loss, or a failure of every quasi-static tracking tolerance.

## What a different preparation would have to supply

Write \(A=C I+Q\), \(Q\) the traceless anisotropic part. In a stationary, quasi-neutral force-free mantle with a regular conducting current and no displacement current, multiplying (1) by \(J\) gives
\[
 \nu\int_M |J|^2
 =\int_M Q:\nabla J-\int_{\partial M} J\cdot Q n
       +\int_M J\cdot D E . \tag{4}
\]
A species source would add the corresponding projected velocity gain. In particular the necessary absolute budget is the sum of the integrals of \(|Q||\nabla J|\), \(|J||Qn|\) and \(|J\cdot D E|\), with Frobenius norm on matrices. A specular outer trace makes \(A n\) purely normal by oddness of the normal-tangential velocity product, so the tangential boundary work there is zero. An internal magnetic interface imposes no such condition on an anisotropic kinetic trace. Equation (4) displays the possible injection there. The same signed right-hand side describes the change in (2) at launch, so a nonzero residual produces a cubic coefficient with the corresponding sign. Scalar thermal pressure alone leaves \(Q\) undetermined.

There is a separate restriction on **steady or exactly periodic** distributions with general angular spectra. Assume the mantle remains free of reactions and other sources, both species have finite entropy and integrable entropy flux, and the time-integrated net kinetic entropy flux at the inner torus is zero. The last hypothesis holds for an actual rest-Jüttner trace there; it does not follow from magnetic tangency. The outer specular flux vanishes. With \(G_s=n_sM_s\), count, total energy and total momentum matching give \(\sum_s\int(f_s-G_s)\log G_s\,d^3p=0\). The entropy production is therefore
\[
 \nu\sum_s\int (f_s-G_s)(\log f_s-\log G_s)\,d^3p\ \ge 0.
\]
Apply the entropy balance over a steady interval or a full period, with sufficient regularity for this identity. The stored entropy returns to its initial value and the boundary flux vanishes, forcing \(f_s=G_s\) almost everywhere. A locally neutral common boost carries zero conduction current. This test also applies in electric fields, since the Vlasov force preserves phase volume. A finite transient can spend initial nonequilibrium entropy, and an open inner trace can exchange entropy. Neither possibility is excluded by this stationary argument.

The purely magnetic question remains different. For a nowhere-zero smooth force-free field \(B\), \(\operatorname{curl}B=\alpha B\) implies \(B\cdot\nabla\alpha=0\). Every orbit whose closure meets the vacuum collar has \(\alpha=0\). An analytic \(\alpha\) on a connected mantle also vanishes throughout if zero on that collar. Smoothness alone gives no such continuation. In ordinary Euclidean coordinates a smooth function \(f(x)\) identically zero on \(x\le0\) and nonconstant on \(x>0\) gives
\[
 B=B_*(0,\sin f(x),\cos f(x)),\qquad \operatorname{curl}B=f'(x)B.
\]
This is a nonzero field, smooth through the face of a vacuum region, that changes direction and carries parallel current outside it. It does not satisfy the shaped toroidal boundary conditions. Restrictions on the regular levels of a prescribed nonconstant \(\alpha\) also do not exclude all freely chosen factors on a toroidal mantle. Collisionless Vlasov–Maxwell models have exact force-free current sheets, while a change of collision or drive law would require a new derivative in (1). A distributed smooth nonaxisymmetric ideal-MHD extension on this wall remains a separate existence problem. [Enciso and Peralta-Salas, Theorem 1.1](https://arxiv.org/abs/1402.6825) · [Harrison and Neukirch, collisionless force-free Harris sheet](https://doi.org/10.1103/PhysRevLett.102.135003)
