# The first magnetic response of the shaped hot-core kinetic pulse

| Field | Value |
|---|---|
| ID | N-298 |
| Kind | Finite-time obstruction from the kinetic and Maxwell equations |
| Addresses | G-2, G-4, G-7, Q-39 |
| Depends on | N-220, N-275, N-284, N-285 |
| Dependency requirement | The dilute N-275 hot/cold loading, its laboratory collision and reaction operators, the original filled harmonic guide and a smooth interior kinetic–Maxwell evolution |
| Produces | A negative fourth time derivative of a measured magnetic observable at every finite dilation, excluding a pulse on the exactly frozen guide |
| Status | The manuscript derives the current derivatives from the prescribed kinetic equations. Lean checks the relativistic population bounds, magnetic rotation identity, Maxwell cancellations, signed test, taper cost and dynamical exclusion. |
| Last updated | 11 December 2026 |

For the N-285 operating point, the magnetic field must depart from its launch value in the hot-to-cold transition on every positive time interval starting at launch. A volume measurement detects the direction of departure. At launch three derivatives vanish. The fourth is strictly negative, even if the prescribed wall and both marked tori remain in regions causally insulated from the transition throughout the declared 1.5 s. The result applies at every finite dilation for which a smooth solution exists. [Original kinetic preparation](shaped-wall-causal-burn.md) · [Fixed operating point](shaped-wall-protected-pulse-performance.md)

## A positive coefficient for the actual fuel and electrons

Write \(H\) for the original magnetic induction in tesla, \(w=w(d/\ell)\) for the hot fraction, and \(d\) for physical distance to the circular axis. The taper equals one through \(0.70\ell\) and zero from \(0.75\ell\). The hot distributions have temperature \(15\) keV and densities \(5\times10^{19}\,\mathrm{m}^{-3}\) each for D and T and \(10^{20}\,\mathrm{m}^{-3}\) for electrons. The cold D and electron densities are \(10^{13}\,\mathrm{m}^{-3}\) at \(0.1\) keV. The cold tritium law and all initial product laws vanish. Set \(\Delta_s=F^h_s-F^c_s\), so \(f_{s0}=F_s^c+w\Delta_s\). Initially \(E=0\), \(B=H\) and \(j=0\).

For rest mass \(m_s\), write \(\gamma_s=\sqrt{1+|p|^2/(m_s c)^2}\), \(K_s=(\gamma_s-1)m_s c^2\), \(v_s=p/(\gamma_s m_s)\) and \(Z_s(\theta)=\int e^{-K_s/\theta}\,d^3p\). Convexity and \(K_s(0)=0\) give \(K_s(\lambda p)\ge\lambda K_s(p)\) for \(\lambda\ge1\). Substitution of \(p=\lambda q\) gives \(Z_s(\lambda\theta)\le\lambda^3Z_s(\theta)\). Since \(\lambda=150\), the actual loads give at every momentum
\[
 \Delta_D\ge0.325F^h_D,\qquad \Delta_e\ge0.6625F^h_e,\qquad \Delta_T=F^h_T.
\]
Consequently the coefficient below is strictly positive. This argument controls hot-minus-cold occupation even at zero momentum.
\[
 A=\frac13\sum_{s\ {\rm charged}} q_s^2
   \int\frac{|v_s|^2}{\gamma_s m_s}\,\Delta_s(p)\,d^3p .
\]

A conservative physical scale follows from the electrons alone. On \(1/5\le x=|p|/(m_ec)\le1/4\), \(K_e\le16\) keV and \(\exp(-K_e/15\,{\rm keV})>1/4\). The partition in units of \((m_ec)^3\) is below 5. Indeed the integral on \(x\le1\) is at most \(4\pi/3\). For \(x\ge1\), \(\sqrt{1+x^2}-1\ge(\sqrt2-1)x>0.4x\) and \(x^2\le e^{2x}\), bounding the remainder by \(4\pi e^{-11}/11\). Thus the hot law puts over \(0.0015\) of its mass in this band, where \(|v_e|^2/(\gamma_e m_e)>c^2/(30m_e)\). In SI this gives \(A>2.7\times10^{24}\ {\rm C^2\,kg^{-1}\,m^{-1}\,s^{-2}}\). The sign proof uses the analytic fractions above. [CODATA constants, pp. 1–2](https://physics.nist.gov/cuu/pdf/all.pdf)

## Differentiating the actual current at launch

The local kinetic equation has streaming \(v\cdot\nabla_x f\), force \(q(E+v\times B)\cdot\nabla_p f\), and source \(Q(f)\) on the right. All angular transformations in the following argument are ordinary spatial rotations of the momenta, including the output momenta, at one fixed point. The initial data are radial. The N-275 collision target depends on species counts, total energy and total three-momentum. Under rotation its unique matching drift vector rotates with that momentum, while its inverse temperature and normalizations remain scalar. The two incident energy cutoffs are radial and the relative CM energy is invariant. The uniform conditional outgoing CM direction and the rotationless boost commute with simultaneous rotations of both parents. Thus both the complete local source and its derivative at the initial radial tuple are rotationally equivariant. Neutral neutron production supplies zero charge current. No spatially directed actuation or explicit magnetic dependence occurs in these source operators. Relativistic BGK mixtures can use other matching prescriptions. [Specified laboratory operators and differentiability](shaped-wall-causal-burn.md) · [Hwang, Lee and Yun on another relativistic BGK mixture](https://arxiv.org/abs/2306.05349)

Put \(g=\nabla w\), and let time derivatives below be evaluated at launch. The magnetic force annihilates every initial radial law, so
\[
 f'_s=-(v_s\cdot g)\Delta_s+Q_s(f_0),\qquad
 j'= -\tfrac13\sum_s q_s\!\int |v_s|^2\Delta_s\,d^3p\;g .
\]
The derivatives \(B'\) and \(E'\) vanish by Maxwell's equations. Differentiate the kinetic equation once more and take the charge-weighted velocity moment.

* Streaming of the dipole produces a third velocity moment of a radial law, which vanishes. Streaming of \(Q_s(f_0)\), a radial function of \(p\) and \(w\), contributes a scalar function of \(w\) times \(g\).
* The derivative \(DQ(f_0)[Q(f_0)]\) is radial. The vector moment of \(DQ(f_0)[-(v\cdot g)\Delta]\) is linear in \(g\) and commutes with every rotation. Rotations fixing \(g\) force this moment to be parallel to \(g\), and rotations between unit vectors make its multiplier independent of direction. The multiplier depends only on \(w\). This accounts also for the change of common BGK drift and the dipole part of the nuclear products.
* Magnetic rotation of the dipole contributes with a plus sign because the force and the streaming dipole both carry a minus sign on the right. The radial derivative of \(\Delta_s\) drops out. The derivative \(D_pv=(I-vv^\top/c^2)/(\gamma m)\) sends \(v\times H\) to \((v\times H)/(\gamma m)\). Since \((v\times H)\cdot g=v\cdot(H\times g)\), angular averaging yields \(A H\times g\).

In particular, for a scalar antiderivative \(G\),
\[
 j''=\nabla G(w)+A H\times\nabla w .
\]
All differentiations here are interior. The weighted regularity of the N-275 construction allows two current time derivatives and four magnetic derivatives in this compactly supported measurement. For a different solution class one needs at least the corresponding weak derivative identities and right continuity at launch. [Weighted local evolution](shaped-wall-causal-burn.md) · [First derivative of tritium transport](shaped-wall-slow-profile-transport.md)

## A signed interior measurement

Faraday's and Ampère's laws have signs \(B'=-\nabla\times E\), \(E'=c^2\nabla\times B-j/\epsilon_0\). Since \(j'\) is a gradient, the first three magnetic time derivatives at zero vanish. The fourth is \(A\nabla\times (H\times\nabla w)/\epsilon_0\). Form the one-device observable with \(V_1=2\pi^2R\ell^2\),
\[
 M(t)=\frac1{V_1}\int_\Omega wH\cdot(B(t)-H)\,d^3x,\qquad
 M^{(4)}(0)=-\frac{A}{\epsilon_0V_1}\int_\Omega|H\times\nabla w|^2\,d^3x.
\]
Indeed \(wH\) vanishes on an open collar of the wall and its curl is \(-H\times\nabla w\). Integration by parts therefore has no surface-current or wall term. The original field has strictly positive component in the forward toroidal direction on the taper. Let \(B_{\min}>0\) be the minimum of that component there. The taper gradient is perpendicular to the toroidal direction. The area of a circular tube of minor radius \(d\) is \(4\pi^2Rd\). The taper drops by one across a width \(0.05\ell\), so Cauchy–Schwarz gives \(\int |dw/dd|^2\,dd\ge1/(0.05\ell)\), even for a nonmonotone taper. Hence
\[
 \frac1{V_1}\int_\Omega|H\times\nabla w|^2\,d^3x
   \ \ge\ \frac{28 B_{\min}^2}{\ell^2}.
\]
Repeated integration of the time derivatives gives \(M(t)=M^{(4)}(0)t^4/24+o(t^4)<0\) for all sufficiently small positive times. On the smooth branch even the pointwise fourth derivative is nonzero somewhere inside the transition, since its curl expression vanishes outside the taper. A directed added contribution \(S\) to \(j''\), preserving the lower Maxwell derivatives, would need \(\int S\cdot(H\times\nabla w)=-A\int|H\times\nabla w|^2\) to preserve the guide. Thus \(\|S\|_2\ge A\|H\times\nabla w\|_2\). This is a necessary signed control input, with no sufficiency claim.

There is also a stored-energy consequence. The stationary PEC boundary preserves the toroidal flux through a meridional cut by Faraday's law. At each time \(B-H\) is solenoidal, tangent and has zero flux through that cut, so it is \(L^2\)-orthogonal to the filled Neumann harmonic field \(H\). One can integrate against a scalar potential for \(H\) on the cut-open torus. The two faces contribute the constant potential jump times that zero flux. Thus the excess magnetic energy is exactly \(\int|B-H|^2/(2\mu_0)\). With \(\langle u\rangle=V_1^{-1}\int_\Omega u\), spatial Cauchy–Schwarz and the fourth derivative give the physical lower limit
\[
 \liminf_{t\downarrow0}\frac{\langle |B(t)|^2-|H|^2\rangle}{2\mu_0 t^8}
 \ \ge\ \frac{|M^{(4)}(0)|^2}{2\mu_0\,24^2\,\langle|wH|^2\rangle}>0 .
\]
In particular a time-dependent scalar change of the guide amplitude alone cannot give this response, as it would change the conserved nonzero flux.

The finite-time result excludes exact whole-vessel preservation for the stated launch and microscopic law. The fourth-derivative bound does not fix the departure at 1.5 s or give a minimum error uniform over dilation. Both marked surfaces, the wall trace and the finite-time thermal operating contract can remain as established in N-285. Changing the kinetic preparation, adding directed sources, or allowing the magnetic field to evolve leaves open different equilibrium and performance questions. Lean proves the prefix implication with actual mean-value theorems and permits equality almost everywhere in space in the rejected frozen-field condition. The derivation of the source derivatives, curl integration by parts on the device, torus area formula and stored-energy corollary are manuscript results. [Lean module](../../PlasmaLean/Design/HarmonicLaunchResponse.lean) · [Comparison with the equilibrium and edge-pressure exclusion](shaped-wall-harmonic-pulse-wall-exclusion.md)
