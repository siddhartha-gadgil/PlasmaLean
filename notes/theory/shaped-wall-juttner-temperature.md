# How much of a thermal vessel can stay cold around a hot point?

| Field | Value |
| --- | --- |
| ID | N-277 |
| Kind | Relativistic kinetic exclusion and finite-pulse velocity diagnostic |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-221, N-230, N-231, N-232, N-249, N-267 |
| Dependency requirement | A massive species with an exact, positive drifting Jüttner spectrum in a connected gas region throughout a time interval. The exact theorem permits a normalized source affine in particle velocity. The approximate diagnostic permits additional sources with the stated four-sample bound. |
| Produces | A boundary-temperature maximum principle, a cold-patch harmonic-measure bound and a four-momentum test in physical units |
| Status | The shell coefficient identities, Killing second-derivative cancellation, timelike interpolation, boundary-measure estimate and integrated forcing diagnostic are Lean theorems. The passage from regular Lorentz streaming to the shell identities and the identification of harmonic measure use the analytic arguments below. |
| Last updated | 10 December 2026 |

**If a 10 keV point is in a gas that stays exactly locally Jüttner under the specified kinetic law, at most 1% of its surrounding boundary can be at 100 eV or colder, weighted by harmonic measure from that point.** This applies to a bounded gas-filled part of the shaped torus of any size. The proper temperature is measured in the instantaneous rest frame. Both the bulk velocity and the electromagnetic field may vary. The weight is a property of the vessel geometry. Particle losses and wall area use different measures. [Lean proofs](../../PlasmaLean/Theory/Kinetic/JuttnerTemperature.lean) · [Earlier nonrelativistic gradient test](../reasoning/2026-12-10-shaped-wall-equilibrium/maxwellian-gradient-pulse.md)

## The on-shell test during an open time interval

Use units \(c=1\) first. For momentum \(k\), mass \(m>0\), total energy \(e=(m^2+|k|^2)^{1/2}\), and velocity \(v=k/e\), write \(\log f=A-be+w\cdot k\). The four-temperature has \(b> |w|\) and \(T=(b^2-|w|^2)^{-1/2}\). Assume the normalized source \((Df)/f\) is of the form \(a_0+a_1\cdot v\). Here \(D=\partial_t+v\cdot\nabla_x+q(E+v\times B)\cdot\nabla_k\). Elastic collisions vanishing on a common local thermal equilibrium are one possible source. The coefficients \(a_0,a_1\) can be functions of time and position.

Multiplying the streaming equation by \(e\) gives the identity
\[
 -b_t e^2+ k^{\mathsf T}(\nabla w)k
 + e\, k\cdot(w_t-\nabla b)+ e\,C_0 + k\cdot C_1=0 .
\]
The electromagnetic field, the derivatives of \(A\), and the affine source enter only \(C_0,C_1\). At \(k\) and \(-k\) the sum tests the even part. For \(k\) pointing along any unit vector \(n\), use the three total energies \(m,2m,3m\). The resulting polynomial in \(e/m\) has three roots, so \(n^{\mathsf T}(\nabla w)n=b_t=C_0=0\). Mass positivity is essential to the constant term. The difference at the two nonzero radii gives \(w_t=\nabla b\). Polarization makes \(\nabla w\) skew. These are the Killing equations for the spacetime covector with components \((-b,w)\). Differentiate them once. The array of second derivatives is symmetric in its first two indices and antisymmetric in its last two, hence vanishes. The covector is affine on the connected spacetime patch. This derivation needs differentiability through a time interval. An arbitrary local Jüttner profile can be prescribed as an instantaneous launch. The Killing-field characterization of global equilibrium in flat spacetime is classical. [Becattini, four-temperature and Killing fields](https://arxiv.org/abs/1606.06605) · [Relativistic kinetic derivation and rotating equilibria](https://arxiv.org/abs/1605.07043)

## A boundary maximum and the size of a cold patch

At a fixed interior time let \(x\) lie on a straight gas-filled chord, with endpoints \(y_0,y_1\) and interpolation weights \(1-s,s\). The vector \((w,T^{-1})\) has ordinary Euclidean norm \(b\). The triangle inequality for the interpolated endpoint vectors and affineness of \((b,w)\) imply
\[
 T(x)^{-1}\ \ge\ (1-s)T(y_0)^{-1}+sT(y_1)^{-1}.
\]
In particular \(T(x)\le\max_j T(y_j)\). Even in a nonconvex toroidal vessel, the connected portion of any straight line through \(x\) has endpoints on its boundary. Uniformly cold endpoints on an enclosing gas boundary exclude the hot state. This argument does not require specular reflection or a continuous symmetry of the wall. A rotating thermal gas on an axisymmetric cylinder is a useful test: proper temperature can increase outwards, attaining the largest value at the outer wall.

For a smooth bounded domain let \(\omega_x\) be harmonic measure, the law of the exit point of standard Brownian motion starting at \(x\). All Cartesian coordinate functions are harmonic, so \(\omega_x\) reproduces every affine component of \((b,w)\) even on the actual nonconvex domain. If \(C\) is any measurable part of the boundary with \(T\le T_e\), each boundary value of the auxiliary vector \((w,\mathbf1_C/T_e)\) has norm at most \(b\). Integrating and taking the Euclidean norm yields
\[
 \|w(x)\|^2+(\omega_x(C)/T_e)^2\ \le\ b(x)^2,\qquad
 \omega_x(C)T(x)\le T_e .
\]
There is no upper temperature assumption on the rest of the boundary. Continuous traces and timelike four-temperature on the closed vessel suffice for the integrability used here. The same theorem holds for any probability measure reproducing the four affine components. On the candidate a completely cold surrounding surface already rules out the local thermal description; estimating ordinary area fractions from the weighted result would require the vessel's exit distribution. [Harmonic-measure representation](https://www.stat.uchicago.edu/~lalley/Courses/385/Old/HarmonicFunctions.pdf#page=4) · [Compiled cold-patch estimate](../../PlasmaLean/Theory/Kinetic/JuttnerTemperature.lean)

## Four measurements and a finite pulse

Restore physical seconds and metres, writing \(k=c p\), with \(e,k\) in keV, \(v/c=k/e\), \(w=\gamma u/(cT)\) for bulk velocity \(u\), and \(b=\gamma/T\). For two kinetic energies let \(\sigma_i=c/|v_i|\), \(\Delta e=e_1-e_0>0\). Evaluate \(D\log f\) at both signs of each momentum in a fixed direction \(n\). Subtract any velocity-affine contribution and any momentum-even contribution before bounding the remaining four values \(r_i^\pm\) in magnitude by \(M\) in \(\mathrm{s}^{-1}\). Then
\[
 \Delta e\,|(\partial_t w-c\nabla b)\cdot n|
 \le (\sigma_0+\sigma_1)M.
\]
Indeed \(\sigma_i(r_i^+-r_i^-)/2=e_i(\partial_t w-c\nabla b)\cdot n+C\). The same \(C\) contains the electric force, magnetic force, fugacity gradient and any subtracted affine source. Unspecified even heating can have arbitrary magnitude in this diagnostic. Thus an exactly centered local Jüttner solution driven only by even sources already has spatially constant temperature, independently of how those sources change its local energy.

On a fixed straight chord of length \(L\) from core to edge, define \(W(t)=\int_0^L w\cdot n\,ds\). If \(b_{\rm edge}-b_{\rm core}\ge d\) throughout an interval of length \(\tau\), the fundamental theorem of calculus twice gives
\[
 c d\le \frac{W(\tau)-W(0)}{\tau}
        + L\,\frac{\sigma_0+\sigma_1}{\Delta e}\,M .
\]
This formulation also allows a nonzero impulse from changing the bulk flow. For example, take \(L=1\) m and any interval containing a microsecond on which the core is at least 10 keV, the edge is at most 0.1 keV, the chord stays at least 0.1 keV at its endpoint times, and all relevant bulk speeds are at most \(0.1c\). Then \(\gamma\le1.01,\ d\ge9.899\ {\rm keV}^{-1}\) and \(|W(\tau)-W(0)|\le 2.02 L\ {\rm keV}^{-1}\). The electron probes at 10 and 40 keV have speed fractions above 0.19 and 0.37. Their four-sample source bound must exceed **\(1.1\times10^{10}\ {\rm s}^{-1}\)** somewhere on the spacetime chord, in the sense that any uniform bound is larger than this value. For merely measurable residuals the conclusion uses essential supremum. This is a pointwise log-rate requirement at specified energies. At the cold edge those energies can have very low statistical weight. Conversion to deposited power or an integrated collisional entropy cost requires the actual phase density and source over a set of positive momentum measure.

Drifting mixtures, anisotropic stresses and an evolving nonthermal transition are all possible in the kinetic design. The result constrains the attempt to impose an exact local thermal closure through that transition. A material temperature alone gives no bound on the plasma temperature at its inner trace. [Finite-pulse operating conditions](../reasoning/2026-12-10-finite-thermal-transport/README.md)
