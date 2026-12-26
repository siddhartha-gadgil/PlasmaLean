# Can an independent magnetic field support the pressure just after isobaric ignition?

| Field | Value |
|---|---|
| ID | N-303 |
| Kind | Local static scalar-MHD obstruction for the pressure history of the dense, initially pressure-matched kinetic launch |
| Addresses | G-1, G-2, G-4, Q-39 |
| Depends on | N-275 and N-279 for the preparation and local kinetic solution, N-280 for the hot and cold pressure slopes, N-300 for the round work sign and weighted Hodge comparison |
| Requires | One fixed finite Euclidean ring, a smooth right-hand kinetic evolution with the stated pressure derivatives, and a finite physical squared-field integral on the transition for the candidate static fits |
| Status | The manuscript derives the pressure acceleration, the geometric effect of azimuthal averaging and the two weak magnetic tests. Lean proves the group-averaged Hodge and stress estimates, weighted cancellation, integral work inequalities and inverse-time lower bound. |
| Last updated | 11 December 2026 |

The dense, pressure-matched preparation has constant pressure and a static ideal equilibrium at ignition. At **every fixed finite dilation** admitting the smooth history, no sequence of positive times tending to ignition admits independent smooth static scalar-pressure fits with bounded magnetic energy on the transition. Each fit may have a different three-dimensional field, different periods and arbitrary currents. No field or force is prescribed at the wall. The squared-field integral required by any such fit is at least \(c/t-C\) for device-dependent \(c>0,C\), under either of the smoothness assumptions below. Azimuthal averaging extends the result to arbitrary smooth initial electric and magnetic fields with the same radial kinetic spectra and local source. This tests agreement with the actual local scalar pressure. A different pressure profile satisfying only the same core and edge thresholds is a different problem. [Pressure-matched preparation](shaped-wall-isobaric-causal-burn.md) · [Local round-pressure estimate](../reasoning/2026-12-10-shaped-wall-equilibrium/round-pressure-stability.md) · [Lean module](../../PlasmaLean/Design/IsobaricPressureResponse.lean)

**The same exclusion covers a family of radial hot and cold preparations.** If the initial scalar pressure varies anywhere on a complete interior band of concentric tori, no smooth static field can fit even that initial state. Equal plateau pressures still permit an interior hump, which is already excluded. If the initial pressure is constant on the band and the radial pressure-production rate varies there, every bounded-energy fit fails just after ignition under the response regularity below. Either ordering of the hot and cold rates works. The two alternatives exclude a positive-duration operating claim that requires scalar equilibrium of the same realized pressure throughout the pulse starting at launch. [Static launch obstruction](shaped-wall-concentric-pressure-band.md) · [Finite-pulse contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

## Which pressure surfaces emerge at ignition?

Fix the circular axis of major radius \(R_0\) and write \(r\) for distance to it, \(R=R_0+r\cos\theta\) for the laboratory cylindrical radius, and \(\phi\) for the azimuth. The hot fraction \(w(r)\) drops from one to zero between \(0.70\ell\) and \(0.75\ell\). The initial charged momentum laws are \(f_{s0}=F^c_s+w\Delta_s\), \(\Delta_s=F^h_s-F^c_s\), rotationally invariant at each point. The hot and cold endpoint pressures both equal \(480652.9902\) Pa. The scalar pressure source \(S(r)=\dot p(0,r)\) exceeds \(140750\) Pa/s on the hot plateau and vanishes on the cold plateau for the nonradiating N-279 reactions and local BGK operator. Choose a compact interior band and a slightly wider one on which \(S'<-m_1<0\) and \(0<w<1\). Such bands follow from the mean value theorem and continuity, without a monotonicity assumption throughout the transition. [Microscopic source and endpoint slopes](shaped-wall-ignition-force-balance.md)

Let \(a_s(p)=p\cdot v_s(p)/3\) be the laboratory scalar-stress weight. Write \(\mathcal Q(f)\) for the specified local collision and reaction source. At \(E_0=0\), the first derivative is
\[
 f'_s=-(v_s\cdot\nabla w)\Delta_s+\mathcal Q_s(f_0).
\]
The first term is a dipole in momentum; the second is radial. Differentiating again and taking the summed \(a_s\) moment yields
\[
 p''_{\rm lab}(0,x)=U(w)+D\,\Delta_x w,\qquad
 D=\tfrac13\sum_s\int a_s(p)|v_s|^2\Delta_s(p)\,d^3p .
\]
Here \(U(w)\) is the summed moment of \(D\mathcal Q(f_0)[\mathcal Q(f_0)]\). Streaming the dipole gives the Hessian contraction in the formula because its second velocity tensor is scalar. Streaming the radial source gives a dipole. The scalar moment of \(D\mathcal Q(f_0)\) on a dipole vanishes by rotational equivariance: it is a rotation-invariant linear functional of the direction of that dipole. Magnetic rotation preserves parity and kills a radial law. The term proportional to \(E'_0\) integrates to zero against the radial weight. These cancellations hold also if \(\operatorname{curl}B_0\ne0\) and Maxwell's displacement current is nonzero. No derivatives of \(B_0\) occur in this scalar coefficient. The local operator here is the one specified in N-275, including its isotropic conditional center-of-momentum emission law. [Operator definitions and weighted regularity](shaped-wall-causal-burn.md) · [Rotational equivariance of the collision and reaction derivatives](shaped-wall-harmonic-launch-response.md)

The angular part can be seen directly from
\[
 \Delta_x w=w''+w'/r+w'\cos\theta/R .
\]
Thus \(A(x)=p''(0,x)\) is **axisymmetric**, even for a three-dimensional initial magnetic field. This also holds for the usual scalar thermal trace obtained by subtracting bulk convection. On the interior band, initial bulk momenta and particle fluxes vanish. Their first derivatives are multiples of \(\nabla w\), since the acceleration at \(E_0=0\) and all radial sources give zero vector moment. For example the per-species spatial stress correction \(\boldsymbol{\mathcal P}_s\cdot\boldsymbol{\mathcal J}_s/(3 n_s)\), using momentum density and number flux, therefore adds only a function of \(w\) times \(|\nabla w|^2\) to the second derivative. A smooth rotationally invariant mixture rest-frame prescription has the same symmetry by Taylor expansion about a positive-density state at rest. For individually centered ash the initial density is zero. On the chosen mixed band the production density is strictly positive at first order, the launch ash gain is isotropic, and the first vector moments are \(O(t^2)\). Their convective product divided by the ash density is \(O(t^3)\), smoothly from the right there. This uses positive D and T populations and a strictly positive accepted reaction window. A different pressure readout needs its own second-derivative check.

These statements use local smoothness with three bounded time derivatives in spatial \(C^1\) for the rate below. Twice continuous right time differentiability into \(C^1\) suffices for the qualitative bounded-energy exclusion. Smoothness here concerns the given kinetic solution, independently of the regularity of a sequence of fitted magnetic fields.

## A toroidal field with arbitrary radial periods has zero work in a chosen test

For time \(t>0\) define \(g_t(x)=(p(t,x)-p_0)/t\). The pressure contours are those of \(g_t\), and the dimension of \(g_t\) is pressure per time. The axisymmetric comparison is \(\hat g_t=S(r)+tA(r,\theta)/2\). On the compact regular band, \(\|g_t-\hat g_t\|_{C^1}=O(t^2)\); with only two time derivatives it is \(o(t)\). Label both foliations by \(s\), solving \(g_t(F_t(s,\theta,\phi))=\hat g_t(\hat F_t(s,\theta,\phi))=S(s)\) on radial rays. The radial inverse function theorem with the fixed slope margin and a guard band gives
\[
 \|F_t\circ\hat F_t^{-1}-\mathrm{Id}\|_{C^1}\le \rho,\qquad
 \rho=O(t^2)\quad\text{or respectively}\quad o(t).
\]
Use fixed physical units, or fix units for adding the displacement and differential norms. The smooth reference \(\hat F_t\) is \(O(t)\) from the identity in every spatial norm required by the tests below. The inverse estimate uses a bounded second spatial derivative of \(\hat g_t\) and only a first-derivative error of \(g_t\). All comparisons take place inside complete regular tori.

Consider an actual smooth fit \(B\) on this band with \(\mu_0\nabla p=(\operatorname{curl}B)\times B\), \(\operatorname{div}B=0\). On each pressure leaf the tangential one-form of \(B\) is closed; the vanishing divergence is its leafwise co-closedness weighted by the transverse volume density. Transport its periods to the axisymmetric reference graph and take the unique harmonic representative with that weight. Rotation preserves the weight, the metric and both periods. Uniqueness therefore makes this representative axisymmetric. In physical cylindrical coordinates it has the form
\[
 V=c(s)\nabla s\times\nabla\phi+b(s)\nabla\phi .
\]
Indeed closedness makes the toroidal covariant component constant on each leaf, and tangency with divergence freedom makes the poloidal stream coefficient constant there. Conversely those two fields give closed tangential forms and satisfy the weighted co-closedness. The periods and \(c,b\) can vary between times. Uniform norm equivalence on the compact reference band gives \(\int(c^2+b^2)\,ds\le C K\) where \(K=\int_{\rm actual\ band}|B|^2dV\). [Cardona, Duignan and Perrella, Lemma 3.6](https://arxiv.org/pdf/2312.14368#page=9) · [Weak Hodge norm comparison](../reasoning/2026-12-10-shaped-wall-equilibrium/round-pressure-stability.md)

Write \(J_t(s,\theta)\,ds\,d\theta\,d\phi\) for the physical volume on the axisymmetric reference graph, \(\hat R=R(\hat F_t)\), and \(W=J_t/\hat R^2\). Put \(k=(R_0+s\cos\theta)\cos\theta/s\) and take its weighted angular average \(\bar k_t(s)=(\int kW\,d\theta)/(\int W\,d\theta)\). For any smooth nonnegative cutoff compactly supported inside the regular band, use the physical vector field
\[
 X_\chi(\hat F_t)=\chi(s)(k-\bar k_t)\,\partial_s\hat F_t .
\]
Extend by zero; the support stays in both bands for sufficiently small \(t\). At \(t=0\), \(\bar k_0=0\), since \(W=s/(R_0+s\cos\theta)\). The test and its spatial derivatives vary smoothly with \(t\). Its magnetic work is the quadratic functional \(\mathcal M_X(V)=\int V\cdot[(\operatorname{div}X)I/2-\operatorname{sym}\nabla X]V\,dV\).

For the pure toroidal field \(b(s)\nabla\phi\), the Lorentz force before division by \(\mu_0\) is \(-bb'\nabla s/\hat R^2\). Its work vanishes **on each angular integral** since \(\int(k-\bar k_t)W\,d\theta=0\) and \(\nabla s\cdot\partial_s\hat F_t=1\). Smooth approximation of \(b\) in \(L^2\) preserves the integrated quadratic identity without a bound on \(b'\). The mixed poloidal–toroidal quadratic term vanishes pointwise: the test is axisymmetric and meridional, so its symmetric derivative preserves both the meridional plane and the toroidal line. Consequently
\[
 \mathcal M_{X_\chi}(V)=\int q_{t,\chi}(s)c(s)^2ds,\quad
 q_{t,\chi}(s)=\int (\nabla s\times\nabla\phi)\cdot T_{X_\chi}
          (\nabla s\times\nabla\phi)J_t\,d\theta\,d\phi .
\]
This coefficient is independent of the fitted field. Smoothness of the comparison and the compact cutoff give \(|q_{t,\chi}-q_{0,\chi}|\le C_\chi t\,\mathbf1_{\mathrm{supp}\chi}\), including the region where \(\chi'\ne0\). The round identity evaluates the initial multiplier:
\[
 q_{0,\chi}=-\frac{2\pi R_0\chi(s)}s\int_0^{2\pi}
                 \frac{\cos\theta}{R_0+s\cos\theta}\,d\theta .
\]
Pairing opposite cosines makes the angular integral strictly negative for every \(0<s<R_0\). Thus on a compact subband \(q_{0,\chi}\ge\kappa\chi\) for some \(\kappa>0\). This positivity uses finite curvature. The pressure work on the true solution satisfies
\[
 \mu_0\int X_\chi\cdot\nabla p(t)\,dV=-m_\chi t+O(t^2),\qquad
 m_\chi=-4\pi^2\mu_0R_0\int\chi(s)sS'(s)\,ds>0
\]
when \(\chi\) is nonzero. This uses ordinary physical volume, no wall tractions and no cut flux.

## Two cutoffs yield the inverse-time energy bound

The field \(V\) and the actual fit have magnetic works within \(C_\chi\rho K\). To see this, use the axisymmetric graph as reference and the map \(F_t\hat F_t^{-1}\) onto the true pressure leaves. Tested against the exact difference of the same-period covectors, the two weak Hodge equations give \(\|u-v\|_2\le\|I-A_{\rm met}\|\|u\|_2\), where \(A_{\rm met}\) includes the Jacobian and inverse leaf metric. This norm is \(O(\rho)\). The pulled-back stress changes by \(O(\rho)\) including evaluation at the moved point because \(\|T_{X_\chi}\|_{C^1}\) is bounded. The relative energy equivalence absorbs the true magnetic field into \(K\). The estimates are uniform in the fitted field; no radial derivative of its periods or control of its current enters. [Weak-form proof and pullback formulas](../reasoning/2026-12-10-shaped-wall-equilibrium/round-pressure-stability.md)

Choose a nonzero narrow cutoff \(\chi\) and a broader compact cutoff \(\chi_b\) equal to one on a neighborhood of \(\mathrm{supp}\chi\). Write \(z=\int_{\mathrm{supp}\chi}c(s)^2\,ds\). The broad test first bounds this mass, using its nonnegative round coefficient everywhere, its coercivity on the inner support, and the full bound on \(\int c^2\). The narrow test then prices its own \(O(t)\) coefficient error using *only* that mass. On enlarging constants and absorbing a fixed multiplier into \(\rho\), the inequalities are
\[
 \kappa z\le (A_0+B_0K)t+\rho K,\qquad
 m_\chi t\le E_0t^2+C_0tz+D_0\rho K .
\]
All constants are finite and nonnegative and independent of the fit. In particular \(\kappa\) is the preceding strict minimum on the narrow support, \(B_0,C_0\) come from the two reference multiplier differences, \(D_0\) from the pulled-back stress, and \(E_0\) from the pressure-work Taylor bound. No division by a small poloidal field is used. With \(\rho=o(t)\), a bounded \(K\) would force \(z=O(t)\) and then \(m_\chi t=o(t)\), an impossibility. For the smooth history choose \(G\) with \(\rho\le Gt^2\). In seconds \(0<t\le1\), elimination gives
\[
 m_\chi\le t\bigl[C_1+C_2K\bigr],\qquad
 C_1=E_0+C_0A_0/\kappa,\qquad
 C_2=C_0(B_0+G)/\kappa+D_0G .
\]
Constants can always be enlarged to make \(C_2>0\). This gives \(K\ge(m_\chi/t-C_1)/C_2\). Physical magnetic energy in joules is \(K/(2\mu_0)\). A cap on whole-vessel magnetic energy implies the required local cap. The argument does not require continuity of proposed fits or compactness of their currents. Replacing the three-dimensional integrals by device-normalized means requires rescaling all work and energy constants by the same physical volume.

With only a first time derivative and no remainder bound, the contour error after division by \(t\) could be much larger than the pressure work of order \(t\). For the original zero-electric preparation the axisymmetric second derivative gives the stronger comparison just used. At \(t=0\) itself the pressure is constant and the original harmonic field remains a valid stable ideal launch. The proof leaves both the length of the excluded early interval and its dependence on dilation unevaluated. It gives no obstruction for an isolated late-time readout or a reduced selection of thresholds.

## Averaging under rotations covers a general second-order pressure change

Suppose instead that \(\|g_t-S\|_{C^4}\le C t\) on the enlarged regular band, for example from a bounded second time derivative of pressure in spatial \(C^4\). Now its angular pressure acceleration may be fully three-dimensional. Write the true graph as its radial coordinate \(r=a(s,\theta,\phi)\). Take the reference graph with radial coordinate \(\bar a(s,\theta)=\int_0^{2\pi}a\,d\phi/(2\pi)\). The slope margin and implicit differentiation give \(\|a-s\|_{C^4}=O(t)\) for smooth \(S\). On the reference shell the true deformation is \(\mathrm{Id}+Y\), where \(Y=(a-\bar a)e_r\) evaluated at the reference labels. Let \(\delta=\|Y\|_{C^1}=O(t)\). The vector field \(Y\) has identically zero average under physical rotations about the laboratory axis: the actions rotate its base point and its vector components together. The construction of \(X_\chi\) and both poloidal multipliers applies unchanged to this axisymmetric comparison. In particular the tests and the first two spatial derivatives of their stress multipliers remain bounded uniformly by the spatial \(C^4\) assumption.

Let \(P\) now denote orthogonal averaging in the Hilbert space of tangential forms on this reference shell under the azimuthal circle action. Write \(A\) for the actual Hodge metric multiplier, \(S_X\) for its pulled-back magnetic-stress multiplier and \(Q_X\) for the reference stress multiplier. For these smooth graphs,
\[
 \|A-I\|+\|S_X-Q_X\|\le C\delta,\qquad
 \|P(A-I)P\|+\|P(S_X-Q_X)P\|\le C\delta^2 .
\]
To verify the second estimate, the matrix expressions are \(A=J L^*L\) and \(S_X=J L^*T_X(\mathrm{Id}+Y)L\), using \(L=E(E^*E)^{-1}\) for the tangential differential \(E=(I+DY)|_{T\Sigma}\); \(J=\det(I+DY)\). Their first variations are bounded linear functions of \(Y,DY\). Matrix inversion on the uniformly invertible range and the second-order Taylor bound for \(T_X(\mathrm{Id}+Y)\) give \(O(\delta^2)\) remainders in the multiplier norm. The first variations commute with physical rotations in the sense of equivariance: rotating \(Y\) gives the conjugate multiplier. For any invariant test and argument their pairing against the derivative equals its pairing against the derivative evaluated on the average of \(Y\), which is zero. This proves the invariant-block estimate uniformly, including when the magnetic periods vary arbitrarily from leaf to leaf.

For \(D=u-v\), the weighted Hodge estimate gives \(\|D\|\le C\delta\|u\|\). Its invariant part satisfies a stronger bound. The average \(PD\) is still exact leafwise; it has zero pairing with \(v\) and with \(Au\) by the two weak equations. Orthogonal projection therefore gives
\[
 \|PD\|^2=\langle PD,(I-A)v\rangle+\langle PD,(I-A)D\rangle
            \le C\delta^2\|PD\|\|u\|.
\]
The reference representative \(v\) and \(Q_Xv\) are invariant. In the difference of the two quadratic works, the term \(\langle v,(S_X-Q_X)v\rangle\) uses the small invariant block. The mixed term \(\langle D,Q_Xv\rangle=\langle PD,Q_Xv\rangle\) uses the small projected norm. The remaining mixed term has one factor \(S_X-Q_X\) and one \(D\); the last term is quadratic in \(D\). Consequently the absolute work difference is at most \(C\delta^2K=O(t^2)K\). This supplies precisely the quadratic work error used in the two-cutoff estimate, even though the actual surface map differs by \(O(t)\) in \(C^1\). Equations for the actual pulse at third order are unnecessary for this version.

This argument also gives a tolerance for an independently *altered pressure fit*. Work in fixed physical coordinate scales for the spatial \(C^4\) norm and put \(d=\|(p_{\rm fit}-p_0)/t-S\|_{C^4}\). For any small \(d\) the graph deviations and both reference multiplier deviations are \(O(d)\); the invariant stress error is \(O(d^2)K\). The pressure-work error is \(O(td)\), since \(\nabla p_{\rm fit}=t\nabla(S+O(d))\) and \(X_\chi=X_{\chi,0}+O(d)\). The broad and narrow tests now give \(z\le C(t+dK)\) and \(m_\chi t\le C(td+dz+d^2K)\). Hence there are fixed \(A,B>0\) such that every sufficiently close fit must satisfy \(m_\chi t\le Atd+BKd^2\). For \(Ad\le m_\chi/2\),
\[
  \|p_{\rm fit}-p_0-tS\|_{C^4}^{\,2}\ \ge\
    \frac{m_\chi t^3}{2BK}
\]
when \(K>0\). The true smooth history differs from its linear pressure extrapolation by \(O(t^2)\) in this norm. For a common finite energy cap this therefore excludes fitting the true pressure to \(o(t^{3/2})\) accuracy on the band. The constants and the physical units of the derivative weights must be specified before using this as a numerical pressure tolerance.

## A common pulse witness for the whole radial family

Take any connected band of complete concentric tori strictly inside the shaped wall and clear of the cylindrical axis. The formal operating corollary allows arbitrary interior radii \(a<r<b\); the N-279 application uses \(0.70\ell<r<0.75\ell\). Let \(P(r)\) be the initial scalar pressure of the proposed realized history and \(S(r)\) its initial production rate. Local rotationally equivariant collisions and reactions on initially isotropic radial preparations give a radial \(S\); electric and streaming terms in the scalar moment at rest integrate to zero. Further sources must be checked. Only the parts of these two functions on the chosen band enter the alternative.

1. **Nonconstant initial pressure.** Two distinct interior values suffice. On the closed segment between their radii the mean value theorem gives a point with \(P'\ne0\). Continuity of \(P'\) gives a regular open band about that point. On each of its complete tori the two magnetic periods are free but the round harmonic reduction of N-300 applies. Its three-radius force test contradicts \(P'\ne0\) at the chosen radius, even with arbitrary currents and no magnetic-energy cap. This proves the first branch for a pressure bump or dip with equal endpoint readings as well as for different plateau pressures.
2. **Initially isobaric with variable production.** Apply the same mean value argument to \(S\). It gives a regular subband where \(S'\) has fixed sign. For either sign choose the narrow reference test \(X_\chi=\pm\chi R^2\cos(2\theta)e_r\) at \(t=0\). Use precisely the preceding weighted-mean subtraction on the deformed axisymmetric graph with \(k=\pm(R_0+s\cos\theta)^2\cos(2\theta)\). Its round mean already vanishes. Indeed \(\int R\cos(2\theta)d\theta=\int\cos(2\theta)d\theta=0\), so both round magnetic coefficients vanish, including the poloidal curvature term. Its pressure work is nonzero because
   \[
        \int_0^{2\pi}(R_0+s\cos\theta)^3\cos(2\theta)\,d\theta
                     =\tfrac32\pi R_0s^2>0 .
   \]
   Summing over the four quarter-turns gives \(6R_0s^2\cos^2(2\theta)\) in the cubic expression, with both lower expressions zero. Choose the sign opposite \(S'\). Then \(m_\chi=3\pi^2\mu_0R_0\int\chi s^3|S'|ds>0\). Keep the original first-harmonic broad test, which needs only a pressure work of order \(O(t)\) and retains its strictly positive poloidal coefficient. The two-test and group-averaging proofs apply with exactly the same orders, for an outward-rising production rate as well as an outward-falling one.

In the nonradiating model, a thermal hot D–T plateau with its certified positive reaction and pressure-production rate, paired with a tritium-free thermal cold plateau stationary under the stipulated collision law, supplies unequal rates. Equality of *pressure* between the endpoints has no effect on this rate test. A nonthermal cold plateau can relax or radiate at a nonzero rate; its actual rate must then be supplied. Under smoothness, different readings at the ends of the transition imply different interior readings by continuity. A pressure or source change hidden beyond the wall, or confined to incomplete tori cut by it, supplies no interior regular band. External supports, coils and arbitrary changes to fields outside an actual interior active band cannot alter its compactly supported tests.

The formal result extracts the same design witness and the same realized kinetic pulse history used in the finite-pulse performance predicate. The initial pressure readings and the rate come from that history. In the initially constant branch, a scalar equilibrium maintained on that history supplies the two work inequalities at every sufficiently early positive time, together with a common finite magnetic-energy cap; the fields at distinct times may be independent. The formal proof chooses a time inside both the declared duration and the valid initial prefix and derives a contradiction. In the nonconstant branch just its launch field is needed. An equilibrium predicate requiring only one snapshot, or a kinetic predicate requiring only pressure floors, lacks the maintained-pressure hypothesis for the second branch. [Operating predicate](../../PlasmaLean/Theory/Contract/FinitePulse.lean) · [Common-witness theorem](../../PlasmaLean/Design/IsobaricPressureResponse.lean)

## Changed initial fields, carriers and heat control

An independent static fit can use every smooth magnetic field. For the *kinetic history* an arbitrary smooth solenoidal \(B_0\) with the original radial populations and \(E_0=0\) also gives the two pressure derivatives of the first proof, if a local regular Maxwell–kinetic evolution with compatible wall data exists. Even a nonaxisymmetric launch electric field leaves the first pressure derivative \(S(r)\) unchanged by parity at rest. The azimuthal averaging proof then applies if its higher spatial regularity holds for that evolution. The isotropic particles carry zero current at ignition. A nonvacuum field with nonzero curl uses displacement current in Maxwell's equations, and represents an initially static Maxwell state only with compatible extra carriers. The compensating odd carrier preparation of N-297 changes the kinetic input; its source and first pressure derivative require a separate computation. [Initial-current preparations](shaped-wall-reactive-field-slew.md)

The result extends to other kinetic laws or controls producing the required radial first pressure rate and response regularity. A suitable distributed control can evade these premises by making the pressure rate spatially constant already at birth. In the original model bounded cooling per existing alpha has zero launch derivative with initially empty ash. N-286's different fluid with a reaction-correlated recoil receiver specifies how work, momentum and extracted energy could instead be accounted at birth. It carries its own throughput and material assumptions. No kinetic control satisfying all five criteria at the device wall follows here. [Heat-control model and power required at ignition](shaped-wall-isobaric-heat-control.md)

The remaining options include making both scalar profiles constant to first order on all relevant complete round bands, preparing the plasma on different flux surfaces, or using an operating model with genuine inertia or nonscalar stress at ignition. Equal endpoint rates alone do not suffice if an interior production hump remains. None of these changes by itself constructs a working equilibrium.

The Lean module verifies the isotropic tensor contraction, weighted angular cancellation, integral estimates for both poloidal multipliers, the group-averaged Hodge and stress inequalities, the nested work budget and its inverse-time and fixed-cap consequences. It also proves the quarter-turn pressure moment, the existence of an interior regular leaf under local \(C^1\) regularity, and the common-witness finite-pulse exclusion for the two branches. The pressure derivatives of the chosen kinetic solution, geometry of the averaging and identification of multipliers on the actual level sets are the analytic inputs documented above. [Formal declarations](../../PlasmaLean/Design/IsobaricPressureResponse.lean)
