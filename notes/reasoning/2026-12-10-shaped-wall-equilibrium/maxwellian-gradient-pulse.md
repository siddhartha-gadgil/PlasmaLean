# Testing a thermal profile with four velocities

A positive, drifting local Maxwellian maintained throughout a pulse by Newton–Lorentz transport and a source whose ratio to the Maxwellian is at most quadratic in velocity has spatially constant temperature at each interior time. Density, bulk flow, temperature and fields may vary in time. A finite core–edge contrast demands a velocity-dependent residual whose minimum magnitude can be read from four thermal velocities, or from a single Gaussian heat-mode projection. Both tests are local in space and time, so they apply inside the shaped wall without a particle boundary condition.

## The directional residual

Write temperature in energy units as \(\Theta>0\), species mass as \(m>0\), \(h=\sqrt{\Theta/m}\), \(w=v-u(t,x)\), and

\[
M=\exp\{A-|w|^2/(2h^2)\},\qquad A=\log[n(2\pi h^2)^{-3/2}].
\]

For \(C^1\) parameters, set \(D_v=\partial_t+v\cdot\nabla_x\) and \(L=D_v+a\cdot\nabla_v\), where \(a=q(E+v\times B)/m\). At one interior event,

\[
\frac{LM}{M}=D_v A-\frac{w\cdot(a-D_vu)}{h^2}
                    +\frac{|w|^2}{h^3}D_vh .
\]

For a unit vector \(e\) put \(w=ze\). All three of \(D_v A,\ a-D_vu,\ D_vh\) are affine in \(z\), since \(D_v=D_u+z\partial_e\) and the acceleration is affine in \(v\). The only cubic term comes from spatial temperature variation. Its coefficient is

\[
d=\frac{\partial_e h}{h^3}=\frac{m\,\partial_e\Theta}{2\Theta^2}.
\]

This includes electric work, rotation, shear, density evolution and even time-dependent electromagnetic fields. Dolmaire isolates the same cubic term for unforced Boltzmann transport before imposing any boundary conditions. The global classifications under bounce-back or specular reflection use further hypotheses. [Dolmaire, Theorem 1 and §2.1, equations (2.5)–(2.12)](https://arxiv.org/html/2501.02431v2#S2)

## A sharp four-velocity test

Take any source \(S_2\) for which \(S_2/M\) is quadratic or lower in velocity at this event. Let \(R(z)=(LM-S_2)/M\) at \(v=u+ze\). For any spacing \(s>0\),

\[
R(2s)-2R(s)+2R(-s)-R(-2s)=12s^3d.
\]

If all four sampled magnitudes are at most \(\delta\), then \(|d|\le\delta/(2s^3)\). The constant is sharp because \(R(z)=d(z^3-3s^2z)\) has all four magnitudes \(2s^3|d|\). At \(s=h\) this gives \(2|\partial_e h|\le\delta\). On a curve of physical arclength \(L_0>0\) from edge to core, apply the bound with \(e\) equal to its local unit tangent. At each fixed time,

\[
\sup_{\rm curve,\,four\ velocities}|R|
   \ \ge\ \frac{2|h_{\rm core}-h_{\rm edge}|}{L_0}.
\]

A connected open plasma domain is polygonally connected, so vanishing of the residual throughout the domain implies uniform spatial \(\Theta\). If the input is only one Maxwellian snapshot, the actual \(\partial_t f\) at that instant need not be tangent to the Maxwellian family. Applying the proof to that snapshot requires this additional derivative information.

For scale, take a declared deuteron mass \(3.344\times10^{-27}\) kg, core \(\Theta=10\) keV, edge \(\Theta=0.1\) keV, and a 1 m path. The speed difference is approximately \(6.23\times10^5\) m/s. The four-sample threshold at each such time is approximately \(1.246\times10^6\ {\rm s}^{-1}\). The bound applies to the specific rate \((LM-S_2)/M\). Converting it to heating power, particle losses or a relaxation time requires the corresponding kinetic model.

## The sharp Gaussian test and its pulse integral

At each event let \(X=(v-u)/h\) and let \(\gamma\) be the standard three-dimensional normal probability measure, so \(M\,dv/n=d\gamma\). In these variables \(R=LM/M\) has cubic part \(|X|^2X\cdot\nabla h\). Define \(H_i=(|X|^2-5)X_i\). Parity makes \(H_i\) orthogonal to every constant and quadratic monomial. The linear moments vanish because \(\mathbb E(X_iX_j|X|^2)=5\delta_{ij}\). The radial moments give \(\mathbb E(X_i^2|X|^4)=35\), hence \(\mathbb E(H_iH_j)=10\delta_{ij}\). Equivalently, isotropy reduces the two diagonal moments to \(\mathbb E|X|^4/3=5\) and \(\mathbb E|X|^6/3=35\). Subtracting \(\sum_i H_i\,\partial_i h\) from \(R\) leaves a polynomial of degree at most two. Orthogonal projection therefore gives the exact identities

\[
\nabla h=\frac1{10}\int H(X)R(X)\,d\gamma(X),\qquad
\inf_{\deg Q\le2}\|R-Q\|_{L^2(\gamma)}=\sqrt{10}\,|\nabla h|.
\]

The component along the temperature gradient is the cubic heat-current mode in Krommes's Braginskii derivation. His enthalpy subtraction supplies the linear term proportional to \(5X_i\). The normalization above uses the probability measure \(M\,dv/n\); no collision-time coefficient enters these moment identities. [Krommes, equations (3.33), (4.33) and (A18b)](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/projectionoperator-methods-for-classical-transport-in-magnetized-plasmas-part-1-linear-response-the-braginskii-equations-and-fluctuating-hydrodynamics/F1E4EA77CBE49A7AE95554BAB9361E7F)

For a fixed length-\(L_0\) path and any measurable quadratic subtraction \(Q\) depending on position and time, spatial Cauchy–Schwarz yields the pulse requirement

\[
\int_0^T\!\!\int_0^{L_0}\!\|R-Q\|_{L^2(\gamma)}^2\,ds\,dt
 \ \ge\ \frac{10}{L_0}\int_0^T|h_{\rm core}(t)-h_{\rm edge}(t)|^2\,dt .
\]

This uses arclength and the local normalized velocity measure. A full-device volume or energy budget requires the relevant spatial weights. For the deuteron example, the threshold for the maximum local RMS residual along the path is approximately \(1.970\times10^6\ {\rm s}^{-1}\).

## Which term supplies the residual?

Elastic single-species Boltzmann or Landau self-collisions vanish on a local Maxwellian at each event. In the multispecies Landau model this cancellation holds for a common local temperature and drift of the interacting species; distinct species temperatures or drifts can activate interspecies collisions. A spatially varying temperature under exact Maxwellian evolution then requires support from a term whose normalized velocity dependence has the measured cubic component. Heating specified only by an integrated power supplies no such velocity-space information. [Multispecies Landau entropy and Maxwellians](https://arxiv.org/abs/1602.07135)

If the actual distribution is \(f=M+g\), its equation \(Lf=C[f]+S\) gives \(LM/M=(C[f]+S-Lg)/M\). The thermal contrast constrains that whole combination. It does not yield a lower bound on the amplitude of \(g\), the wall heat load or fusion output by itself. The earlier stationary drift-free audit additionally uses quasineutrality to constrain density and electric field. The pulse result leaves those quantities and the time dependence of a spatially uniform temperature open. [Earlier kinetic audit](kinetic-audit.md)

Lean verifies the derivative of \(M\) along a characteristic, the event formula on the velocity line for realized jets, the thermal-speed derivative, the sharp four-sample estimate and its equality example, and the arclength contrast and zero-residual consequence. The Gaussian projection and space–time integral above are manuscript derivations. [MaxwellianPulseGradient.lean](../../../PlasmaLean/Theory/Kinetic/MaxwellianPulseGradient.lean)
