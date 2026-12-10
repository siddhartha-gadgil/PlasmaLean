# How much entropy must the current in the shaped plasma produce?

| Field | Value |
| --- | --- |
| ID | N-249 |
| Kind | Finite-time current obstruction and kinetic rigidity |
| Addresses | G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-222, N-230, N-238, N-242 |
| Dependency requirement | An ordinary conduction current, a positive electron–ion collision coefficient and control of one relative momentum moment on the chosen interval. |
| Produces | An entropy budget for current-carrying plasma layers and an obstruction to a sealed entropy-returning kinetic maintenance cycle. |
| Difficulty | Recovering the carrier moments, allowable entropy increase and boundary entropy flow in a reacting device. |
| Status | The weak collision test, integration by parts and spatial geometry have mathematical derivations. Lean checks the test algebra, integral inequality, launch constants, two-fuel current estimate and finite-pulse exclusion. |
| Lean evidence | [CollisionalCurrentEntropy](../../PlasmaLean/Theory/Kinetic/CollisionalCurrentEntropy.lean) in the default library. |
| Audit evidence | The microscopic tensor is symmetric in an unordered pair of species. The bound distinguishes mechanical velocity, momentum per mass, displacement current and heat. |
| Last updated | 10 December 2026 |

A quasineutral plasma carrying conduction current must generate collisional entropy. For the smooth shaped-wall launch this is a strict cost wherever the magnetic transition carries current. It remains positive for non-Maxwellian spectra and applies at finite times. The following estimate works for the classical Landau and relativistic Beliaev–Budker collision laws. It does not assume a resistivity, weak drift or near-equilibrium linearization. This is an implication for sufficiently regular kinetic states, with independently stated collision and moment inputs. [Launch densities and curl current](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md) · [Multispecies collision operator, Eqs. 1–8](https://arxiv.org/pdf/1903.07403) · [Related Coulomb dissipation and fifth-moment estimates](https://arxiv.org/abs/1510.08704)

### A collision test that measures the mean drift

Work at one position and time. Take a species pair \(s,t\), smooth nonnegative densities \(f_s,f_t\), positive number densities \(n_s,n_t\), and the product of their normalized momentum laws as probability measure. Use physical momentum \(p,p'\), energy including rest \(E_s,E_t\), and velocity \(v_s=\nabla_p E_s\). Set

\[
 D=\nabla_p-\nabla_{p'},\quad g=v_s-v_t,\quad z=p/m_s-p'/m_t,\quad
 \kappa=1/m_s+1/m_t,\quad S=\nabla_p\log f_s-\nabla_{p'}\log f_t.
\]

All kernel values below are in the SI convention of Hirvijoki. The entropy production of the unordered pair in units of \(k_B\) is \(d_{st}=C_{st}n_sn_t\,\mathbb E[S\cdot Q S]\), with \(C_{st}=q_s^2q_t^2\ln\Lambda_{st}/(8\pi\epsilon_0^2)>0\). Changing variables from momentum per mass to physical momentum gives the two score gradients above. Integrations by parts require decay at momentum infinity or smooth compact support, and finite integrals. At zeros of a smooth nonnegative density its gradient is zero. One can use the score only on the positive set, retaining \(fS=\nabla f\). The diagonal \(g=0\) is null for absolutely continuous independent populations.

For a unit vector \(h\) form \(X=(g\cdot z)h-z(g\cdot h)=g\times(h\times z)\). The tensor \(Q\) has kernel spanned by \(g\). Thus \(X\) belongs to its positive plane. Its pair divergence has a simple expression:

\[
 D\cdot X=-2\kappa\, g\cdot h .
\]

Indeed \(D_i z_j=\kappa\delta_{ij}\), and \(D_i g_j=D_j g_i\) because \(g=D(E_s+E_t)\). The two Hessian terms cancel exactly. Integrating against the product density gives \(\mathbb E[S\cdot X]=2\kappa\,(\bar v_s-\bar v_t)\cdot h\). For different masses and high speeds, replacing \(g\) by \(z\) in the kernel nullspace would invalidate the argument.

Let \(\lambda_\perp\) be the smaller positive eigenvalue of \(Q\), and \(M_{st}=\mathbb E[|g|^2|z|^2/\lambda_\perp]\). Choose \(h\) along the mean drift. Pointwise Cauchy–Schwarz in the collision tensor and then in the pair probability space gives

\[
 d_{st} M_{st}\ \ge\
      4 C_{st}\kappa^2 n_sn_t |\bar v_s-\bar v_t|^2 .
\]

This also follows by integrating the square inequality \(2k S\cdot X\le S\cdot Q S+k^2 |g|^2|z|^2/\lambda_\perp\) and optimizing the scalar \(k\). The bound vanishes for equal mean velocities, which can still allow collisional thermal relaxation. [Lean integral and drift bound](../../PlasmaLean/Theory/Kinetic/CollisionalCurrentEntropy.lean) · [Relativistic collision tensor and eigenvalues, Eqs. 27–31](https://arxiv.org/pdf/1806.08720)

In the classical case \(z=g\), \(\lambda_\perp=1/|g|\), hence \(M_{st}=\mathbb E|g|^5\). For the relativistic tensor write \(u=p/m_s,\ u'=p'/m_t\), \(\gamma=\sqrt{1+|u|^2/c^2}\), \(r=\gamma\gamma'-u\cdot u'/c^2\), and \(w=c\sqrt{r^2-1}\). The eigenvalue on the direction orthogonal to both momenta is \(r^2/(\gamma\gamma' w)\), and the other positive eigenvalue is at least as large. This follows from the cited eigendecomposition and extends to collinear distinct velocities by continuity. Thus

\[
 M_{st}\le \tfrac c2\,\mathbb E[\gamma\gamma' |g|^2|z|^2],
\]

using \(2\sqrt{r^2-1}\le r^2\). This bound accommodates unbounded momentum populations with a finite weighted moment.

### A current and a finite duration on one device

For quasineutral D, T and electrons, \(J=e\sum_{i=D,T} n_i(\bar v_i-\bar v_e)\). Weighted Cauchy–Schwarz and \(n_D+n_T=n_e\) give \( |J|^2/e^2\le n_e\sum_i n_i|\bar v_i-\bar v_e|^2\). Sum the two pair estimates. Where the ingredients are present, every positive lower bound

\[
  \eta \ \le\ \min_i\,4C_{ei}\kappa_{ei}^2/(e^2 M_{ei})
\]

gives a pointwise production floor \(d_{\rm elastic}\ge\eta |J|^2\). Empty species may be omitted. For a nonneutral state the controlled current is \(J-\rho\bar v_e\), and a mixture containing doubly charged ash requires the charge-weighted Cauchy factor \(\sum_i q_i^2 n_i\). A single moving charged cloud can carry current without this interspecies cost.

For the narrow N-242 launch \(\gamma_e\le1.04\), both fuel speeds are below \(0.0041c\), and the odd electron correction supplying the transition current leaves the same support. Therefore \(\gamma_e\gamma_i<1.041,\ |g|<0.280c,\ |z|<0.291c\). These give \(M_{ei}<0.0035c^5\). If the local Coulomb logarithms are at least 15, \(C_{ei}>5.0\times10^{-54}\) in this SI convention. Using \(m_e<9.11\times10^{-31}\) kg, \(e<1.603\times10^{-19}\) C and \(c<3.0\times10^8\) m/s gives **\(d_{\rm elastic}>1.10\times10^5 |J|^2\)** wherever \(J\ne0\), in \(k_B\) units per cubic metre per second when \(J\) is measured in A/m². This is an instantaneous inference for the actual carrier data with the stated collision law added. It gives no time of validity for a support cap after collisions or alpha births. [Stopping-time spectra](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md) · [CODATA constants](https://physics.nist.gov/cuu/Constants/Table/allascii.txt)

In a toroidal plasma with cylindrical radius \(R\ge R_{\min}>0\), let \(I(\phi,t)=\int J_\phi\,dR\,dz\) through a meridional section. If the current flows in a portion of area at most \(A\), Cauchy–Schwarz gives \(\int_{\rm section}|J|^2R\,dR\,dz \ge R_{\min}|I(\phi,t)|^2/A\). Integrate over \(\phi,t\). A through-current of magnitude at least \(I_*\) on every meridian for duration \(T\), with \(\eta\) a common positive lower bound throughout the current-carrying region, requires

\[
   \Delta S_{\rm elastic}/k_B\ \ge\
      2\pi R_{\min}\,\eta T I_*^2/A.
\]

For a history with a measured finite entropy allowance this is a lower bound on the current-carrying area. At fixed nonzero current and temperature/moment bounds, shrinking that area to zero cannot yield a sequence of finite-cost kinetic realizations. On a closed nonreacting specular device the Lorentz transport preserves phase volume and supplies no kinetic entropy. Returning to the initial entropy over any positive interval is then impossible with a sustained nonzero conduction current. A driven, reacting or open plasma can increase stored entropy or export it. Its entropy balance must include reactions, fueling, radiation, wall interaction and control operations with their respective signs. An upper current limit alone does not give \(I_*\), and Ampère circulation during a pulse can include displacement current. The probe charges entropy to the plasma carriers, excluding impressed currents carried by the conductor. Converting this bound to watts needs an independently specified heat reservoir or free-energy ledger.

### Equality in a sealed reference

There is a further rigidity test in the **nonrelativistic elastic model** on the literal N-220 shaped conducting wall. Assume positive smooth populations throughout the connected vessel, ordinary specular reflection, stationary equipotential boundary, closed sources, and kinetic entropy returning to its initial value after a finite interval. Nonnegative entropy production vanishes throughout. Equality in the multispecies Landau form gives local Maxwellians with common temperature and drift for the interacting species. It follows, for example, by taking identical-species velocity pairs arbitrarily close in the vanishing projected score: the Hessian of each log distribution is scalar, and mixed derivatives make this scalar spatially constant in *velocity*. Normalization requires a negative quadratic coefficient. Cross-species vanishing then identifies temperature and drift. The next steps concern their dependence on position and time. [Multispecies entropy and Maxwellian equilibria](https://arxiv.org/abs/1602.07135) · [Local Maxwellians under specular reflection](https://arxiv.org/abs/2501.02431)

Write \(\log f_s=a_s(x,t)+m_s b(x,t)\cdot v -m_s\beta(x,t)|v|^2/2\), where \(\beta=1/\Theta>0\). Streaming in the Lorentz field is polynomial in \(v\) after division by \(f_s\). Its cubic coefficient forces \(\nabla_x\beta=0\). The quadratic coefficient gives \({\rm sym}\,\nabla b=(\partial_t\beta/2)\mathrm{Id}\). Specular reflection forces \(b\cdot n=0\) on the wall. Integrating the trace by the divergence theorem gives \(\partial_t\beta=0\). Thus \(b\) is a Euclidean Killing field tangent to the wall. The actual marked vessel has only finitely many rigid symmetries, so \(b=0\). The linear and constant coefficients now give \(\nabla a_s=q_s\beta E\) and \(\partial_t a_s=0\). The distributions and electric field are stationary, and the ordinary plasma current vanishes. This argument allows drifting initial data and time-dependent fields. For an interior material liner one must check its own rigid symmetries. [Exact original wall symmetry group](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md) · [Related Maxwell–Boltzmann reduction](https://arxiv.org/abs/1606.05586)

Finally take total plasma charge zero; local neutrality need not be assumed. The last gradient equation supplies a single-valued potential \(E=-\nabla\phi\) despite the toroidal topology. All densities are Boltzmann functions of \(\phi\). Their net charge density \(\rho(\phi)\) is strictly decreasing, with a unique zero \(\phi_*\) for a positive mixture of charges of both signs. Multiply Poisson's equation by \(\phi-\phi_w\), with \(\phi_w\) the constant wall potential. Integration by parts yields

\[
 \epsilon_0\int |\nabla\phi|^2+\int -(\phi-\phi_*)\rho(\phi)
       =(\phi_*-\phi_w)\int\rho =0 .
\]

Both left-hand terms are nonnegative. Hence all densities are uniform, \(E=0\), and Maxwell's equations give a static curl-free plasma field. This excludes a pressure or current layer under the stated return-of-entropy hypothesis. A transient burn producing entropy, a heat bath, or a vacuum boundary where the assumed positive local populations cease to exist requires its own test.

### Joule heat from current through a longitudinal ribbon

Suppose an actual conducting annulus \(U\simeq\mathbb T^2\times[a,b]\) carries ordinary current density \(J\), with \(\operatorname{div}J=0\) and \(J\cdot n=0\) on both boundary tori. Use the Euclidean volume and induced metric of the device, or any specified Riemannian metric. Let \(q^1:U\to\mathbb R/(2\pi\mathbb Z)\) be a poloidal angle extending the marking. The cut \(q^1=\mathrm{constant}\) runs longitudinally between the two boundary surfaces. All such cuts have the same oriented current \(I\) by the divergence theorem. For any smooth single-valued \(\chi\), set \(h=dq^1/(2\pi)+d\chi\). The coarea formula and integration by parts give the signed identity

\[
\int_U h(J)\,dV=\frac1{2\pi}\int_0^{2\pi}I\,dq^1+\int_{\partial U}\chi J\cdot n\,dA-\int_U\chi\operatorname{div}J\,dV=I.
\]

For scalar electrical resistivity \(\rho_\Omega>0\) in ohm metres, assume the specified dissipative constitutive law gives Joule power \(P_\Omega=\int_U\rho_\Omega |J|^2\,dV\), or bounds dissipation below by this quantity. Write \(G_h=\int_U |h|^2/\rho_\Omega\,dV\) in siemens. Cauchy–Schwarz with weights \(\rho_\Omega^{1/2}\) and \(\rho_\Omega^{-1/2}\) gives

\[
P_\Omega\,G_h\ \ge\ I^2. \tag{1}
\]

Every tested representative supplies an upper bound on the optimum conductance \(G_*=\inf_\chi G_h\). Smooth bounded positive resistivity on a compact smooth annulus gives the minimizing representative by the elliptic Neumann problem \(\operatorname{div}(h^\sharp/\rho_\Omega)=0\), \(h^\sharp\cdot n=0\); constants in \(\chi\) have no effect. It has \(G_*>0\) by its unit period, and \(J=Ih^\sharp/(\rho_\Omega G_*)\) attains (1) with the minimizing representative under the specified total cut current alone. Additional equilibrium and carrier constraints can raise the cost. For anisotropic strictly positive symmetric resistivity replace the two quadratic forms by \(J\cdot\boldsymbol\rho J\) and \(h^\sharp\cdot\boldsymbol\rho^{-1}h^\sharp\). The earlier kinetic law supplies an independent application of the same integral inequality. If its actual carrier moments give a positive coefficient \(\eta_S\) throughout the current region, then \( (\dot S_{\rm elastic}/k_B)\int_U |h|^2/\eta_S\,dV\ge I^2\). This gives an entropy cost without a resistive closure. Its two factors have different units from electrical power and conductance.

The shape can give a simple conductance bound without solving the elliptic problem. In physical cylindrical coordinates \((R,\phi,Z)\), let \(r^2=(R-R_0)^2+Z^2\) and suppose the entire annulus lies in \(0<a\le r\le b<R_0\), in the usual poloidal marking. The polar angle about the reference circle gives \(|h|=1/(2\pi r)\). If the conductivity is bounded by \(\sigma_{\max}\), comparison with the enclosing round annulus and angular integration give \(G_*\le G_h\le\sigma_{\max} R_0\log(b/a)\). This uses the full circumference, since the volume element is \(r(R_0+r\cos q^1)\,dr\,dq^1\,d\phi\). It avoids charging the squared full-device current to the resistance of a single cell.

For time-dependent states, (1) may be integrated whenever the stated pairing measures the actual conduction current at the times used. With \(|I(t)|\ge I_*\) and \(G_h(t)\le G_{\max}\) almost everywhere during \(T\) seconds, the required Joule heat is at least \(T I_*^2/G_{\max}\) joules. More generally use \(\int I(t)^2/G_h(t)\,dt\), which by temporal Cauchy–Schwarz is at least \((\int I(t)\,dt)^2/\int G_h(t)\,dt\) for positive integrated conductance. In a smooth, static, nested, zero-meridional-current repair, N-252 supplies \(|I|\ge2\pi R_{\min}\Delta p/B_{\max}\) with the oriented poloidal current crossing this very ribbon, for an outward monotone pressure drop and forward mean toroidal guide. At \(320\,\mathrm{kPa}\), \(R_{\min}=4\times10^9\,\mathrm m\) and \(B_{\max}=5\,\mathrm T\) this gives \(1.60849\times10^{15}\,\mathrm A\) conservatively. Applying that value throughout a burn requires an actual conduction-current history supporting it. A dynamical pressure difference alone supplies no such lower bound. Transient Ampère data need the displacement-current subtraction, and charge accumulation or current across either boundary also changes the coarea identification. The two Lean results `ohmic_ribbon_bound` and `ohmic_ribbon_pulse` check the spatial integral and pulse implications, given the physical current pairing. [Pressure and ribbon current](shaped-wall-poloidal-current.md) · [Lean statements](../../PlasmaLean/Theory/Kinetic/CollisionalCurrentEntropy.lean)

### Wall traction and external work

Traction power is \(\int_{\partial U}\mathbf t\cdot v_{\rm wall}\,dA\). A fixed ideal support has zero mechanical power for every load history. For an exact check on the literal shaped N-220 wall, take neutral homogeneous stationary isotropic species with specular reflection, \(E=0\) and the original vacuum guide \(H\). Their common temperature may be chosen positive and the density fixed to give pressure \(p\). The kinetic stress produces the full dilation moment \(p\int x\cdot n\,dA=3p|U|\) on the *whole vessel* \(U\). All mechanical and electromagnetic wall power is zero. This example has uniform pressure. A separate pressure-jump example is the supported ideal sheet with stationary surface currents and static fields, whose mechanical support likewise has zero velocity. It belongs to the ideal conductor model. With finite resistance the Joule heat in (1) can draw on prepared magnetic or flow energy. Inferring external electrical draw requires the energy change of those stores, electrical work at the ports and other transfers. The nominal shaped pulse specifies neither an all-time ribbon resistivity and current nor those supply measurements. [Time-dependent traction balance and required measurements](shaped-wall-finite-pulse-virial.md) · [Supported ideal pressure sheet](shaped-wall-tilted-sheet.md)
