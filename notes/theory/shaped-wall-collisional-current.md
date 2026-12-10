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
