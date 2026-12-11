# A toroidal material exposes every common Cartesian beam direction

| Field | Value |
| --- | --- |
| ID | N-412 |
| Kind | Surface-normal measure, one-sided angular comparison and finite-pulse obstruction |
| Addresses | G-1, G-2, G-8, G-10, Q-39 |
| Depends on | N-220 shaped tube, N-265 material graph, N-362 normal coordinates, N-369 Gauss map, N-408 short-gate gain, N-409 fast-pressure tail, N-410 electric-field flight |
| Requires | The actual fast outgoing trace on the inner parallel surface of a regular layer and the field, curvature and attenuation bounds for the counted flights. Angular pressure has a common Cartesian component or the stated measured deficit. The short-duration gain test uses the same startup and fuel account as N-408. |
| Produces | On sufficiently weak shaped members every Cartesian direction has outward cosine at least 0.8 on more than 5.9% of the material. Even a one-sided fast population can exceed the 2 ps and 4 μs material allowances. An alternative bound uses only material area and maximum absolute Gaussian curvature. |
| Status | The surface-normal measure, perturbation of the actual wall, angular-deficit transport and first-hit identifications are manuscript proofs. Lean verifies paired areas, scalar cap integral, directional averaging, perturbation and energy margins, and the native duration exclusion. |
| Last updated | 11 December 2026 |

A beam directed along a single Cartesian vector can graze one patch of the material. On the sufficiently weak N-220 torus, **more than 5.9% of the material faces that beam with outward normal cosine above 0.8**, whatever direction the beam takes. This gives a heat obstruction for emissions with a common laboratory angular spectrum even when their angular distribution is strongly anisotropic or one-sided. For an actual fast-pressure tail of 26500 Pa above \(\gamma=1.8\), the 120 μm layer of N-410 receives over **0.48 J/m² by 2 ps**, with a full percentage point of allowance for angular mismatch or missing emission. The whole-wall operating budget for that prefix is \(1.2\times10^{-9}\) J/m². [Fast pressure from a conservative buffer](shaped-wall-buffer-energy-defect.md) · [Trajectories in a bounded electric field](shaped-wall-bounded-electric-flight.md)

## A uniform cone on the actual shaped family

For a circular ring torus of major radius \(R\) and minor radius \(a<R\), take poloidal angle \(\theta\) and azimuth \(\phi\). Its outward normal and area factor are
\[
 n_0=\cos\theta\,e_\rho(\phi)+\sin\theta\,e_z,\qquad
 dA_0=a(R+a\cos\theta)\,d\theta\,d\phi .
\]
A normal at latitude \(\lambda\) and longitude \(\psi\), away from the poles, has preimages \((\lambda,\psi)\) and \((\pi-\lambda,\psi+\pi)\) modulo \(2\pi\). Their area factors sum to \(2aR\). Consequently the normal pushforward of *normalized* material area is
\[
 (n_0)_*(dA_0/A_0)
   =\frac{2}{\pi\cos\lambda}\,d\sigma,\qquad
 d\sigma=\frac{\cos\lambda}{4\pi}\,d\lambda\,d\psi .
\]
The poles carry no area atoms. The density is everywhere at least \(2/\pi\) relative to uniform spherical probability, independently of aspect ratio. This differs from simply taking uniform poloidal normals on a single cross section.

Identify the actual wall with this round torus by its physical material parameters. In minor-length units its radius is \(\rho(\theta,N\phi)=1+\epsilon h+\epsilon^2k\); the radius and first derivatives in \(\theta,s=N\phi\) approach \(1,0,0\) uniformly. Indeed the two tangent vectors divided by \(a\) and \(R=Na\) are \(\rho_\theta e_r+\rho e_\theta\) and \((1+\rho\cos\theta/N)e_\phi+\rho_s e_r\), in the local meridional frame. Their cross product stays uniformly away from zero for small shaping. The true outward normals approach \(n_0\) uniformly and the true normalized area density approaches the normalized reference one in relative error. Choose a sufficiently weak finite member so \(\|n-n_0\|_\infty\le0.01\) and the latter density ratio is at least 0.99. Uniform physical dilation preserves both statements and can additionally secure the N-410 tubular curvature bounds. The same two measured comparisons can replace this existence argument on any particular member. [Material graph in cell coordinates](shaped-wall-gyrotropic-wall-compatibility.md) · [Shaped magnetic characteristics](shaped-wall-characteristic-aperture.md)

For a fixed Cartesian unit direction \(\omega\), put \(z=\omega\cdot n_0\). On \(z\ge0.81\), the actual cosine \(\omega\cdot n\) is at least \(z-0.01\ge0.8\). Under \(\sigma\), \(z\) is uniform on \([-1,1]\). Thus the fraction of actual area with outward cosine at least 0.8 is at least \(0.99(2/\pi)(0.19/2)>0.059\). Its *cosine-weighted* area obeys the stronger transport estimate
\[
 G(\omega)=\frac1A\int_W g_y(\omega)\,dA_y
 \ge0.99\,\frac2\pi\int_{0.81}^1 (z-0.01)\frac{dz}{2}>0.053,\qquad
 g_y(\omega)=(\omega\cdot n_y){\bf1}_{\omega\cdot n_y\ge0.8}.
\]
Here \(A=|W|\). The area calculation uses a one-sided cap, so no reversal symmetry of the beam is needed.

There is a second geometric estimate for *any* smooth embedded toroidal material with \(K_*=\max_W|K_G|\), its maximal absolute Gaussian curvature. The outward Gauss map is onto by maximization of a height function on the enclosed body. Its degree is \(\chi(W)/2=0\). Hence every regular normal has at least two preimages: at a regular value there is at least one and the signed count vanishes. Sard's theorem and the area formula for the Gauss map, whose absolute Jacobian is \(|K_G|\), give \(\int_W f(n_y)|K_G|\,dA\ge2\int_{S^2} f\,d\Omega\) for every nonnegative angular test. In particular
\[
 G(\omega)\ge\frac{8\pi}{A K_*}\frac{1-0.8^2}{4}.
\]
The product \(A K_*\) is invariant under uniform dilation. N-369 previously used surjectivity to constrain reflecting templates. The multiplicity and actual normalized area here give a lower bound for outgoing kinetic flux. The neutron projection-area argument counts different objects, namely rays emitted in a volume. [Gauss map on the shaped material](shaped-wall-rotation-orbits.md) · [Gauss map degree, §5.4](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf#page=204) · [Volume-emitted neutron rays](shaped-wall-neutron-escape-area.md)

## Which angular variations are covered?

Identify each point of an inner parallel emitting surface \(d=L\) with its material footpoint \(y\). Its outward normal is the same \(n_y\). At time \(t\) let \(\mathcal P_{y,t}\) be the positive direction measure of fast scalar pressure at the emitter, summing the designated species, with weight \(r|v|/3\) per particle in laboratory phase coordinates. If only the outgoing trace is supplied, all the comparisons below need its values only on the tested outgoing cone. If \(K/r\ge k_v\) on the fast range, the cone's outgoing energy per unit time and **actual emitter area** is at least \(3 k_v\int g_y\,d\mathcal P_{y,t}\).

For example, \(\mathcal P_{y,t}\ge p_*\nu_t\) on the cone for every \(y\), where \(\nu_t\) is a common probability measure on directions in a fixed Cartesian frame. Integrating over material footpoints and interchanging positive integrals gives a lower bound \(0.053 p_*\) for the material-area mean of \(\int g_y\,d\mathcal P_{y,t}\). This accommodates singular one-sided beams in the geometric inequality, smooth approximations respecting a spin ceiling in a physical model, and arbitrary changes of the common direction law with time. A common component at fraction \(\alpha\) of the stated pressure floor gives the same estimate multiplied by \(\alpha\).

More generally, suppose emission is verified on \(E_t\subset W\). Let \(m_t=|W\setminus E_t|/A\). On the verified part define the normalized one-sided discrepancy
\[
 e_t=\frac1A\int_{E_t}\sup_{0\le b\le1}
 \left(\int b\,d\nu_t-p_*^{-1}\int b\,d\mathcal P_{y,t}\right)_+\,dA_y ,
\]
where the tests may be restricted to the outward cone at \(y\). Then the pressure-weighted cone bound in units of \(p_*\) is at least \(0.053-m_t-e_t\). A measured pressure floor \(p_*\) on the verified region and area-mean probability total variation at most \(e\) for its normalized directional laws suffice to bound this loss there by \(e\); use total variation \(\sup_B|\nu(B)-\mu(B)|\). If the departure-time average of \(m_t+e_t\) is at most 0.01, the surviving geometrical coefficient is **at least 0.043**. A small arbitrary emitting patch can entirely miss the cap of a one-sided beam. Average pressure without directional information, or a distribution tied to each patch's local tangent, supplies no common Cartesian component by itself.

## Actual incidences and operating duration

Take the measured pressure floor \(p_*=26500\) Pa on D/e with \(\gamma\ge1.8\). The N-409 lower bound from conserved kinetic energy and a later pressure rise uses the scalar kinetic moments and is independent of angular isotropy. Applying it at a material collar still requires its hypotheses on the actual feeding buffer, or direct measurements of the outgoing tail. On the selected cone \(k_v>0.53c\). N-410's first-flight argument at \(|E|\le10^8\) V/m, \(|B|\le5.2\) T and \(\|\nabla^2d\|\le100\ {\rm m^{-1}}\) carries these particles across up to 120 μm in 1 ps. Actual impact energy is at least 0.925 of departure kinetic energy, the offset area Jacobian exceeds 0.97, and unit-rate survival exceeds 0.999. The D parents remain above nuclear acceptance. Using the 0.043 coefficient gives, per unit **total material area**,
\[
 H_{\rm hit}\ge(0.97)(0.925)(0.999)\,3(0.53c)(26500)(0.043)\,T_{\rm send}.
\]
The actual incidence by 2 ps exceeds 0.48 J/m² for 1 ps of departures. For 2 μs of departures the material receives over **970000 J/m² by 4 μs**. Landing positions need not match the normal footpoints used in the geometric average. On an arbitrary toroidal material with an exact common fast-pressure component and the same flight hypotheses, the alternative condition \(A K_*\le10^{10}\) alone gives more than 0.005 J/m² by 4 μs. This separate condition uses the measured curvature-area product, not the small-shaping estimate.

The full-area average bounds the operating readout from below when the contract measures peak gross wall flux. The prefix allowance is \(0.0024\) J/m² at 4 μs. On the near-round branch the early energy also exceeds the **entire 900 J/m²** permitted even under a whole-gate space-time mean rule for \(T\le1.5\) s. On gates shorter than 4 μs the N-408 independent short-fuel account rejects absorbed breakeven for the same initially paid hot inventory and the specified whole-device overlap. Under both sets of inputs no duration qualifies for the native operating contract. This inference uses the measured early emission on each long gate being tested; changing the loading or ending a different pulse before it develops the requisite fast pressure requires its own input measurements. [Duration and whole-gate mean tests](shaped-wall-buffer-gain-duration.md)

For a thicker transition the same angular comparison applies if the actual high-momentum D/e cohort has \(p_*\ge3845\) Pa at \(r\ge1000m_Tc\), with the same discrepancy budget. N-410 allows up to 350 m, a stopped-path electric exposure of 200 V s/m, \(|B|\le5.2\) T and \(\|\nabla^2d\|\le10^{-4}\ {\rm m^{-1}}\). The factors are then 0.93 for area, 0.978 for retained kinetic energy, 0.999 for survival and \(k_v\ge0.999c\). The first 2 μs of departures supply over **269000 J/m² by 4 μs**. This last estimate uses the measured high-momentum cohort and the flight bounds on the counted directions. It does not extend the 120 μm estimate to 350 m for arbitrary spectra. [Bounded-field first-hit accounting](shaped-wall-bounded-electric-flight.md) · [Lean margins and native rejection](../../PlasmaLean/Design/ToroidalNormalCoverage.lean)
