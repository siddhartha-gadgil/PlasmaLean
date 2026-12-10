# Magnetic inventory and finite pulse size on the prescribed wall

| Field | Value |
| --- | --- |
| ID | N-262 |
| Kind | Necessary plant and pulse bounds for the finite N-220 wall |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 and N-229 for the exact wall and its radial envelope, N-222 for the fixed-period pressure-bearing branch, N-221 for the operating ledger |
| Dependency requirement | The compact-volume bound needs only the wall geometry. The magnetic bounds require the specified longitudinal field period on a stated round bore. The winding and finite-time tests specify their source and endpoint conditions separately. |
| Status | Analytic geometry, Maxwell and relativistic Lorentz arguments below. Lean checks the energy and current inequalities, curvature projection, first-flight estimate, numerical escape margins and thermal loss arithmetic. |
| Last updated | 10 December 2026 |

At a **10 m major-radius cap**, the whole original wall holds fewer than 4.5 million D–T pairs at the reference loading of \(5\times10^{19}\) pairs per cubic metre. Even burning them all releases **under 13 μJ** from the D–T mass defect. At the **four-metre reference minor scale**, a 5 T circulation-normalized guide stores **over 3.44 EJ** in an inscribed, current-free magnetic bore. These bounds apply at different physical scales. The first holds for arbitrary magnetic fields on the wall. The second is independent of hot-plasma volume, local field-strength variation and coil layout. [Wall and repeat certificate](shaped-wall-size-bound.md) · [Reference thermal operating model](shaped-wall-collisional-thermal-burn.md) · [Lean checks](../../PlasmaLean/Design/ShapedWallCoilScale.lean)

## A finite machine with a finite initial fuel charge

Let \(R=N\ell\) be the major radius in metres. At every admissible radial graph the N-229 envelope puts the entire wall inside the concentric round torus of minor radius \(kR/N\), where \(k=2.1536\) and \(N\ge1{,}013{,}916{,}310\). The enclosing tube has exactly \(2\pi^2 R(kR/N)^2\) cubic metres, by integrating the cylindrical Jacobian across a disk. Hence a chosen envelope \(R\le R_*\) gives \(V\le 2\pi^2 k^2 R_*^3/N^2\), already including all repeats. No lower bound on the actual cross section is required. [Outward wall-radius enclosure](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/wall_size_obstruction.py)

Let \(n_*\) bound the initial number density of either limiting reactant, \(F(T)\) count additional available nuclei of that same species up to time \(T\), and \(q\) bound mass-defect energy per event. Each physical D–T event consumes one nucleus of each species. Thus the cumulative gross fusion release satisfies

\[
E_{\rm DT}(T)\le q\left(n_*\,2\pi^2 k^2 R_*^3/N^2+F(T)\right).
\]

The count can use the smaller of the D and T inventories, with each species' own injection. At \(R_*=10\) m the minor envelope is below 21.25 nm and \(V<8.91\times10^{-14}\,\mathrm{m^3}\). With \(F=0,\ n_*=5\times10^{19}\,\mathrm{m^{-3}}\) and \(q=18\,\mathrm{MeV}\) the result is below 13 μJ for **any** duration. An integer particle inventory or an expected inventory obeys the corresponding count bound. Electromagnetic startup energy, pre-existing particle kinetic energy and energy delivered by fresh fuel have distinct ledger entries. This comparison even permits complete burn and perfect energy capture. The same formula accommodates a specified fueling throughput. A continuum equilibrium or confinement model at nanometre cross section is unnecessary for the exclusion. [Pulse and energy definitions](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

## First wall contacts for a thermal launch

A size cap also tests confinement directly. Assume that a particle follows the full relativistic Lorentz equations until its first physical boundary contact. Impose pointwise bounds on the actual fields in the occupied region up to the stated time, including any species-generated electric field or sheath. At each occupied birth position take a centered, isotropic Maxwell–Jüttner spectrum for each species under test with temperature energy \(\Theta_s\ge10\,\mathrm{keV}\). Density and temperature may vary across positions. The following are lower bounds on first contacts and on their total incident kinetic energy divided by the same species' initial kinetic energy.

| Major radius | Field caps | Species | First-contact time limit | Number fraction | Incident energy fraction |
| --- | --- | --- | --- | --- | --- |
| \(R\le10\,\mathrm m\) | \(5.2\,\mathrm T,\ 5\times10^7\,\mathrm{V/m}\) | D, T | 2.4 ps | \(>97\%\) each | \(>99\%\) each |
| \(R\le10\,\mathrm m\) | same | electrons | 34 fs | \(>97\%\) | \(>99\%\) |
| \(R\le100\,\mathrm{km}\) | \(5.2\,\mathrm T,\ 10^4\,\mathrm{V/m}\) | D, T | 4 ns | \(>51\%\) each | \(>52\%\) each |

These bounds include a 5 T operating cap and allow modest magnetic-field variation above it. The bounds hold for all shapes inside the N-229 tube envelope. They apply at every interior birth position, including the protected core, and require no whole-device toroidal transit. Fully absorbing material removes the identified particles. For deposited heat multiply the incident energy by a declared lower kinetic-energy retention fraction. Perfect specular reflection preserves the first-contact bound and can return all of the kinetic energy. A finite-rate collision or removal process with hazard bounded by \(\nu\) along these flights permits counting its collision-free fraction, at least \(\exp(-\nu T)\). Infinite-rate angular diffusion and a launch specified only by second moments require separate estimates. [Earlier local first-incidence model](../reasoning/2026-12-10-shaped-wall-equilibrium/incident-flight.md)

**Force and curvature bounds.** Write \(v=v(p)=p/(m\gamma)\), \(w=|v(0)|>0\), \(Q=|q|\), and choose a trial path length \(L\) and time \(\tau=L/w\). For \(|E|\le E_*, |B|\le B_*\) set

\[
e_*=\frac{QE_*L}{mw^2},\qquad b_*=\frac{QB_*L}{mw}.
\]

The derivative of \(p\mapsto v\) has eigenvalues \(1/(m\gamma^3)\) parallel to \(p\) and \(1/(m\gamma)\) transversely. Magnetic force does zero work, so \(d|v|/dt\le QE_*/m\) almost everywhere, including the speed bound continued from zero. Thus path length through time \(\tau\) is at most \(L(1+e_*/2)\), and acceleration on this interval is bounded by \((Q/m)(E_*+B_*w(1+e_*))\). For a fixed unit vector \(u\), Taylor's bound along an unimpeded flight gives

\[
u\cdot(X(\tau)-X(0))\ge L\left[\frac{u\cdot v(0)}w
       -\frac{e_*+b_*(1+e_*)}{2}\right].
\]

Choose \(u\) in the plane spanned by the initial horizontal radial unit vector and the fixed vertical direction, along the projection of \(v(0)\) onto this plane. Let \(a_*=2.1536R/N\) be the outer tube radius. At both endpoints in the tube, the displacement of the meridian coordinates \((\rho,z)\) has norm at most \(2a_*\). To translate this to initial Cartesian coordinates, write the horizontal displacement in the initial radial and azimuthal directions as \((h,k)\) and let \(P=\rho(0)+h\). Then \(\rho(\tau)^2=P^2+k^2\). For \(P>0\),

\[
0\le\rho(\tau)-P=\frac{k^2}{\rho(\tau)+P}\le\frac{k^2}{2P}.
\]

In the two rows \(L/R\le6\times10^{-8}\) and \(e_*\le0.016\). Thus \(P\ge R-a_*-1.008L>0.99R\) and \(|k|\le1.008L\). The curvature correction is below \(10^{-6}L\). Any flight remaining inside the tube therefore has \(u\cdot(X(\tau)-X(0))\le2a_*+10^{-6}L\). A strict contradiction proves a first physical contact by \(\tau\), even on a corrugated wall whose detailed normal remains unknown.

**Dimensional inputs.** At \(K(0)\ge1\,\mathrm{keV}\) all three species satisfy \(mw^2>1.99\,\mathrm{keV}\). Indeed \(w\) increases with kinetic energy, and at the 1 keV threshold \(mw^2/K=(2+x)/(1+x)^2\), \(x=K/(mc^2)<1/510\). Hence \(w>2.5\times10^5\,\mathrm{m/s}\) for either fuel and \(w>1.8\times10^7\,\mathrm{m/s}\) for electrons. For \(R\le10\) m take \(L=6\times10^{-8}R\le0.6\,\mathrm{\mu m}\). The charge is one elementary charge per particle in magnitude. Using \(m_e>9.10\times10^{-31}\) kg and \(m_D,m_T>3.34\times10^{-27}\) kg gives \(e_*<0.016,\ b_*<0.031,\ 2a_*<0.071L\). A transverse speed fraction of 0.1 meets the strict escape inequality. Electric work before contact is bounded in magnitude by \(QE_*L(1+e_*/2)<0.031\) keV. For \(R\le100\) km take \(L=10^{-8}R\le1\) mm. The stronger ion momentum denominator \(mw\ge\sqrt{(3.34\times10^{-27}\,\mathrm{kg})(1.99\,\mathrm{keV})}\), converting keV to joules, gives \(b_*<0.81\). Here \(e_*<0.0051,\ 2a_*<0.425L\), and a transverse fraction of 0.85 suffices. The corresponding work is below 0.011 keV. In an electrostatic model the energy-work debit may also be bounded by charge times the potential oscillation along the flight. The directional impulse estimate needs the stated *field* or a separate integrated-force bound. [CODATA fuel masses and elementary charge](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48) · [CODATA electron mass](https://physics.nist.gov/cgi-bin/cuu/Value?me)

**From directions to physical loss.** For an isotropic momentum direction the fraction with transverse speed at least \(cw\) is \(\sqrt{1-c^2}\), since the cosine to the initial toroidal direction is uniform on \([-1,1]\). This exceeds 0.994 at \(c=0.1\) and 0.526 at \(c=0.85\). It is independent of \(K\). In each isotropic Jüttner law the energy density in \(y=K/\Theta\) is proportional to \(\sqrt y e^{-y}(1+K/(mc^2))\sqrt{1+K/(2mc^2)}\). The extra factor is at least one everywhere and less than 1.003 for \(K\le1\) keV. Integrating to \(1\,\mathrm{keV}/\Theta\le0.1\) therefore puts less than \(1.003\times4(0.1)^{3/2}/(3\sqrt\pi)<0.024\) of the number below threshold. Its normalized energy is at most 0.024 keV per initially loaded particle. Momentum integration by parts gives \(\mathbb E[p\cdot v]=3\Theta\), and \(p\cdot v=K(1+\gamma^{-1})\le2K\), so the initial energy \(W=\mathbb E K\) is at least 15 keV. If \(f\) is the selected angular fraction, the contact fraction is at least \(f(1-0.024)\), and the incident energy per initial particle is at least \(f(W-0.024)\) keV minus the corresponding work debit (with \(W\) in keV). These yield the table uniformly in the allowed spectra. A shorter pulse sees only encounters that have happened by its endpoint. [Jüttner moment identities](shaped-wall-collisional-thermal-burn.md) · [Projection, first-flight and fraction theorems](../../PlasmaLean/Design/ShapedWallCoilScale.lean)

## Magnetic energy on the protected bore

Consider the concentric circular bore \((\rho-R)^2+z^2<a^2\), \(0<a<R\), with \(\rho\) the cylindrical radius about the laboratory axis. On each longitude at meridional coordinates \(x=\rho-R,z\), suppose

\[
\int_0^{2\pi}B_\phi(R+x,z,\phi)(R+x)\,d\phi=\Gamma,\qquad
B_0=\Gamma/(2\pi R).
\]

Any curl-free field on the bore with this circulation satisfies the hypothesis by Stokes, including a shaped harmonic Neumann field. N-220's normalized potential \(s+\text{periodic correction}\) has this period after dimensionalization. N-222's fixed-longitudinal-period branch uses the same prescription in its current-free core. A branch fixing a cut flux instead uses its actual measured \(\Gamma\). A uniform local magnitude of 5 T by itself gives no nonzero period. The bore inclusion is a separate condition. At \(\ell=4\,\mathrm m\), \(a=2.08\,\mathrm m\) is available sufficiently far down the weak-shaping sequence for the original wall, the N-222 core with limiting normalized radius \(3/4\), and the separately specified outer marked core with limiting radius \(A_2>0.5216\). Existence thresholds for the perturbed pressure and winding surfaces have their original status. [N-220 wall embedding](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [N-222 periods and core radius](../reasoning/2026-12-10-shaped-wall-equilibrium/ift-check.md) · [Marked-core inclusion](../reasoning/2026-12-10-shaped-wall-equilibrium/liner-and-inventory-scaling.md)

On a longitude, Cauchy–Schwarz bounds \(\int |B|^2(R+x)\,d\phi\) below by \(\Gamma^2/[2\pi(R+x)]\). Paired disk points \(x,-x\) satisfy \((R+x)^{-1}+(R-x)^{-1}\ge2/R\). Integrating gives

\[
U_B\ge\frac{\Gamma^2}{4\pi\mu_0}\int_{x^2+z^2<a^2}\frac{dx\,dz}{R+x}
   \ge \frac{\Gamma^2a^2}{4\mu_0 R}
   =\frac{\pi^2Ra^2 B_0^2}{\mu_0}.
\]

The first bound is sharp on the round bore, attained by \(B=B_0R\,e_\phi/\rho\). If all circular periods have the same sign and magnitude at least \(\Gamma_*\), one may substitute \(\Gamma_*\). At \(R\ge4{,}055{,}665{,}240\,\mathrm m,\ a=2.08\,\mathrm m,\ B_0=5\,\mathrm T,\ \mu_0<1.25664\times10^{-6}\,\mathrm{H/m}\), this is over 3.44 EJ. As a named scale comparison, ITER's published design figure for its full toroidal-field magnet system is 41 GJ, over 83 million times smaller. The bore inventory alone applies to every instant with the required field. It bounds electric power only with an additional charging or energy-recovery condition. For example, starting with zero stored field, charging to this state within 100 s requires more than 34.4 PW of mean net energy transfer into the magnetic field from all sources. A persistent magnet can carry its stored energy across many cycles. [ITER magnet design](https://www.iter.org/machine/magnets) · [Earlier unrecovered-energy ledger](shaped-wall-drive-and-edge.md)

## Static ampere-turns and conductor length

For a whole-space magnetostatic realization with closed steady windings, let \(m_j\) be each conductor centreline's signed linking number with the central circle and \(I_j\) its current in amperes. Orient the sign by Ampère's law. Then \(\sum_j m_jI_j=\Gamma/\mu_0\) if those windings supply the whole linked current. Include passive, plasma or magnetization currents when present. The N-222 sheet with equal longitudinal periods contributes zero *net poloidal* ampere-turns by the circulation jump. Its toroidal sheet current has a different pairing. A prescribed boundary period with unspecified sources alone imposes an aggregate linked-current requirement. [Complementary sheet periods](../reasoning/2026-12-10-shaped-wall-equilibrium/original-wall-winding.md)

For a wire staying outside the bore put \(d=\sqrt{(\rho-R)^2+z^2}\), \(\theta=\arg((\rho-R)+iz)\). Its degree in \(\theta\) has magnitude \(|m_j|\). One direct verification counts signed crossings of the spanning disk \(z=0,\rho<R\), the inverse image of the negative real ray. General loops follow by approximation. The map \((x_{\rm lab},y_{\rm lab},z)\mapsto(\rho-R,z)\) is 1-Lipschitz even on the laboratory axis, so along any rectifiable wire at \(d\ge a\) the lifted angle varies at rate at most \(1/a\) per unit length almost everywhere. Consequently

\[
\sum_j L_j |I_j|\ \ge\ 2\pi a\sum_j|m_jI_j|
\ \ge\ 2\pi a|\Gamma|/\mu_0 .
\]

At the four-metre normalization this requires over \(1.01\times10^{17}\) linked ampere-turns and over \(1.32\times10^{18}\,\mathrm{A\,m}\) of current times conductor length. In a cable model with nonoverlapping winding packs, transfer those figures to material volume only if \(V_j\ge L_j|I_j|/J_{\rm eng}\). At an illustrative engineering cap \(J_{\rm eng}=10^8\,\mathrm{A/m^2}\) the total surpasses \(1.32\times10^{10}\,\mathrm{m^3}\). Multiple windings of one cable count via linking multiplicity. When another source supplies signed current \(I_{\rm other}\), the winding bound uses \(|\Gamma/\mu_0-I_{\rm other}|\). No individual cable rating or universal stress limit follows from circulation alone. [Earlier pressure-related change in drive](shaped-wall-warped-pressure-jet.md)

## Finite pulses and displacement current

For a weak whole-space Maxwell solution, a finite magnetic circulation can be carried in part by displacement current. A compact test yields a quantitative alternative without imposing a pointwise electric-field trace. Suppose the bore period is \(\Gamma>0\) for almost all times in \([0,T]\), or has time average at least \(\Gamma\), common to almost every circular longitude. Use the inboard meridional wedge \(S=\{3\pi/4<\theta<5\pi/4\}\), \(\chi(d)=\min((d/a)^2,1)\), and the Euclidean vector dual to the one-form \(Y=-\mathbf1_S\chi(d)\,d\theta\). Its support is compact because \(d\le\sqrt2R\) in the wedge. It satisfies

\[
\|Y\|_\infty\le1/a,\quad
\|Y\|_2^2\le\pi^2R\left(\tfrac14+\log(\sqrt2R/a)\right)=M^2,\quad
\int B\cdot\operatorname{curl}Y\,dV=(\pi/2)\Gamma
\]

at each time with the specified period. Indeed the curl has only an \(e_\phi\) component, equal to \(\mathbf1_S\chi'(d)/d\). The angular jump is normal to the level surface and contributes zero distributional curl. At \(d=0\) the primitive factor is quadratic. Near the laboratory axis the form is locally the differential of a Lipschitz, single-valued angular primitive because \(\chi=1\) there. For the squared norm use \(\rho\le R\) and integrate \(\int_0^{\sqrt2R}\chi(u)^2\,du/u=\tfrac14+\log(\sqrt2R/a)\). The curl integral follows from the exact volume form \(\rho d\,dd\,d\theta\,d\phi\) and \(\int_0^a\chi'(u)\,du=1\).

Assume a volume current \(J\in L^1([0,T]\times\mathbb R^3)\), finite endpoint electric energies \(U_E(t)=\epsilon_0\|E(t)\|_2^2/2\), and the integrated Maxwell–Ampère identity with \(B\in L^1_tL^2_x\). Compact smooth mollifications of \(Y\) converge in \(L^2\) along with their curls and remain uniformly bounded; dominated convergence applies to the \(L^1\) current. Testing gives

\[
\frac1T\int_0^T\!\!\int |J|\,dV\,dt
\ \ge\ a\!\left[\frac{\pi\Gamma}{2\mu_0}-
\frac{M\sqrt{2\epsilon_0}}{T}\big(\sqrt{U_E(0)}+\sqrt{U_E(T)}\big)\right].
\]

This is a bound on all volume currents. For fixed fields and negligible endpoint change it is one quarter of the static exterior-winding current-length bound. The static result also covers ideal filament and sheet models under their separate source assumptions. A counterexample explains the endpoint term. For \(a+cT<R\), launch free Maxwell evolution with \(E=0\) and an axisymmetric, compactly supported smooth \(B=\zeta(\rho,z)B_0 R\,e_\phi/\rho\), taking \(\zeta=1\) on a neighbourhood of the bore enlarged by \(cT\) and zero near the axis. The launch is divergence free. Finite propagation gives the exact static toroidal field in the bore throughout the interval with zero material current everywhere. Its exterior field evolves. This tests the period hypothesis on a round bore and leaves construction of the full shaped harmonic trace as a separate condition.

[A grounded electrostatic sheath](shaped-wall-electrostatic-sheath.md) and [a full Maxwell energy bound](shaped-wall-maxwell-first-contact.md) permit first-contact tests with self-generated fields. [The finite inventory and reflecting comparator](shaped-wall-compact-fuel-gain.md) translate contact into two different burn outcomes.
