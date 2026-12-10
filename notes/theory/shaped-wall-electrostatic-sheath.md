# A grounded sheath cannot save the compact thermal launch

| Field | Value |
| --- | --- |
| ID | N-265 |
| Kind | Self-consistent, finite-time Vlasov–Poisson field and first-wall-contact bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 for the exact wall packet, N-229 for its repeat law, N-256 for the Jüttner normalization, N-262 for full relativistic first flights |
| Dependency requirement | Grounded Dirichlet electrostatics, collisionless transport with absorbing or specular nonemitting wall, a bounded initial phase density of the stated form, and an almost-everywhere characteristic representation. The contact estimates also use a magnetic cap of 5.2 T. |
| Status | The Poisson and kinetic proofs below are analytic. Lean checks the radial barrier, explicit packet bounds, supporting-ball criterion, cumulative electric-field comparison and numerical scales. |
| Last updated | 10 December 2026 |

With a grounded conducting wall, **the plasma's own electrostatic field stays below 0.40 MV/m and its potential magnitude below 0.30 mV through 2.4 ps** on the compact devices specified below. The launch may separate its charges during this time. Only initial density and temperature bounds enter. With magnetic strength at most 5.2 T, **over 97% of each of D, T and electrons strike the wall**, carrying over 99% of each species' initial kinetic energy. The deadlines are 2.4 ps for fuel and 34 fs for electrons. Absorption removes that population; specular reflection returns it to the vessel. [First-contact theorem and energy conventions](shaped-wall-coil-scale.md) · [Lean comparison and packet bounds](../../PlasmaLean/Design/CompactElectrostaticSheath.lean)

Here the major radius is \(R=N\ell\), with physical reference minor length \(\ell\). The result applies when the verified cell has vertical half-width at most \(5\ell/4\), exterior tangent-ball radius at least \(\ell/2\), and \(\ell\le10^{-8}\) m. All three conditions hold for **every original wall with \(0<\epsilon\le2^{-41}\) and \(R\le350\) km**, including human-sized major radii. The same estimate applies at larger \(R\) whenever the stated geometry and minor-length bounds hold. This is an upper bound on confinement within the classical transport model. Its use on nanometre-scale plasma cross sections requires the model to represent the intended physical regime.

## The actual wall admits a uniform exterior ball

In units of \(\ell\) use cylindrical coordinates \((\rho,\phi,z)\), \(d=\sqrt{(\rho-N)^2+z^2}\), \(\theta=\arg((\rho-N)+iz)\), \(s=N\phi\). The N-220 surface is \(g=d-1-w(\theta,s)=0\), \(w=\epsilon h+\epsilon^2k\). Its published interval sums satisfy \(\sum|h_{jn}|<663224983\) and \(\sum|k_{jn}|<152920470055880297903\), with \(|j|\le4,\ |n|\le52\). At the chosen amplitudes \(D=\sum|w_{jn}|<0.00034\) and \(N=\lceil2^{-37}\epsilon^{-2}\rceil\ge2^{45}\). The slab half-width is below \(1.00034\). [Packet, coefficients and Euclidean embedding](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Fourier support replay](../reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py)

Take any chord between two wall points of distance below one. Each point of the segment is within half a chord length of a wall endpoint. Since \(d\) is distance to the reference circle, \(0.49<d<1.51\) on the segment. In the meridional plane the Hessian of \(d\) is positive semidefinite; in the azimuthal direction its extra eigenvalue is \(\cos\theta/\rho\). Hence \(D^2d\ge-0.001\,\mathrm{Id}\). Along the chord,

\[
|\nabla\theta|<2.1,\quad \|D^2\theta\|<4.3,\quad
|\nabla s|<1.01,\quad \|D^2s\|<0.01 .
\]

Indeed \(|\nabla\theta|=1/d\), the planar Hessian has norm \(1/d^2\), and its extra azimuthal entry has magnitude at most \(1/(d\rho)\). For \(s=N\phi\) the corresponding norms are \(N/\rho\) and \(N/\rho^2\). Phases may be lifted locally across any choice of angular cut. Twice differentiating each cosine bounds \(\|D^2w\|\) by \(D[(4\cdot2.1+52\cdot1.01)^2+4\cdot4.3+52\cdot0.01]\). Consequently \(D^2g\ge-1.3\,\mathrm{Id}\), and \(|\nabla g|\ge1\) because its radial derivative is one. Taylor's inequality at a wall point \(y\), with outer normal \(n\) and chord \(h\) to another wall point, yields \(n\cdot h\le0.65|h|^2\) whenever \(n\cdot h\ge0\) and \(|h|<1\). For \(|h|\ge1\), \(n\cdot h\le|h|^2\) directly. These inequalities put the entire wall outside the open ball centred at \(y+n/2\) with radius \(1/2\). That ball meets the local exterior and is connected, so it lies outside the vessel. Restoring \(\ell\) gives the required tangent ball at every material point. Also \(350000/2^{45}<10^{-8}\) m. The geometric certificate uses the actual wall without invoking a perturbed-equilibrium existence threshold.

## A global electric-field estimate for the grounded domain

In a bounded smooth domain \(\Omega\subset\{|z|<a\}\) let \(-\Delta u=f\), \(u=0\) on the whole boundary, and \(F=\|f\|_\infty\). Assume each boundary point has an exterior tangent ball of radius \(r>0\). The maximum principle applied to \(F(a^2-z^2)/2\pm u\) gives \(U=\|u\|_\infty\le Fa^2/2\). Around a tangent-ball centre, on \(r\le s\le2r\) take

\[
W(s)=(2U+Fr^2)(1-r/s)+F(r^2-s^2)/6 .
\]

Here \(-W''-2W'/s=F,\ W(r)=0,\ W(2r)=U\). The radial barrier is nonnegative by comparison on the annulus. Comparison on its intersection with \(\Omega\) then bounds \(|u|\le W\). Its inner tangent line bounds \(W(s)\le(2U/r+2Fr/3)(s-r)\), as follows by subtracting \(W\) from the line to obtain \((2U+Fr^2)(s-r)^2/(rs)+F(s-r)^2/6\). At a point whose distance to the boundary is \(\delta\le r\), use any nearest boundary point and its tangent ball, so \(s-r\le\delta\). At \(\delta>r\) use \(|u|\le U\). Thus \(|u(x)|\le H\,\operatorname{dist}(x,\partial\Omega)\) for \(H=2U/r+2Fr/3\).

On a ball of radius \(h<\delta\) centred at \(x\), the derivative of the harmonic boundary extension at the centre in any unit direction is bounded by \(3\sup_{\partial B_h}|u|/(2h)\). The factor \(1/2\) is the spherical average of the absolute directional cosine. For the source term the gradient of the Dirichlet Green function at the centre is \((y/|y|^3-y/h^3)/(4\pi)\) in centred coordinates. Integrating its absolute component gives \(\tfrac12\int_0^h(1-v^3/h^3)\,dv=3h/8\). On the ball boundary \(|u|\le H(\delta+h)\). Letting \(h\uparrow\delta\), and using \(\delta\le a\) from the slab, proves the global estimate

\[
\boxed{\ \|\nabla u\|_\infty\le
 \left[3(a^2/r+2r/3)+3a/8\right]F\ } .
\]

These comparisons apply to bounded charge via the usual Dirichlet weak maximum principle and the interior Green representation. At \(a\le5\ell/4,\ r=\ell/2\), the bracket is below \(11\ell\). With charge density \(\rho_q\) in SI units and vacuum permittivity \(\epsilon_0\), take \(f=\rho_q/\epsilon_0\). Induced charge on the grounded metal is included through its Dirichlet condition. [Green function and Poisson kernel in a ball, Theorem 2.1](https://ocw.mit.edu/courses/18-152-introduction-to-partial-differential-equations-fall-2011/419f485442c5fb28d976ffa48ab91e3f_MIT18_152F11_lec_09.pdf)

## Closing the charge bound during transport

Use the collisionless relativistic equation with \(\dot x=v(p)\), \(\dot p=q_s(E+v\times B)\) and \(E=-\nabla u\). Let \(F_E(t)=\|E(t)\|_\infty\), \(A(t)=\int_0^tF_E(s)\,ds\). The magnetic field can vary in time and space in this kinetic model. Assume a solution represented by characteristics until absorption or through specular reflections, with no incoming particles at an absorbing boundary. These two homogeneous wall laws preserve a transported upper phase-density envelope. A no-injection mixed wall with nonamplifying specular reflectivity also preserves it. We use \(F_E\) locally integrable and the field equation at almost every time.

Suppose the initial number densities satisfy \(n_D,n_T\le5\times10^{19}\,\mathrm{m^{-3}}\) each and \(n_e\le10^{20}\,\mathrm{m^{-3}}\), with an isotropic, zero-drift normalized Jüttner momentum law \(M_{s,\Theta(x)}\) at \(10\le\Theta(x)\le15\) keV. The field estimate also holds for data bounded above by these phase densities. With kinetic energy \(K_s(p)\), write \(M_{s,\Theta}=Z_s(\Theta)^{-1}\exp(-K_s/\Theta)\). Monotonicity of \(Z_s\) and the Jüttner/Gaussian partition ratio from N-256 give for every species

\[
\frac{Z_s(15)}{Z_s(10)}
\le (15/10)^{3/2}\big(1+15\beta/8+15\beta^2/16\big)<1.95,\qquad
\beta=15/(m_sc^2)\le15/510
\]

with rest energy in keV. Hence \(M_{s,\Theta(x)}\le1.95\,M_{s,15}\). Along transport \(|\dot K_s|=|q_s E\cdot v|\le ecF_E\), with kinetic energy conserved on a specular impact. Whether a backward characteristic starts at the initial data or at zero incoming boundary data, it follows that

\[
f_s(t,x,p)\le1.95\,n_{s,*}\,M_{s,15}(p)\exp(bA(t)),
\qquad b=c/(15000\,\mathrm V)<20000\,\mathrm{m/(V\,s)} .
\]

The positive and negative number densities are separately bounded by \(1.95\,n_*e^{bA}\), \(n_*=10^{20}\,\mathrm{m^{-3}}\). Their signed difference therefore has absolute value at most this same quantity, with no requirement that the populations stay locally neutral. The Dirichlet bound closes to \(A'=F_E\le K_*e^{bA}\) with \(K_*=11\ell(1.95)e n_*/\epsilon_0<390000\) V/m. As \(A(0)=0\), differentiating \(e^{-bA}\) and integrating gives

\[
1-bK_*t\le e^{-bA(t)},\qquad F_E(t)\le\frac{K_*}{1-bK_*t}
\quad (bK_*t<1).
\]

Through \(2.4\times10^{-12}\) s the denominator exceeds 0.981. Thus \(F_E<4\times10^5\) V/m. Substitution of \(e^{bA}\le1/0.981\) into the slab potential estimate gives \(\|u\|_\infty<3\times10^{-4}\) V using \(\epsilon_0>8.85\times10^{-12}\,\mathrm{F/m}\). These are estimates on the self-generated field without a separately imposed spatial charge or field cap at positive times. Fixed initial temperature for each species improves the common factor 1.95 to one. [Partition function calculation](shaped-wall-collisional-thermal-burn.md) · [CODATA fundamental constants](https://physics.nist.gov/cuu/pdf/all.pdf)

For the contact test choose \(L=60\ell\le0.6\,\mathrm{\mu m}\). The N-262 proof uses \(L/R<6\times10^{-8}\), \(2a/L<0.071\), the stated path-length cap, and magnetic strength at most 5.2 T. Here \(L/R=60/N\), \(2a/L\le1/24\), and the derived field ceiling is below the 50 MV/m permitted in that proof. At \(K(0)\ge1\) keV the slowest selected ion traverses the test path length within 2.4 ps. These small geometry and force ratios give the advertised first contacts from every occupied birth position. The strong time-dependent field estimate is only needed until those first contacts.

## Where the implication ends

* A homogeneous, exactly neutral mixture of isotropic Jüttner species gives an explicit specular solution for any static guide, with \(u=0\). It realizes the contact bound. For a fully absorbing wall the loss statement is an a priori bound for every characteristic solution with the stated launch. Global existence with multispecies relativistic streaming, external magnetization and absorption on this nonconvex shaped domain is a separate issue. In particular, the classical absorbing-domain theorem of Hwang assumes convexity; Fernández-Real's general-domain Lagrangian theorem concerns a different specular Vlasov–Poisson law. [Hwang, SIAM J. Math. Anal.](https://doi.org/10.1137/S0036141003422278) · [Fernández-Real, Theorems 2.7–2.8](https://arxiv.org/abs/1712.01138)
* Total charge or potential oscillation alone can miss large electric forces. Place charge \(Q_h\) in a smooth small ball of radius \(h\) and equal opposite charge outside the ball within a grounded vessel. Gauss's law forces \(\sup|E|\ge |Q_h|/(4\pi\epsilon_0h^2)\). Even \(Q_h\propto h\) gives an unbounded local field with vanishing absolute separated charge. Geometry also matters. In a reentrant \(3\pi/2\) wedge the cutoff Dirichlet function \(\chi(r)\eta(z)r^{2/3}\sin(2\theta/3)\) has bounded Laplacian and unbounded gradient near the edge. It violates the exterior-ball hypothesis.
* Grounding fixes a constant potential on the single material wall. Additional biased electrodes or prescribed internal sheet charges change the Poisson problem. In full Maxwell evolution a source-free transverse electric mode can have large amplitude with zero charge and zero tangential boundary trace. The derived cap concerns the electrostatic field. Time-dependent inductive fields, particle injection, collisions that change the envelope, and field emission require their own bounds.
