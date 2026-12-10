# Specular characteristics carrying hot-core and cold-wall pressures

| Field | Value |
|---|---|
| ID | N-362 |
| Kind | Global finite-time transport on the original N-220 wall in its prescribed harmonic field |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 harmonic guide in a shaped toroidal tube, N-265 wall graph, N-350 D/T/e spectra, N-356 aperture requirement |
| Produces | For each fixed finite time \(T\) and minor length \(\ell\ge1\) mm, sufficiently weak members of the original family support a collisionless characteristic distribution with the cold-wall incidence and temperature margins and the hot-core density, pressure-temperature and stored energy margins throughout the gate. A reflection sum bounds radial excursions when particles repeatedly strike the shaped wall. |
| Requires | Static prescribed \(E=0,\ B=H\), normalized to the 5 T round limit, stationary specular material, measured finite-support spectra and almost-everywhere kinetic traces. |
| Status | Analytic prescribed-field construction. The small-amplitude threshold depends on \(T,\ell\) and the chosen spectra. Exact scalar force balance during the pulse, sourcing Maxwell's equations with the particles, collisions, gain and stability remain separate. |
| Lean evidence | PlasmaLean.Design.CharacteristicAperture checks the corrected radial derivative and reflection impulse, total incidence, accumulated excursions, rigidity transfer, vanishing infinite-hit measure from the flux-count premise, core/wall separation and moment transfer. |
| Last updated | 11 December 2026 |

Wall curvature alone does not prevent narrowly directed charged particles from carrying the N-350 wall pressure for a chosen finite time. In the actual N-220 harmonic field, a source-free relativistic distribution transported by specular magnetic characteristics retains cold D/T/e pressure temperatures and gross incidence below \(600\,{\rm W/m^2}\), while preserving the hot readouts in \(r\le0.60\ell\). Here \(r\) is distance to the major circle. The estimate works at fixed minor radius even for \(cT\gg\ell\). Its small parameter is the shaping amplitude, with the number of toroidal cells increasing as in the original construction. [Original geometry and Neumann field](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [N-350 reservoirs](shaped-wall-gyrotropic-isobaric-slab.md) · [Required wall concentration](shaped-wall-angular-budget.md)

## A collision-by-collision bound on actual trajectories

Use cylindrical coordinates \((\rho,\phi,z)\) about the central axis, major radius \(R=N\ell\), and put
\[
 s=(\rho-R,z),\quad r=|s|,\quad X=(\rho-R)e_\rho+ze_z .
\]
Write \(d_*=\sup_{\bar\Omega}r\), \(a=\inf_{\partial\Omega}X\cdot n\), \(\eta_\theta=\sup_{\partial\Omega}|n\cdot e_\theta|\) with \(e_\theta\) the unit meridional angular direction, and \(\eta_\phi=\sup_{\partial\Omega}|n\cdot e_\phi|\). For sufficiently weak actual N-220 walls \(d_*<1.001\ell\), \(a>0.99\ell\), \(\eta_\theta,\eta_\phi\to0\) and \(R/\ell\to\infty\). Indeed \(X=r e_r\), and for the normal graph \(r=\ell w(\theta,\sigma)\) the meridional and toroidal slopes vanish uniformly with \(\epsilon\). The actual field converges to \(B_0e_\phi\), \(B_0=5\) T, uniformly in the cell, with \(b=H/|H|\) and \(\|\nabla b\|_\infty\to0\) at fixed \(\ell\). Apply the one-cell elliptic estimate for the smooth Neumann correction up to the smooth boundary, including a first field derivative. Differentiating the moving cylindrical frame contributes \(O(1/R)\). Alternatively the derivative-free pitch bound below requires only uniform field convergence. [Wall, elliptic control and scale](shaped-wall-gyrotropic-wall-compatibility.md) · [Physical graph estimates](shaped-wall-kinetic-wall-impulse.md)

Along one species' orbit \(P=|\mathbf p|>0,\ V=|v|\) are constant, \(\omega=\mathbf p/P\), and \(\dot x=V\omega,\ \dot\omega=q(\omega\times H)/(\gamma m)\). Thus \(|\dot\omega|\le\Omega=|q|\|H\|_\infty/m\). At an incident transverse hit, \(j=\omega^-\cdot n>0\) and \(\omega^+=\omega^--2jn\). Each such hit reduces \(\omega\cdot X\) by \(2j(X\cdot n)\). The differential of \(X\) has principal entries \(1,(\rho-R)/\rho,1\) in cylindrical directions, hence operator norm at most one when \(R>2d_*\). Between hits \(|(\omega\cdot X)'|\le c+d_*\Omega\). Summing the jumps and using \(|\omega\cdot X|\le d_*\) at both ends proves
\[
 \sum_{\rm hits}j\ \le S_T=\frac{2d_*+(c+d_*\Omega)T}{2a}.                 \tag{1}
\]
No positive lower bound on an individual angle or flight time is needed.

Pitch \(\mu=\omega\cdot b(x)\) has \(\dot\mu=V\langle(\omega\cdot\nabla)b,\omega\rangle\) because the magnetic force is perpendicular to \(b\). Specular reflection preserves \(\mu\) exactly because \(b\cdot n=0\). Hence \(|\mu(t)-\mu(0)|\le cT\|\nabla b\|_\infty\). There is also a field-derivative-free estimate. The axial Killing vector \(k=(\rho/R)e_\phi\) has skew spatial derivative. Let \(\alpha=\|b-e_\phi\|_\infty\). Between hits \(|(\omega\cdot k)'|\le(1+d_*/R)\Omega\alpha\); at a hit \(|\Delta(\omega\cdot k)|\le2(1+d_*/R)\eta_\phi j\). Since \(|k-b|\le d_*/R+\alpha\), a second bound for the same pitch change is
\[
  2(d_*/R+\alpha)+(1+d_*/R)(\Omega\alpha T+2\eta_\phi S_T).
\]
Both go to zero for fixed \(T,\ell\). Denote either error bound by \(\Delta_\mu\).

### Meridional canonical angular momentum

Write \(p_m=(p_\rho,p_z)\). In a straight round cylinder with constant axial field the combination
\[
 I_s=\frac{|s|^2}{2}-\frac{\det(s,p_m)}{qB_0}                            \tag{2}
\]
is conserved during free flight and all specular collisions. On the actual torus its error is controlled by observables of the prescribed field and wall. In fact, with \(J(u,w)=(-w,u)\), projection of the Lorentz equation on the moving meridional frame gives
\[
 \dot p_m=qB_0 J\dot s+e,\qquad
 |e|\le |q|c\|H-B_0 e_\phi\|_\infty+\frac{Pc}{R-d_*}=E_* .
\]
The bend term is \(\dot\phi\,p_\phi\) in \(\dot p_\rho\). Since \(\dot s\) is proportional to \(p_m\), differentiating (2) gives \(\dot I_s=-\det(s,e)/(qB_0)\). At an impact \(\Delta I_s=2Pj\,\det(s,n_m)/(q B_0)\), where \(n_m=(n_\rho,n_z)\) and \(|\det(s,n_m)|=r|n\cdot e_\theta|\). Consequently for every regular reflected history of duration at most \(T\),
\[
 \frac{|I_s(t)-I_s(0)|}{\ell^2}
 \le\frac{d_*}{|q|B_0\ell^2}
       \left[T E_*+2P\eta_\theta S_T\right].                              \tag{3}
\]
For bounded \(P\) the right side converges uniformly to zero at fixed \(T,\ell\). This is a signed particle invariant through many collisions; a bound on the instantaneous aggregate normal stress supplies no corresponding control on radial transport.

## The characteristic flow and its traces

Use each species' full mechanical phase measure \(dx\,d^3\mathbf p\) restricted to a finite energy interval. The magnetic vector field has zero phase divergence: the momentum derivative of the radial multiple of \(\mathbf p\times H\) has zero trace. The smooth flow in the interior therefore preserves phase volume. The regular wall flow box has Jacobian \(|v\cdot n|\,dt\,dA\,d^3\mathbf p\), obtained by inserting \(\dot x=v\) into the Euclidean volume form. Normal reflection preserves the absolute Jacobian and the flux factor. The incoming and outgoing charts at every finite string of transverse impacts are glued using this rule.

For a smooth bounded domain these charts suffice almost everywhere on any fixed energy band and finite time interval. A tangential hit after any finite list of transverse hits has zero initial phase measure. The tangency data \((y,\mathbf p)\) have dimension \(2+2\), and adding the hit time gives at most five dimensions in six-dimensional phase space. Before earlier transverse hits, propagate in smooth local charts; a countable chart cover suffices. The trajectory \(\mathbf p=0\) is stationary and has zero Lebesgue momentum measure. For a possible accumulation of transverse impacts, map the \(k\)-th hit of each initial point to its time, wall point and outgoing momentum. Images for different \(k\) in the common boundary-time space are disjoint: on a finite regular history reversing the impact and the smooth flight uniquely recovers the initial point and all preceding collisions. The Jacobian calculation therefore bounds the integral of the number of transverse hits before \(T\), up to the first singularity, by
\[
 T\int_{\partial\Omega}\int_{\rm band}(v\cdot n)_+\,d^3\mathbf p\,dA<\infty .
\]
The set of initial points with infinitely many such hits in finite time has zero phase measure. Backward time uses the inverse characteristic flow with the same static field. The identical flow-box argument from a short inward-transverse segment excludes exceptional histories for wall-time flux almost everywhere: a positive flux set of such wall events would sweep a positive phase-time volume of exceptional interior states before the adjacent collision-free segment ends. Partition into positive lengths and locally injective charts to apply this argument. These statements give a global measure-preserving flow modulo null sets, including the incident trace needed for gross power. They use no convexity or ergodicity assumption. The solution transported by this flow is weak and satisfies specularity in the flux-trace sense; continuation of first derivatives through grazing would impose additional conditions. [Billiard flow and preserved measures](https://num.math.uni-goettingen.de/~summer/tabachnikov_billiardsbook.pdf)

## Fixed minor radius and arbitrary finite gate

Choose the smooth compactly supported N-350 radial and gyrotropic angular reservoirs \(H_s(P,\mu)\), \(C_s(P,\mu)\), even in parallel momentum, with their strict operating margins. The suprathermal tails are fixed at a finite momentum before taking \(\epsilon\) small. Their transverse rigidity around the local guide can be chosen to satisfy
\[
 \frac{|p_{\perp b}|}{|q|B_0}<25\ \mu{\rm m}
 \quad\text{on the union of hot and cold supports}.
\]
Indeed the largest N-350 hot transverse disk has triton radius at most \(2\times10^{-25}\sqrt{m_T/m_e}\ {\rm kg\,m/s}\), giving less than \(18.6\,\mu{\rm m}\) at 5 T. Smoothing can retain the reserve. The cold electron Fermi ball radius at the stated density is below \(8.1\times10^{-27}\ {\rm kg\,m/s}\), the fuel ball radii are smaller, and the large-momentum beams have transverse width tending to zero. This check uses perpendicular momentum, even for a relativistic tail. [Reservoir construction and limits](shaped-wall-gyrotropic-isobaric-slab.md) · [Mass ratios and SI constants](https://doi.org/10.1063/5.0279860)

At launch set \(f_{s,0}=C_s+\chi(r/\ell)(H_s-C_s)\), with \(0\le\chi\le1\), \(\chi=1\) on \(r\le0.70\ell\), \(\chi=0\) on \(r\ge0.88\ell\). All these angle coordinates use the actual \(b(x)\). This is a free choice of the otherwise unspecified transition. The data are exactly neutral, with zero current and exactly uniform scalar trace at launch, and satisfy value-level specularity. Transport \(f_{s,0}\) by the exact prescribed-field characteristic flow. Energy conservation preserves compact momentum support, number and phase-density bounds.

If either endpoint belongs to either reservoir's support on a tested momentum shell, then at both endpoints \(|p_{\perp b}|^2\le U_s^2+2P_{\max,s}^2\Delta_\mu\), where \(U_s\) is its common transverse support radius. This follows by factoring the difference of squared pitches. The difference between meridional \(p_m\) and transverse projection relative to \(b\) tends uniformly to zero for finite \(P_{\max,s}\) as \(b\to e_\phi\). Therefore choose \(\epsilon\) sufficiently small that \(|p_m|/(|q|B_0)<26\,\mu{\rm m}\) at both ends of all these histories, and that (3) is less than \(0.002\). This single choice works over the whole gate for all three species. At \(\ell\ge1\) mm, (2) yields
\[
 \left|\frac{r(t)^2-r(0)^2}{2\ell^2}\right|
 \le 2(1.001)(0.026)+0.002<0.055 .
\]
Hence an occupied momentum seen at \(r(t)\le0.60\ell\) started at \(r(0)<0.70\ell\); one seen at a wall point \(r(t)\ge0.999\ell\) started at \(r(0)>0.88\ell\). The same argument applies when a comparison reservoir at the endpoint is populated but the transported distribution might vanish. If both distributions vanish the comparison has zero error.

On each protected region the distribution therefore differs from the corresponding reservoir evaluated at the current momentum shell and pitch by at most its uniform modulus of continuity at \(\Delta_\mu\). Its finite momentum support controls the integrals of every readout weight, including \(K|v\cdot n|\) on the incidence hemisphere. Flux-almost-everywhere equality at nongrazing momenta suffices also for the trace moments, since \(|v\cdot n|>0\) there and the grazing sphere section has zero momentum measure. Taking \(\epsilon\) smaller preserves **throughout the gate, in the essential trace sense**, the strict cold temperatures and material power margin below \(600\ {\rm W/m^2}\), and the hot density, pressure temperatures and stored energy in \(r\le0.60\ell\). In each plateau the raw trace pressure can be made arbitrarily close to \(480652.9902\) Pa, with charge and current as close to zero as prescribed in these same regions. The full original nonzero magnetic rotations remain those of the prescribed \(H\).

If the cold law is used homogeneously at every radius, the pitch estimate alone gives these cold pressure and source tolerances throughout the vessel, at any fixed \(\ell>0\). With a radial blend, the all-vessel difference from the local launched profile also includes its spatial variation. The simpler bound \(|r(t)-r(0)|\le cT\) allows this term to be made arbitrarily small by choosing \(\ell\) large relative to \(cT\) times the cutoff slope and inverse tolerance. The fixed-millimetre plateau result requires no such size increase. The proof gives neither exact equality of the evolved scalar with its spatially uniform target nor a bound on its gradient. The evolution uses a prescribed magnetic field and omits fusion and thermal collisions. In particular, turning on the N-350 reaction introduces its own ignition obstruction for the stated smooth common-pressure histories. A fixed engineering member still needs (1)–(3) and the chosen reservoirs evaluated at its actual geometry, field and exposure. [Ignition obstruction](shaped-wall-gyrotropic-isobaric-slab.md) · [Compiled characteristic estimates](../../PlasmaLean/Design/CharacteristicAperture.lean)
