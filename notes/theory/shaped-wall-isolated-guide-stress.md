# Proper width and stress support of an isolated toroidal guide

| Field | Value |
|---|---|
| ID | N-287 |
| Kind | Realization bounds from the Einstein constraints and conservation of total momentum |
| Addresses | G-2, G-8, G-10, Q-39 |
| Depends on | N-253, N-264, N-265, N-275, N-279 |
| Dependency requirement | For the width bound, a relativistic initial-data completion retaining the stated proper particle densities and proper collar width. For the energy bound, conservation of the stress-energy of the complete isolated installation. |
| Produces | Finite intrinsic size ceilings for the two launches, an isolated-device energy floor and a separate linearized-gravity test for a permanent guide |
| Status | The geometric theorem is sourced. Lean checks its SI consequences, the boosted density bound, the stress contraction, the integrated energy inequalities and the logarithmic kernel integral. |
| Last updated | 10 December 2026 |

The 0.1 keV deuteron collar in the N-279 pressure-matched launch has a **proper width below \(4.0\times10^{15}\) m** in an isolated, horizon-free Einstein initial-data realization with the prescribed rest-frame density. This bound applies immediately at launch and is independent of the duration of the burn and the material used for the magnets. The hot fuel in both N-275 and N-279 imposes a separate proper width below \(4.4\times10^{16}\) m. In the geometric units of the existing construction these imply the ceilings below. The explicit \(4\times10^{10}\) m lower scale of the pulse remains well below either value. The additional analytic lower threshold in the continuation argument has no numerical bound yet. [N-275 finite pulse](shaped-wall-causal-burn.md) · [N-279 isobaric launch](shaped-wall-isobaric-causal-burn.md)

## A torical band of prescribed matter

Consider a smooth three-dimensional Einstein initial data set with zero cosmological constant. Include all contributions to stress-energy. Assume the candidate lies inside a compact region with untrapped outer boundary, \(H_{\partial M}>|\operatorname{tr}_{\partial M}K|\) in the outward convention. An asymptotically flat end with the usual falloff supplies such an outer boundary. Say that this region is horizon-free if it contains no closed apparent horizon, future or past, of the kind in Theorem 1.5 below. The conclusion of the theorem concerns the entire enclosing region. It does not locate a horizon around the vessel.

Let \(\Omega\) be a compact torical band interior to this region. Write \(w\) for the distance between its two boundary components **along paths within the band**. Its intrinsic metric is the induced metric of the slice. In the normal observer's orthonormal frame let \(u=T_{\hat0\hat0}\) be the energy density in J/m³ and let \(\mathbf g\) be the momentum density. With \(x^0=ct\), \(c|\mathbf g|\) is the norm of the energy-current components \(T_{\hat0\hat i}\). A uniform lower bound \(u-c|\mathbf g|\ge\rho_*c^2>0\) on \(\Omega\) gives the geometric lower bound \(\mu-|J|\ge8\pi G\rho_*/c^2\) in the constraint convention \(2\mu=\mathrm{Scal}+(\mathrm{tr}K)^2-|K|^2\).

Hirsch, Kazaras, Khuri and Zhang prove that a torical radius at least \(\pi\sqrt{3/(2\Lambda)}\) forces a closed apparent horizon in this setting when \(\mu-|J|\ge\Lambda>0\). A band diffeomorphic to \(T^2\times I\) with its induced metric qualifies in their definition. A separating surface has a component of nonzero degree under projection to \(T^2\), so a union of positive-scalar-curvature closed orientable surfaces cannot separate the ends. The identity immersion therefore gives torical radius at least \(w\). In a horizon-free region this yields the strict inequality

\[
                    16G\rho_* w^2 < 3\pi c^2.                     \tag{1}
\]

Only the band needs the indicated density floor. In particular, the long central circle need not bound a disk inside the band. This point matters for toroidal devices. The underlying theorem extends the Schoen–Yau concentration theorem to a size measure directly adapted to this geometry. [Hirsch et al., Theorem 1.5 and equations (1.9)–(1.11)](https://arxiv.org/pdf/2301.08270#page=5) · [Published paper](https://doi.org/10.1093/imrn/rnad129) · [Schoen and Yau, 1983](https://archive.ymsc.tsinghua.edu.cn/pacm_download/59/11053-Shing-Tung_Yau_70.pdf)

Let \(d\) be Euclidean distance in the template coordinates to the central ring and let \(\ell\) denote the physical template dilation. The wall has \(d\ge0.99966\ell\). Both launches are exactly hot for \(d\le0.70\ell\) initially. The N-279 preparation is exactly cold for \(d\ge0.75\ell\). The bands in the table are compact and stay strictly inside the vessel. At launch each distribution is isotropic, with zero momentum in the apparatus rest frame. The electric field vanishes. Discarding the electron rest mass, kinetic energy and magnetic energy still leaves the stated floors. Any additional independently dominant-energy sector preserves each bound by the triangle inequality for its momentum. If extra matter physically displaces the prescribed plasma, the density must be measured again.

| Launch band | Template radii \(d/\ell\) | Rest mass floor \(\rho_*\), kg/m³ | Proper width ceiling | Necessary \(q\ell\) |
|---|---|---:|---:|---:|
| Cold N-279 | \(0.750\) to \(0.999\) | \(1.5\times10^{22}(3.34\times10^{-27})\) | \(4.0\times10^{15}\) m | \(<1.61\times10^{16}\) m |
| Hot N-275 or N-279 | \(0.001\) to \(0.699\) | \(5\times10^{19}(3.34+5.00)\times10^{-27}\) | \(4.4\times10^{16}\) m | \(<6.3\times10^{16}\) m |

Here \(q>0\) is any certified local lower length comparison \(|v|_g\ge q|v|_{\rm Euc}\) on the band. Since \(d\) is Euclidean 1-Lipschitz, every path between the ends has length at least \(q\ell\) times their fractional radial separation. Direct measurement of proper width avoids a coordinate comparison altogether. The numerical estimates use \(G\ge6.67\times10^{-11}\) in SI and \(c=299792458\,{\rm m/s}\). The fitted D and T are nuclei; the constants are rounded outward from the CODATA values. The toroidal repeat number drops out of (1). [CODATA masses and gravitational constant](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf) · [Template radial enclosure](shaped-wall-electrostatic-sheath.md)

There is a version for a slice with a tilted normal. In the plasma rest frame write \(e,p\) for the total relativistic gas energy density and scalar pressure. For a particle with total energy \(E\ge M=mc^2\), \(E-\mathbf p\cdot\mathbf v/3=(2E+M^2/E)/3\ge M\), since \((E-M)(2E-M)\ge0\). Isotropy thus gives \(e-p\ge\sum_s n_s m_s c^2\), using **proper** rest-frame densities. Under a boost with speed fraction \(0\le\beta<1\) the perfect-fluid stress transforms to

\[
 T_{\hat0\hat0}-|(T_{\hat0\hat i})|=(e+p)\gamma^2(1-\beta)-p
 =\frac{e+p}{1+\beta}-p\ \ge\ \frac{e-p}{2}.
\]

Consequently half of each stated mass floor works on arbitrary slice normals at events where this physical isotropic state is present. The width ceilings grow by at most \(\sqrt2\) under that substitution. Proper width on the new slice still needs to be checked. Isotropy of a launch on one spacelike slice says nothing by itself about its later persistence on a different slice.

## How much energy supports a retained horizontal guide?

For this section use special relativity in the rest frame of an isolated installation. Include all magnets, mechanically loaded structures, supports and exterior return fields. Write \(T_{zz}\) for vertical momentum flux, positive for pressure. Local momentum conservation and integration by parts with the affine test \(z\,e_z\) give

\[
 G_z(t)=\int z g_z\,d^3x,\qquad \dot G_z=\int T_{zz}\,d^3x.
\]

This uses sufficient decay for the cutoff boundary term to vanish. Integrable stress suffices for the stationary Laue identity. The dynamic expression also needs a finite first energy moment, the momentum balance and its temporal endpoint traces. In a static state \(\int T_{zz}=0\). A rigid wall treated as an applied force has a boundary term until its stress and everything carrying its reaction are included. [Giulini, Laue’s theorem and its hypotheses](https://arxiv.org/abs/1808.09320)

For the electromagnetic field in the bore, with \(z\) the normal to the ring plane,

\[
 u_{\rm EM}+T^{\rm EM}_{zz}=\epsilon_0(E_x^2+E_y^2)+(B_x^2+B_y^2)/\mu_0.
\]

For every remaining contribution the two vertical null-energy inequalities imply \(u+T_{zz}\ge0\) by addition, including when the contribution carries a vertical energy flux. The toroidal component of \(B\) is horizontal. The measured vessel cut gives \(\langle B_\phi^2\rangle\ge F^2\), where \(F=2\pi R_{\min}\Phi/V\) and \(\Phi\) is the conserved meridional-cut flux for a tangent solenoidal field. Thus an isolated stationary guide obeys

\[
             E_{\rm whole}\ge \int_{\rm bore}(u_{\rm EM}+T^{\rm EM}_{zz})
                        \ge VF^2/\mu_0.                               \tag{2}
\]

Separately identified massive Vlasov particles add at least their rest-energy stock to the right hand side, since their \(T_{zz}\) integrates \(p_zv_z\ge0\). At \(F\ge4.999\) T, \(\mu_0\le1.257\times10^{-6}\) H/m the magnetic contribution to (2) exceeds 19.88 MJ/m³ of bore, or 2,480 keV per nominal full-vessel pair at \(5\times10^{19}\) pairs/m³. This doubles the N-264 magnetic storage floor for the total energy of the closed stationary installation. Rest energy in supports is part of this inventory. An electrical energy debit requires its own charging and recovery account. [N-264 magnetic energy ledger](shaped-wall-magnet-cycle-budget.md) · [N-253 actual cut-flux inequality](shaped-wall-transverse-virial.md)

There is an all-size exclusion here for an apparatus made solely of electromagnetic fields and classical particles or fluids with nonnegative spatial stress trace. Summing the three stationary Laue identities gives zero integrated total trace. The electromagnetic spatial stress trace equals \(u_{\rm EM}\), and the Vlasov trace integrates \(\mathbf p\cdot\mathbf v f\ge0\). Any nonzero guide therefore requires a sector with negative integrated spatial stress trace, an external reaction, or a changing virial. A material supporting tension supplies such a sector. The kinetic description with a prescribed perfectly reflecting wall leaves the wall's binding stresses outside its equations.

For a pulse of length \(T>0\), conserved total energy \(E\), and \(Z_t=\int |z|u(t,x)\,d^3x\), the dominant energy inequality \(c|\mathbf g|\le u\) gives the finite-time version

\[
 \int_0^T V(t)F(t)^2/\mu_0\,dt
   \le TE+G_z(T)-G_z(0)
   \le TE+(Z_T+Z_0)/c.
\]

The stationary inventory bound applies to the time-averaged right source on a cycle returning \(G_z\) to its initial value. For the short burn, large endpoint moments can dominate. The two endpoints include all outgoing radiation. This identity supplies no universal rate of external work or burn-time cost. The same distinction applies to coordinated startup. A command propagating from one localized source to the far side of a circle needs light-travel time across that distance. The proposed data allow a preinstalled guide and many local sources, so the pulse duration does not bound \(R/c\).

## A stationary weak-field calculation specific to a slender ring

There is an independent diagnostic for the size of the metric perturbation of the **preinstalled** guide. Use the unique stationary, regular, asymptotically vanishing linearized solution in asymptotically Cartesian harmonic coordinates, signature \((-+++)\). For an isolated conserved source, the Green formula and trace reversal give

\[
 h_{00}(x)+h_{zz}(x)
   =\frac{4G}{c^4}\int\frac{T_{00}(y)+T_{zz}(y)}{|x-y|}\,d^3y .
\]

The signs used in (2) apply pointwise to this source. Average \(x\) around the central circle \(C_R\). If \(y\) in the bore lies within \(a\) of the circle, choose its nearest central angle. At an angular displacement \(|\theta|\le\pi\) the distance \(|x-y|\) is at most \(a+R|\theta|\) by the arc-length bound on the chord. The angle-averaged reciprocal distance is therefore at least \(\log(1+\pi R/a)/(\pi R)\). At singular points the inequality holds almost everywhere along the circle and as a nonnegative kernel integral. Tonelli then gives

\[
 \sup_{x\in C_R}(h_{00}+h_{zz})(x)\ \ge\
 \frac{4G}{\pi R c^4}\log(1+\pi R/a)\frac{VF^2}{\mu_0}.             \tag{3}
\]

This derivation uses a lower bound only on the integrated horizontal field. It permits the field and supporting stresses to vary by cell. With \(a\le1.00034\ell\), \(R=N\ell\), \(N\ge2^{45}\), \(V\ge2\pi^2 R(0.99966\ell)^2\), and the preceding conservative field and constant bounds, the logarithm exceeds 31 and the right side is greater than \(1.27\times10^{-34}(\ell/{\rm m})^2\). At the geometric lower scale it exceeds \(2.0\times10^{-13}\). A declared harmonic-coordinate weak-field budget \(h_{00}+h_{zz}\le0.01\) would require \(\ell<8.9\times10^{15}\) m in **this linearized stationary calculation**. The nonlinear alternative (1) has no choice of gauge or perturbation budget. Equation (3) does not establish an event horizon, a rate of causal assembly or a lower bound on the asymptotic gravitational mass of arbitrary nonlinear data. [Carroll, linearized equations, trace reversal and Green solution](https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html)

## What remains open

At fixed density a sequence of physical realizations whose proper collar widths grow without bound cannot remain horizon-free under the stated Einstein initial-data conditions. This closes the unlimited-dilation limit for that interpretation. It leaves a finite range for the construction. To place even one finite kinetic pulse in that range one needs quantitative local continuation constants, a relativistic completion with controlled proper geometry and its own physical confinement and plant checks. Changing the density or the physical thickness of the cold collar changes (1). The flat-space C1–C5 definition itself has no spacetime-metric, outer-boundary or installation-stress requirement.

The Lean module checks the massive-particle inequality, isotropic boost, stability of the energy defect under additional matter, SI width conversion and both numerical ceilings. It also checks the vertical stress identity, integrated Laue consequence, pulse endpoint comparison, reciprocal-distance integral, repeat-count logarithm and positive weighted source comparison. Identification of the actual band, the Hirsch–Kazaras–Khuri–Zhang theorem, stress-energy conservation with its cutoff at infinity, and the linearized Einstein Green formula are manuscript or cited inputs. [Lean source](../../PlasmaLean/Design/IsolatedGuideStress.lean)
