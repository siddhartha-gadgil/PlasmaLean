# A meridional current test for exact pressure-equilibrium seeds

| Field | Value |
|---|---|
| ID | N-254 |
| Kind | Boundary-data obstruction and integral estimate |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220, N-251, N-252 |
| Dependency requirement | The original filled vacuum field and the bounding meridian of either marked invariant torus. |
| Produces | An axisymmetric current bound and a strict period obstruction for two nonsymmetric families of exact equilibria. |
| Status | The geometric and paper-specific reductions are manuscript arguments. Lean checks the weighted integral bound, current conversion, oriented polar-disk Stokes identity and sign estimates. |
| Last updated | 10 December 2026 |

On either marked N-220 torus, the magnetic flow of the original guide \(H\) is conjugate to an irrational linear flow. Every trajectory is dense. Its **meridional circulation is exactly zero**, since the meridian bounds a disk in the solid torus on which \(H^\flat\) is closed. These two trace data rule out an axisymmetric Grad–Shafranov seed. A signed disk calculation also rules out the sufficiently small braided equilibria of Enciso, Peñafiel-Tomás and Peralta-Salas, and the explicit sheared family of Landreman, as exact replacements on the mark. In a scalar-pressure equilibrium \(J\cdot\nabla p=0\), so \(dB^\flat\) restricts to zero on any regular pressure leaf. There the circulation depends only on the oriented meridional homology class. [Marked trace and smooth collar](shaped-wall-warped-pressure-jet.md) · [Lean estimates](../../PlasmaLean/Theory/Equilibrium/MeridianSeedObstruction.lean)

## Axisymmetric fields

Let an embedded torus of revolution have a smooth, regular, oriented meridional profile \(C\) with arclength \(s\) and cylindrical radius \(R(s)>0\). On it any smooth axisymmetric tangent field has the form \(B=b(s)e_s+B_\phi(s)e_\phi\). A zero of \(b\) makes the corresponding azimuthal circle invariant, by uniqueness of the field-line ODE. Minimality therefore makes \(b\) strictly one-signed throughout \(C\), and
\[
       \left|\oint_m B^\flat\right|=\oint_C |b|\,ds>0 .
\]
This conclusion holds for either orientation, with any pressure and any external drive. It applies in particular to a regular pressure torus of an axisymmetric equilibrium. The connected rotation group preserves each such compact connected level component. Replacing the zero-linking longitude by a longitude plus an integer multiple of the meridian changes neither the meridian nor the vanishing test.

There is a quantitative version when \(B_\phi>0\). Use the usual zero-linking azimuthal longitude and define \(|\iota|\) in poloidal turns per toroidal turn. One poloidal circuit advances the azimuth by \(|\Delta\phi|=\oint_C B_\phi/(R|b|)\,ds=2\pi/|\iota|\). Cauchy–Schwarz for \(\sqrt{|b|}\) and \(\sqrt{B_\phi/(R|b|)}\) gives
\[
  |I_m|=\frac1{\mu_0}\oint_C |b|\,ds
   \ \ge\ \frac{|\iota|}{2\pi\mu_0}
         \left(\oint_C\sqrt{B_\phi/R}\,ds\right)^2.
\]
The integral inequality is sharp when \(|b|\) is proportional to \(\sqrt{B_\phi/R}\). If \(B_\phi\ge B_g>0\), \(R\le R_{\max}\), and \(L_m\) is the profile length, this gives \(|I_m|\ge|\iota|B_gL_m^2/(2\pi\mu_0R_{\max})\). It supplies a parameter-dependent bound for a finite current allowance. An ambient axisymmetric diffeomorphism of coordinates does not change a measured circulation, while an actual deformation of the Euclidean field can.

## The small-braid construction in Euclidean space

Theorem 1.1 of the November 2026 preprint of Enciso, Peñafiel-Tomás and Peralta-Salas constructs smooth nonvanishing magnetic fields with positive interior pressure on solid tori of any knot type. The field-line slope can be chosen irrational. Fix its admissible covering degree \(N\), reference slope parameter \(\kappa_*=N\kappa>1\), and sufficiently small, positive thickness \(\sigma\); then take its deformation parameter \(t\) small. At \(t=0\), equation (3.5) uses the physical cylindrical frame on the \(N\)-fold cover. It gives
\[
   b^\flat=-\frac{\psi_z}{R}\,dR+\frac{\psi_R}{R}\,dz+\kappa_*\,d\varphi,
   \quad \psi=\sigma^2\Psi_\sigma(\log R/\sigma,z/\sigma).
\]
On an original constant-\(\varphi\) disk orient the transverse plane by \(dR\wedge dz\). With \(\Delta^*=\partial_{RR}-R^{-1}\partial_R+\partial_{zz}\), the area density is
\[
   db^\flat(\partial_R,\partial_z)
   = \partial_R(\psi_R/R)+\partial_z(\psi_z/R)
   = \Delta^*\psi/R=R F_\sigma(\Psi_\sigma).
\]
The last equality uses (3.1), including both powers of \(R\) in \(\Delta^*\psi=R^2F_\sigma\). Lemma 3.1 gives \(F_\sigma=2+O(\sigma^2)\) uniformly up to the source boundary. Thus the density has a lower bound \(c_\sigma>0\) throughout the entire fixed covered source, including its axis. For this chosen orientation the physical normal is \(-e_\varphi\). [Reference immersion and Grad–Shafranov equation, §3](https://arxiv.org/html/2611.21574v1#S3)

The perturbed physical field is defined by \(B_t\circ\Phi_t=D\Phi_t\,b\) on the embedded sublevel. Consequently the **physical Euclidean covector** pulls back to \(\alpha_t=(\Phi_t^*g_{\rm Eucl})(b,\cdot)\). The old magnetic covector would give an incorrect circulation if transported without updating the metric. The immersions approach the reference in \(C^2\) on the fixed compact source, so \(d\alpha_t(\partial_R,\partial_z)\ge c_\sigma/2\) there for all sufficiently small \(t\). At any regular embedded source radius \(\varrho_*>0\), take the disk \(D_*=\{\varrho\le\varrho_*,\,\varphi=\varphi_0\}\). Equations (3.1) and (3.6) make this a disk, since \(\varrho\) increases with the planar area label and that label has disk sublevels. Its image has boundary a bounding meridian, so Stokes gives
\[
     \oint_{\Phi_t(\partial D_*)} B_t^\flat
         \ge (c_\sigma/2)\,{\rm area}_{R,z}(D_*)>0 .
\]
Here the area is the source coordinate area; the pullback already includes the physical Jacobian. The allowable embedded radius in §7 can shrink to zero with \(t\). The bound proves nonvanishing on every positive radius in the embedded portion without requiring a uniform positive lower bound on its area. Their change from transported to preferred longitude, equation (7.3), preserves the bounding meridian. A nonzero constant magnetic rescaling preserves nonvanishing as does a similarity of the Euclidean device. [Exact immersion and field, §§6–7](https://arxiv.org/html/2611.21574v1#S7)

Proposition 8.1 gives a finite-\(C^r\) variant with shear. At fixed allowed reference thickness, (8.1)–(8.2) replace the source term above by \(F_\sigma(H)+8\varepsilon H\) and the reference charts and fields converge in the required finite norms as \(\varepsilon\downarrow0\). Hence the same strictly positive density persists for sufficiently small shear and sufficiently small braiding about that reference. The allowable sizes depend on the reference parameters and the regularity. Nothing here establishes the sign for an arbitrary continuation past those neighborhoods. [Finite-regularity construction, §8](https://arxiv.org/html/2611.21574v1#S8)

## An explicit sheared analytic family

Landreman's September 2026 preprint gives a separate exact check valid over its full stated regular parameter range. For the sheared family of §3 choose the physical half-plane \(y=0,\ x>0\), which is \(\zeta=0\) in (39)–(43). Write \(k=\sqrt{x^2+\epsilon}\), \(\xi=xk-S\), and \(q=\lambda z\), where \(\epsilon,S,\lambda>0\). Equations (31)–(33) give \(B_x=\sin q\cos\xi/(2k)\), \(B_z=-\cos q\sin\xi/\lambda\). On this plane,
\[
 dB^\flat(\partial_x,\partial_z) =
   \partial_x B_z-\partial_z B_x
 =-\cos q\,\cos\xi\left(\frac{2x^2+\epsilon}{\lambda k}+\frac{\lambda}{2k}\right).
\]
Here \((xk)'=(2x^2+\epsilon)/k\). By (43)–(45), each regular pressure sublevel on this section is a disk on which \(|q|,|\xi|<\pi/2\) and \(k>0\). The density is strictly negative throughout the disk for the orientation \(dx\wedge dz\). Thus every bounding meridian of every such regular torus has nonzero circulation, including the members with irrational transform. In the other analytic family in that paper all regular field lines close with transform \(2\), which already disagrees with the marked flow. [Landreman, §§2.4 and 3](https://arxiv.org/html/2609.26742v2#S3)

An external winding can change a boundary trace only by changing the magnetic field there. It cannot make a nonzero measured meridional circulation equal to that of an unchanged marked guide. The comparison here requires pointwise matching, or matching of the physical one-form under an identification preserving the bounding meridian. If an identified meridian \(C\) has length \(L\), a nonzero candidate period \(\Gamma_m\) requires a peak covector mismatch of at least \(|\Gamma_m|/L\) there. Current-free vacuum fields with nonaxisymmetric winding, including the marked guide itself, show why the axisymmetric implication does not extend to arbitrary torus fields. Exact nonsymmetric finite-pressure continuation of that guide remains open.

The Lean module proves positively oriented Stokes in polar disk coordinates by integrating the two partial derivatives and cancelling the angular seam. It also proves the disk lower bound from its signed curl integral, the arclength current estimate and the sign of the sheared-family density. The physical identification of the disks, uniform positivity under the published deformation and the computations of the two physical curl densities are supplied above. [Lean declarations](../../PlasmaLean/Theory/Equilibrium/MeridianSeedObstruction.lean)
