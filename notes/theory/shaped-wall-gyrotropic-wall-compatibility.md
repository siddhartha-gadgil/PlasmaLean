# A gyrotropic preparation forces isotropy at the shaped wall

| Field | Value |
|---|---|
| ID | N-351 |
| Kind | First time compatibility for specular kinetic evolution and a geometric obstruction on the original vessel |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 original Neumann guide and finite helical packet, N-285 operating readouts, N-288 core pressure floor, N-290 and N-292 neutral-mixture wall incidence |
| Dependency requirement | At one time every pressure-carrying species is gyrotropic around the original guide throughout a gas-side collar. The specular kinetic traces have their first time derivative and their streaming traces at the wall. Collision and source traces satisfy the reflection condition below. The power consequence also uses C4 with the measured kinetic scalar pressure and the N-292 material and mixture laws. |
| Produces | On every sufficiently weak nominal N-220 vessel the entire distribution of each such species is isotropic at the material at that time. At a qualifying operating readout the gross incident charged kinetic power exceeds 104 MW/m² at every wall point. |
| Status | Analytic proof for the sufficiently weak family. The amplitude threshold for the geometric asymptotic is unevaluated. |
| Lean evidence | `PlasmaLean.Design.GyrotropicWallCompatibility` verifies the mixed kinetic coefficient, pitch rigidity, continuous wall extension, leading curvature algebra, positive radial-series gap, persistence of the geometric coefficient and pressure-to-incidence implication. The kinetic chain rule, boundary regularity and original tube geometry are derived below. |
| Last updated | 11 December 2026 |

The direction of the original harmonic guide crosses a principal-curvature direction at a nonzero angle on an open dense subset of the wall. At these points, specular kinetic evolution forces a distribution that is gyrotropic in an adjoining collar at one instant to be isotropic on every momentum sphere at the wall. Continuity gives the same result on the entire wall. This includes distributions with arbitrary energy spectra, species-dependent temperatures and an initially allowed odd parallel part. The conclusion applies to a time derivative at the start of a classical pulse as well as to an interior time. [Original shaped device](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## The mixed reflection condition

Let \(n\) be the outward normal of a fixed smooth wall, \(b\) a smooth unit vector field up to the wall and tangent there, and \(\tau\) either unit tangent orthogonal to \(b\). At one instant \(t_0\), suppose a species has
\[
 f(t_0,x,p)=F(x,K(p),p\cdot b(x))
\]
in a gas-side collar. Here \(p\) is mechanical momentum in the material frame, \(K\) is kinetic energy and \(v=\nabla_pK=p/D\) with \(D=m\gamma\). For \(r=|p|>0\) write \(p=s b+u\tau+w n\). Each of the four choices of signs of \(u,w\) has the same \(K,s,D\). Specular reflection reverses \(w\). Assume the kinetic equation holds in the gas with a classical streaming trace at each nongrazing momentum, \(F\) has first derivatives there and the time derivatives of the two specular traces agree. For a differentiable history this last condition follows by differentiating the boundary condition at a fixed wall point, including one-sided differentiation at the initial time. Gyrotropy of \(\partial_t f\) is unnecessary.

Write \(\partial_t f+v\cdot\nabla_x f+q(E+v\times B)\cdot\nabla_p f=C\). It suffices that \(C(t_0,x,p)=C(t_0,x,R_np)\). For example, a local collision operator covariant under simultaneous orthogonal reflection of all its momentum arguments has this property when the participating distributions obey specular reflection. An imposed source, reactive kernel or unresolved product requires its own trace check. In the original \(E=0,\ B=H\parallel b\) setting, the magnetic term vanishes since \(\nabla_p f=F_K v+F_s b\).

At fixed \(x,K,s\), the spatial term after multiplication by \(D\) is
\[
 p\cdot(\nabla_x F)_{K,s}+F_s\langle\nabla_p^{\,x} b,p\rangle,\qquad
 \nabla_p^{\,x}b=\sum_i p_i\nabla_{e_i}b.
\]
In the second expression the derivative acts in physical space with direction \(p\). The odd-in-\(w\) part of the reflected equation, divided by \(w\ne0\), is
\[
 F_n+F_s\left[s\langle\nabla_b b,n\rangle+
     u\big(\langle\nabla_n b,\tau\rangle+\langle\nabla_\tau b,n\rangle\big)\right]=0 .
\]
Here \(\langle\nabla_n b,b\rangle=0\) by unit length. Taking the difference between \(u\) and \(-u\) removes both the unknown normal derivative \(F_n\) and the normal curvature of a guide line.

Use the convention \(\mathrm{II}(X,Y)=\langle\nabla_X Y,n\rangle\). If \(b=H/|H|\) for a curl-free nonvanishing \(H\), the symmetry of \(\nabla H\) gives
\[
\langle\nabla_n b,\tau\rangle
 =|H|^{-1}\langle\nabla_n H,\tau\rangle
 =|H|^{-1}\langle\nabla_\tau H,n\rangle
 =\langle\nabla_\tau b,n\rangle=\mathrm{II}(\tau,b).
\]
Consequently the four-sign difference of the streaming term multiplied by \(D\) equals \(8uw F_s\mathrm{II}(\tau,b)\). For every \(-r<s<r\) choose \(u=w=\sqrt{(r^2-s^2)/2}\). Wherever \(b\) fails to be a principal direction, \(F_s=0\) on the entire open pitch interval. The two poles follow by continuity. This proves full wall isotropy species by species, including vanishing of every odd angular component there. The conclusion concerns the trace at \(t_0\).

In fact define \(\Delta A=A(u,w)-A(u,-w)-A(-u,w)+A(-u,-w)\). A source satisfying just \(\Delta C=0\) suffices. With general reflection defects the exact identity is \(8uw F_s\mathrm{II}(\tau,b)=D\Delta C\), provided the differentiated boundary condition holds. Ordinary momentum-independent \(E,B\) contribute zero to \(\Delta\) even when they differ from the reference field. Indeed their contribution after multiplication by \(D\) is \(qF_K E\cdot p+qDF_sE\cdot b+qF_s(p\times B)\cdot b\), affine in \(u,w\). The guide which defines the gyrotropic coordinate still supplies the geometric derivative above.

## Nonprincipal directions on the actual harmonic guide

Use the N-220 one-cell coordinates \((r,\theta,\sigma)\), physical minor length \(\ell\), and the actual boundary \(r=1+\epsilon h+\epsilon^2 k\). The bend is \(1/N=O(\epsilon^2)\). At first order the Euclidean metric is that of a straight round cylinder. Write \(X\) for the boundary parametrization and \(e_r,e_\theta,e_\sigma\) for the local cylindrical unit vectors. The normalized potential for the true guide is \(\sigma+\epsilon f+O(\epsilon^2)\); \(h_\sigma=f_r(1,\theta,\sigma)\). These expansions hold up to the wall. In detail, on the smooth one-cell graph the explicit N-220 seed has \(O(\epsilon^3)\) volume and Neumann residuals in every fixed smooth norm. Flattening onto a fixed smooth cell is uniformly elliptic, and the zero-mean correction has a uniform Poincaré estimate there. The boundary elliptic estimate for that Neumann problem gives an \(O(\epsilon^3)\) correction in \(C^1\) of the potential up to the wall. The closed period form is locally the gradient of an ordinary potential, so no boundary cut enters this estimate. [N-220 Neumann correction and wall](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

With \(\tau\) tending to the positive meridian, the expansions in units \(\ell=1\) are
\[
\begin{aligned}
 X_\theta&=(1+\epsilon h)e_\theta+\epsilon h_\theta e_r+O(\epsilon^2),&
 X_\sigma&=e_\sigma+\epsilon h_\sigma e_r+O(\epsilon^2),\\
 n&=e_r-\epsilon h_\theta e_\theta-\epsilon h_\sigma e_\sigma+O(\epsilon^2),&
 b&=X_\sigma+\epsilon f_\theta(1) X_\theta+O(\epsilon^2),\\
 \tau&=(1-\epsilon h)X_\theta-\epsilon f_\theta(1)X_\sigma+O(\epsilon^2).
\end{aligned}
\]
The normalization of \(H\) removes its first-order longitudinal coefficient. The coordinate components of \(\mathrm{II}\) satisfy \(\mathrm{II}_{\theta\theta}=-1+O(\epsilon)\), \(\mathrm{II}_{\theta\sigma}=\epsilon h_{\theta\sigma}+O(\epsilon^2)\), and \(\mathrm{II}_{\sigma\sigma}=O(\epsilon)\). Bilinearity therefore gives the uniform dimensional expression
\[
 \ell\,\mathrm{II}(\tau,b)
    =\epsilon\,[h_{\theta\sigma}-f_\theta(1)]+O(\epsilon^2).
\]

For one actual mode \(u(r)\sin(j\theta-\nu\sigma)\) the wall primitive is \(u'(1)\cos(j\theta-\nu\sigma)/\nu\). Its coefficient in the square brackets is \(j[u'(1)-u(1)]\). The radial factor is a signed constant times \(2^j j!\nu^{-j}I_j(\nu r)\), whose positive series is \(\sum_{k\ge0}a_k r^{j+2k}\). For \(j=1,2\) the unit-radius derivative-minus-value sum \(\sum_{k\ge0}(j+2k-1)a_k\) is strictly positive, even for \(j=1\) by its \(k=1\) term. The packet's distinct Fourier frequencies cannot cancel. [Modified Bessel series, DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2) · [Certified finite packet](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

For the supplied \((2,2)\) mode the existing 384-bit outward-rounded arithmetic gives \(38<2[u'(1)-u(1)]<39\), with midpoint about \(38.21544\). To reproduce the strict test, run the following in the N-220 computations directory. [Packet arithmetic](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py)

~~~python
from fractions import Fraction
import finite_packet as packet

f, _ = packet.device_coefficients()
U, Uprime = packet.radial_values(2, 2, Fraction(1))
coefficient = (f[2, 2] * (Uprime - U)).times_nonnegative_integer(2)
assert 38 * packet.SCALE < coefficient.lo <= coefficient.hi < 39 * packet.SCALE
~~~

A cosine Fourier coefficient computed with twice normalized area measure on the parameter torus has magnitude at most twice the supremum of its function. The actual curvature coefficient is its first-order value times \(\epsilon\), plus a uniform \(O(\epsilon^2)\). In particular \(\sup_{\partial\Omega}\ell|\mathrm{II}(\tau,b)|>9\epsilon\) for all sufficiently small positive \(\epsilon\). The coefficient bound does not quantify the threshold on \(\epsilon\) for the nonlinear remainder. Once the curvature is nonzero somewhere, the analytic finite-mode wall and the Neumann boundary regularity of \(H\) make the mixed curvature analytic on the connected boundary. Here \(H\) has no zeros for small amplitude, and the orientation of \(\tau\) can be fixed globally using \(n,b\). The zero set of a nontrivial real-analytic function has empty interior and zero surface area. Equality of the two trace readings at any fixed pair of equal-energy momenta is continuous in the wall point. It extends from the nonprincipal set to the whole boundary. [Analytic elliptic boundary regularity, §6.8](https://www.math.sci.hokudai.ac.jp/~jimbo/morrey.pdf) · [Measure of real-analytic zero sets](https://doi.org/10.1134/S0001434620030189)

## Operating power and time scope

Assume the measured scalar pressure is the one-third trace of the actual gas kinetic stress for all tracked pressure carriers, including the material-frame contribution of flow. For the frozen harmonic guide, scalar C4 gives spatially uniform pressure at the operating time. The N-288 core floors give \(p\ge429000\) Pa. For each species to which the wall calculation applies, angular isotropy makes the normal stress equal to one third of its trace. If all pressure carriers obey the hypotheses, this gives \(P_{nn}=p\) at the wall. Assume local charge neutrality, the semiclassical spin-two electron occupation ceiling, and the composition/inertia bound of N-292 for D/T/e/fully stripped helium. N-292's specular passive material inequality gives
\[
 Q_{\rm gross}>104000000\,\frac{p}{429000}\ {\rm W\,m^{-2}}.
\]
Thus even a single qualifying preparation at a required operating readout fails the 600 W/m² pointwise cap and the same-time whole-wall mean cap. A time average over a finite gate requires a time-measure hypothesis. If the other times have nonnegative incidence, the time fraction spent at qualifying readouts must be below \(600/104000000\simeq5.77\times10^{-6}\) for that average to meet its cap, corresponding to less than \(8.66\ \mu{\rm s}\) in a 1.5 s gate. An isolated qualifying instant by itself gives no positive lower bound on that time fraction. [Operating readouts](shaped-wall-protected-pulse-performance.md) · [Pressure floor](shaped-wall-burn-equilibrium-distance.md) · [Material power inequality](shaped-wall-harmonic-pulse-wall-exclusion.md)

A smooth \(F(K,p_\parallel)\) with genuine pitch dependence is a stationary specular solution in a straight periodic round cylinder with constant axial guide and zero source. Its axial field is principal on the wall. On the actual shaped vessel, an initial function that satisfies only value-level specularity, a gyrotropic trace with independently prescribed nongyrotropic normal derivative, and angularly resolved distributions with two unequal transverse stresses each evade a different hypothesis. Quasineutrality or the observation of gyrotropic second moments alone supplies none of the missing angular information. The result constrains the frozen-guide candidate with the stated exact preparation and wall laws. It leaves the unrestricted kinetic candidate and controlled approximate gyrotropy open. [Independent finite-gate impulse obstruction](shaped-wall-kinetic-wall-impulse.md) · [Stationary stress construction](shaped-wall-stationary-stress.md)
