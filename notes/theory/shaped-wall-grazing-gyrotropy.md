# Grazing transport excludes a gyrotropic wall trace on the original guide

| Field | Value |
|---|---|
| ID | N-354 |
| Kind | Finite-interval and stationary obstructions from intrinsic transport on the material wall |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 normalized original harmonic guide and one-cell wall packet, N-285 operating gate, N-288 measured pressure floor, N-292 material incidence law, N-351 wall geometry and regularity |
| Dependency requirement | A classical specular trace including grazing momenta on the fixed wall, \(E=0\), tangent \(B=H\), vanishing kinetic source at grazing. On a positive time interval the trace of each pressure carrier is gyrotropic. For a stationary trace only its even part must be gyrotropic. The readout uses C4 with actual trace pressure and the N-292 material and mixture hypotheses. |
| Produces | On every sufficiently weak nominal vessel the interval wall trace is constant in time, wall position and direction on each momentum sphere. Its radial spectrum is species-dependent. Gross incidence at a qualifying operating time exceeds 104 MW/m² everywhere. The stationary even-part theorem also applies to gate-averaged even traces with matched odd endpoints and gives the same bound on gate-averaged incidence. |
| Status | Analytic proof for the sufficiently weak family. Its upper amplitude threshold is unevaluated. No angular hypothesis or derivative bound in an interior collar is required. |
| Lean evidence | `PlasmaLean.Design.GrazingWallGyrotropy` checks the two-sign grazing equations, the pitch and potential change, the Wronskian elimination, the diagonal helical identity and strict sign of its packet sum. `odd_trace_rate` and `matched_odd_gate` verify the parity and endpoint identities. The surface reduction, Fourier orthogonality and elliptic estimates for the original guide are given below. |
| Last updated | 11 December 2026 |

On the original shaped wall, even an arbitrarily short interval of exact gyrotropy of a classical source-free wall trace forces the distribution at the wall to be radial. The proof uses only tangent momenta in the boundary equation. Particles at grazing incidence therefore test a preparation even when the normal derivative of the distribution is unknown and its angular dependence changes immediately upon entering the gas. A separate stationary conclusion allows unrestricted odd angular components. [Original harmonic wall](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [One-time collar test](shaped-wall-gyrotropic-wall-compatibility.md)

## Intrinsic transport of grazing momenta

Fix the stationary wall \(W=\partial\Omega\), outward normal \(n\), and \(b=H/|H|\), with nonzero tangent harmonic \(H\). Let \(\tau\) be the unit wall tangent normal to \(b\). Write \(r=|p|>0\) for the mechanical momentum radius, \(D=m\gamma(r)>0\), \(S=|H|\) and \(s=p\cdot b\). Assume the particle transport equation extends to grazing with \(C^1\) gas-side traces in time, space and momentum. At \(p\cdot n=0\), specularity gives \(\partial_{p_n}f=0\). The magnetic force is normal to \(W\) for tangent \(p,H\), so its term vanishes there. An arbitrary normal electric field at these points also vanishes from this test.

To evaluate streaming, parallel-transport a tangent momentum \(p\) along the wall in direction \(p\), using its intrinsic metric. The difference between this derivative and the derivative at fixed ambient momentum is purely normal in momentum and makes zero contribution. The spatial normal velocity also vanishes. Thus the wall restriction on the tangent momentum bundle satisfies \(D\partial_t f+L f=0\), where \(L\) differentiates along the intrinsic geodesic with initial velocity \(p\). This is a boundary identity evaluated at an instant. It does not require a finite segment of a volume particle trajectory to run along the wall.

Suppose the boundary trace has the form \(F(t,x,r,s)\) for \(t\) in a positive open interval. This is gyrotropy only at \(W\); all spatial normal derivatives can have arbitrary angular dependence. For a tangent momentum \(p=sb+u\tau\), \(u=\pm\sqrt{r^2-s^2}\), set
\[
 \kappa=\langle\nabla_b^W b,\tau\rangle,\qquad
 q=\langle\nabla_\tau^W b,\tau\rangle=\operatorname{div}_W b .
\]
The derivative of \(s\) along an intrinsic wall geodesic is \(s u\kappa+u^2 q\). Writing the two grazing equations at the same \(r,s\) and taking their difference and average gives
\[
 F_\tau+s\kappa F_s=0,\qquad
 D F_t+s F_b+(r^2-s^2)q F_s=0. \tag{1}
\]
The spatial derivatives here hold \(r,s\) fixed. The sum and difference use \(-r<s<r\); grazing directions parallel to \(b\) follow by continuity.

The harmonic period form restricted to \(W\) is locally \(d\phi\). With the N-220 normalization \(H=\nabla^W\phi=S b\), so \(\kappa=\tau(\log S)\) by symmetry of the surface Hessian. Define \(z=s/S\). At fixed \(z\) the first equation in (1) gives a vanishing derivative along the potential levels. In a neighborhood of any admissible \((x,z)\), \(F=G(t,\phi,r,z)\). This step only uses local connected components. A high-pitch level need not cover an entire potential circle.

Let \(d=\operatorname{div}_W H=bS+S q\). Substituting the new coordinates into the second equation of (1) gives
\[
 D G_t+z V G_\phi+A G_z=0,\qquad
 V=S^2,\qquad A=r^2q/S-z^2d . \tag{2}
\]
The original meridional angle \(\theta\) and the circle-valued harmonic potential \(\phi\) give analytic wall coordinates since \(\partial_\sigma\phi=1+O(\epsilon)>0\). In the following, \(\partial_\theta\) holds \(\phi\) fixed. For each fixed \(t,\phi,r,z\), the three unknown derivatives in (2) are constant over its local transverse arc. Differentiate (2) twice in \(\theta\), applying derivatives only to its geometric coefficients. Thus \(C^1\) regularity of \(G\) suffices. Where \(z\ne0\) and
\[
 \mathcal W=V_\theta A_{\theta\theta}-V_{\theta\theta}A_\theta\ne0, \tag{3}
\]
the resulting two linear equations give \(G_\phi=G_z=0\), and (2) gives \(G_t=0\).

## The signed Fourier test on the physical Neumann wall

Use dimensionless minor-length and normalized field units for the geometry, so \(S=1\) at \(\epsilon=0\). Formula (3) defines an analytic function on the entire connected \(W\times\mathbb R_z\) for each fixed \(r>0\): its momentum dependence is merely polynomial. We may test nontriviality at the geometric argument \(z=r\) without imposing a transport equation there. This avoids differentiating inaccessible kinetic data when \(rS>r\).

The N-220 wall is \(r_{\rm wall}=1+\epsilon h+\epsilon^2 k\), its bend is \(O(\epsilon^2)\), and its true Neumann potential is \(\phi=\sigma+\epsilon f+O(\epsilon^2)\) restricted to the wall. With \(f\) and its untilded partial derivatives evaluated on the unit reference wall, these imply
\[
 S=1+\epsilon f_\sigma+O(\epsilon^2),\quad
 q=O(\epsilon),\quad bS=\epsilon f_{\sigma\sigma}+O(\epsilon^2).
\]
At \(z=r\), cancellation in \(A=r^2[(S^{-1}-S)q-bS]\) gives \(A=-r^2\epsilon f_{\sigma\sigma}+O(r^2\epsilon^2)\). The analogous expansion of \(V\) is \(1+2\epsilon f_\sigma+O(\epsilon^2)\). The errors hold with the two transverse derivatives needed for (3). Indeed the seed and the finite-mode boundary are smooth with every fixed-order residual \(O(\epsilon^3)\) in the one-cell Neumann correction. Smooth boundary estimates after uniform fixed-cell flattening preserve every finite derivative order used here. Replacing \(\sigma\) by the genuine potential coordinate \(\phi\) changes these first-order terms by \(O(\epsilon^2)\) in the same norms. [N-220 seed, residuals and one-cell correction](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Boundary regularity used for the physical wall](shaped-wall-gyrotropic-wall-compatibility.md)

Write \(a_{j\nu}=u_{j\nu}(1)\) for the **actual signed** coefficient of \(\sin(j\theta-\nu\sigma)\) in the first-order potential at the wall. In \((\theta,\phi)\), the first-order coefficients of \(V\) and \(A\) for that mode are
\[
 (-2\nu a_{j\nu})\cos(j\theta-\nu\phi),\qquad
 (r^2\nu^2 a_{j\nu})\sin(j\theta-\nu\phi).
\]
The contribution of the same mode to (3), divided by \(\epsilon^2\), is the constant \(-2r^2 j^3\nu^3 a_{j\nu}^2\). Cross terms integrate to zero in normalized flat parameter measure over a cell because all packet wave vectors \((j,-\nu)\) are distinct and none is another's negative. Consequently
\[
 \left\langle\mathcal W(\cdot,r)\right\rangle_{\theta,\phi}
 =-2r^2\epsilon^2\sum_{j,\nu}j^3\nu^3 a_{j\nu}^2
      +O(r^2\epsilon^3)<0
\]
for every sufficiently small positive \(\epsilon\). The same amplitude threshold works at all \(r>0\) by the displayed \(r^2\) factor. For example the original \((2,2)\) mode alone gives \(128a_{22}^2>17860\). In the N-220 computations directory, the outward-rounded certificate for this last inequality is as follows. [Packet certificate](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Original interval arithmetic](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py)

~~~python
from fractions import Fraction
import finite_packet as packet

f, _ = packet.device_coefficients()
U, _ = packet.radial_values(2, 2, Fraction(1))
diagonal = (f[2, 2] * U).square().times_nonnegative_integer(128)
assert 17860 * packet.SCALE < diagonal.lo
~~~

Analyticity now makes \(\mathcal W\ne0\) dense, also after restriction to the open physical pitch region \(|z|S(x)<r\). The same holds with \(z=0\) removed. The vanishing local first derivatives of the \(C^1\) distribution therefore extend throughout this region, which is connected since each pitch fiber contains zero. At a given energy the trace is constant in \(t,x,s\); every interior pitch has a grazing representative. Gyrotropy of the full boundary trace identifies each nongrazing direction with such a representative. At \(|s|=r\) use continuity. Neither geodesic ergodicity nor analyticity of the kinetic distribution is needed. [Analytic zero-set theorem](https://arxiv.org/abs/1512.07276)

## Stationarity, admissible sources and the material readout

For a stationary wall trace the geodesic operator anticommutes with \(p\mapsto-p\). A source-free grazing trace therefore has separately geodesic-invariant even and odd parts. If only the full even part \(f^+(x,p)=[f(x,p)+f(x,-p)]/2\) is gyrotropic at the boundary, the proof forces \(f^+\) to be a spatially constant radial function there. All raw kinetic stresses depend only on this even part. Under specularity the one-way incident energy also equals one half the integral of \(K|v_n|f\) over all momenta, which depends only on \(f^+\). This allows arbitrary stationary odd angular spectra compatible with the kinetic equation.

For the interval conclusion it suffices for the full kinetic source to vanish only at the grazing momenta. A broader case allows its grazing value to be \(C(t,\phi,r,z)\) independently of the sign of \(u\) and of the local transverse coordinate at fixed \(\phi,z\). Then (1)'s transverse equation is unchanged, and \(DC\) on the right of (2) drops out of both transverse derivatives. Wall isotropy and spatial constancy still follow, with \(\partial_t G=C\) at each energy. Ordinary rotation covariance of a collision operator alone does not supply this transverse-independence hypothesis.

Under the N-285 and N-288 operating core floors, the frozen curl-free guide and C4 make measured scalar pressure \(p=\operatorname{tr}\Pi/3\ge429000\) Pa spatially uniform at each required readout. The wall isotropy just proved identifies the normal stress with \(p\) when every participating pressure carrier meets the stated hypotheses. For the N-292 locally neutral D/T/e/fully stripped helium mixture, semiclassical electron occupation ceiling, and passive specular wall, this gives \(Q_{\rm gross}>104000000(p/429000)\ {\rm W\,m^{-2}}\) everywhere at those times. It excludes both a 600 W/m² peak and a same-time wall mean. A gate consisting of such readouts also fails the gate mean. The result permits nongyrotropic distributions and normal derivatives in the gas. It leaves angularly resolved wall traces, weak solutions without a grazing streaming trace, and unspecified grazing sources open. [Operating readouts](shaped-wall-protected-pulse-performance.md) · [Incidence from actual normal stress](shaped-wall-harmonic-pulse-wall-exclusion.md)

A straight periodic round cylinder with constant axial \(H\) admits every stationary \(F(K,p_\parallel)\) independent of position. In that case \(V\) is constant, \(q=d=0\) and (3) vanishes identically. The signed Fourier test identifies the geometric term which removes this freedom in the original tube.

## A gate-averaged test with matched endpoint odd traces

Suppose the same fixed guide and geometry apply over a gate \([t_0,t_1]\) of duration \(T>0\), with differentiable specular traces through grazing. For each species put \(f^\pm(t,x,p)=[f(t,x,p)\pm f(t,x,-p)]/2\) and define \(C^-\) by the same subtraction for its source. The distribution may have arbitrary instantaneous even and odd spectra. Full momentum reversal anticommutes with the wall geodesic operator. Subtracting the reversed transport equation and integrating at every tangent phase point gives
\[
 L\overline{f^+}=\frac{D}{T}\left[\int_{t_0}^{t_1} C^-(t)\,dt -
                   \big(f^-(t_1)-f^-(t_0)\big)\right],\qquad
 \overline{f^+}=T^{-1}\int_{t_0}^{t_1} f^+(t)\,dt.
\]
Here \(D\) is constant on the shell and the fixed smooth spatial transport derivative commutes with the finite time integral. Assume continuity of the needed first derivatives through the closed gate, or the corresponding integrability and differentiation-under-the-integral conditions.

If \(f^-(t_1)-f^-(t_0)=\int C^-dt\) pointwise on grazing phase space for each pressure carrier, its averaged even trace is geodesic-invariant. This includes identical endpoint odd traces with zero time-integrated odd grazing source, and exact periodic collisionless histories. If only \(\overline{f^+}\) on the **full** wall momentum space is gyrotropic, applying the stationary theorem yields a spatially uniform radial \(\overline{f^+}\). Matching just the endpoint total current or total particle momentum would supply fewer equations than this pointwise condition.

The averaged normal stress then equals the averaged kinetic trace pressure \(\bar p\) at the material. Assume this actual scalar pressure has the common gas-side trace from C4 over the gate and its core mean is at least 429000 Pa. Pointwise core floors throughout the gate are one sufficient way to supply that mean. Under the N-292 material laws the time-averaged nonnegative distributions retain specularity, local neutrality, the mass-per-electron composition bound and the electron occupation ceiling. Their pressure and one-way incident power equal the time means of the measured **gross** moments, by linearity and the finite-moment assumption. Hence at each wall point \(\bar Q_{\rm gross}>104000000\,\bar p/429000\ {\rm W\,m^{-2}}\); integrating over fixed wall area gives the same bound on the complete spacetime mean. This conclusion directly tests a finite gate even when no instantaneous even distribution is gyrotropic. [Neutral-mixture wall moment inequality](shaped-wall-harmonic-pulse-wall-exclusion.md)
