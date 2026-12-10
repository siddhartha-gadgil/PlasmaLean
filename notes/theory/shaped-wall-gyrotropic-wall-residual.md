# A finite wall area must carry a kinetic gyrotropy defect

| Field | Value |
|---|---|
| ID | N-352 |
| Kind | Quantitative necessary condition for specular kinetic evolution |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 one-cell harmonic guide, N-288 operating pressure, N-345 wall incidence and inertia, N-351 first specular compatibility |
| Produces | For every sufficiently weak nominal N-220 vessel, a wall-mean gross-power cap at a qualifying readout forces a transverse-stress separation or a lower bound on kinetic transport of the nongyrotropic distribution on more than 9.74% of physical wall area. |
| Lean evidence | PlasmaLean.Design.GyrotropicWallResidual proves the four-sign projection and its bound, pitch integration by parts, integrated residual bound, finite-mode supremum estimate, probability and overlap bounds, transfer through the shape remainder and pointwise dichotomy. |
| Status | Analytic necessary condition. The smallness threshold on the wall amplitude is qualitative. |
| Last updated | 11 December 2026 |

Let \(p=\operatorname{tr}P/3\) be the material-frame scalar pressure, \(\ell\) the physical minor length and \(\epsilon>0\) the N-220 shaping amplitude. Suppose the scalar equilibrium, species occupation and material assumptions below apply. On a subset of more than \(9.74\%\) of the original wall, a classical kinetic solution with gross wall-mean charged incidence at most \(600\,{\rm W\,m^{-2}}\) must satisfy at least one of
\[
 P_{\tau\tau}-P_{nn}\ \ge 0.9p,\qquad
 R\ \ge 1.305\times10^9 p\,\epsilon/\ell .
\]
Here \(n\) points across the wall, \(\tau\) is tangent and perpendicular to the harmonic guide, and \(R\) has units of pressure per length. It measures derivatives of the nongyrotropic distribution in the kinetic equation, including any specified source reflection defect. When \(p\ge429000\) Pa the second floor is at least \(5.59845\times10^{14}\epsilon/\ell\ {\rm Pa\,m^{-1}}\) for \(\ell\) measured in metres. The alternatives can hold on different parts of the subset. [First specular compatibility](shaped-wall-gyrotropic-wall-compatibility.md) · [Wall pressure and power](shaped-wall-kinetic-wall-impulse.md)

## An exact identity with four velocity probes

Fix a smooth wall point. Let \(H\) be the nonvanishing curl-free field tangent to the wall, and \(b=H/|H|\) its unit direction. Set \(\kappa=\langle\nabla_\tau b,n\rangle\) with either continuous choice of \(\tau\). For each kinetic species write \(\rho=|\mathbf p|,\ d=m\gamma,\ \mu=\mathbf p\cdot b/\rho\). Take the gyroaverage \(G(t,x,\rho,\mu)\) over rotations of \(\mathbf p\) around the local axis \(b(x)\) throughout a gas-side neighborhood, and set \(g=f-G\). Spatial differentiation of \(G\) includes rotation of \(b(x)\). Assume classical gas-side transport traces at nongrazing momenta, the time-differentiated specular trace at the fixed material wall, and sufficient angular regularity, decay and absolute integrability for the following moments. On each momentum shell absolute continuity in pitch with the integration by parts below suffices.

For \(0<\rho\), \(-1<\mu<1\), take the four momenta
\[
 \mathbf p_{\xi\eta}=\rho\mu\,b+\xi U\tau+\eta U n,\qquad
 U=\rho\sqrt{1-\mu^2}/\sqrt2,\qquad \xi,\eta=\pm1 .
\]
Write \(\mathcal D h=(h_{++}-h_{+-}-h_{-+}+h_{--})/4\), with all four evaluations at the same space-time point and shell. Let \(L=v\cdot\nabla_x+q(v\times H)\cdot\nabla_{\mathbf p}\), \(v=\mathbf p/d\), at the instant under consideration. The kinetic equation is \(\partial_t f+Lf=C\). Differentiating specularity implies \(\mathcal D(\partial_t f)=0\). Reflection-symmetric collision and source traces have \(\mathcal DC=0\). Otherwise retain this term as measured or modeled.

The term in \(LG\) containing the explicit spatial gradient at fixed \((\rho,\mu)\) is affine in the two signs. The Lorentz force has zero derivative of \(G\) along its momentum direction. The pitch-axis contribution is \(G_\mu\langle\nabla^{x}_{\mathbf p}b,\mathbf p\rangle/(\rho d)\), where the derivative acts on the spatial field. Curl-freeness of \(H\) gives \(\langle\nabla_n b,\tau\rangle=\langle\nabla_\tau b,n\rangle=\kappa\). The mixed term has coefficient \(2\kappa U^2\). Consequently
\[
 \kappa\,\frac{\rho}{d}(1-\mu^2)G_\mu
       =\mathcal D(C-Lg),\qquad
 |\mathcal D(C-Lg)|\le |\mathcal DC|+\max_{\xi,\eta}|Lg(\mathbf p_{\xi\eta})| .       \tag{1}
\]
A gyroaverage known just at the wall does not determine the gas-side normal derivative in \(Lg\).

Integrating over gyrophase gives \(p_G=p\) because the trace is radial in momentum, and \(P_{nn,G}=(P_{nn}+P_{\tau\tau})/2\) because the transverse plane rotates into itself. With the species index suppressed in each integral,
\[
\begin{aligned}
 p_G-P_{nn,G}
   &=\pi\sum_s\int_0^\infty\frac{\rho^4}{d}
         \int_{-1}^{1}(\mu^2-1/3)G\,d\mu\,d\rho\\
   &=\frac{\pi}{3}\sum_s\int_0^\infty\frac{\rho^4}{d}
         \int_{-1}^{1}\mu(1-\mu^2)G_\mu\,d\mu\,d\rho .
\end{aligned}
\]
The angular boundary term vanishes at both poles. With (1) one obtains an exact **signed** identity and a positive envelope,
\[
\begin{aligned}
 \kappa\left[p-\tfrac12(P_{nn}+P_{\tau\tau})\right]
   &=\frac{\pi}{3}\sum_s\int_0^\infty\rho^3
      \int_{-1}^{1}\mu\,\mathcal D(C-Lg)\,d\mu\,d\rho,\\
 R&=\frac{\pi}{3}\sum_s\int_0^\infty\rho^3
      \int_{-1}^{1}|\mu|\left(|\mathcal DC|+
      \max_{\xi,\eta}|Lg(\mathbf p_{\xi\eta})|\right)d\mu\,d\rho .
\end{aligned}                                                      \tag{2}
\]
Thus the magnitude of the left side is at most \(R\). For the measured normal-stress error \(A=|P_{nn,g}|=|P_{nn}-P_{\tau\tau}|/2\), a useful consequence is \(|\kappa||p-P_{nn}|\le|\kappa|A+R\). A small value of \(g\) alone allows large derivatives in \(R\). This test separates a measurable stress from a transport or source assumption.

## How much of the original wall is affected

Normalize the flat parameter-torus measure to one in the one-cell coordinates \((\theta,\sigma)\). The N-220 graph has \(r=1+\epsilon h+\epsilon^2 k\). The potential has first perturbation \(f=\sum u_{j\nu}(r)\sin(j\theta-\nu\sigma)\) with \(h_\sigma=f_r(1)\). The actual bend \(1/N\le 2^{37}\epsilon^2\) contributes at second order as \(\epsilon\) tends to zero. The N-351 boundary expansion yields uniformly
\[
 \ell\kappa=\epsilon F+O(\epsilon^2),\qquad
 F=h_{\theta\sigma}-f_\theta(1)
   =\sum_{j,\nu}a_{j\nu}\cos(j\theta-\nu\sigma),\quad
 a_{j\nu}=j[u'_{j\nu}(1)-u_{j\nu}(1)].
\]
There are 26 real cosines at distinct frequencies up to sign. The certified coefficient satisfies \(38<a_{2,2}<39\). Orthogonality gives \(L_2^2=\int F^2=\sum a_{j\nu}^2/2>38^2/2>26^2\). Cauchy–Schwarz gives \(F^2\le26\sum a_{j\nu}^2=52L_2^2\) pointwise. For \(A_0=\{|F|\ge L_2/2\}\) with coordinate area \(z\), split the mean of \(F^2/L_2^2\) to obtain \(1\le(1-z)/4+52z\), hence \(z\ge3/207\). This uses the actual finite packet; an isolated nonzero curvature value would give no specified area fraction. [N-220 packet certificate](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [N-351 boundary expansion and coefficient test](shaped-wall-gyrotropic-wall-compatibility.md)

For sufficiently small positive \(\epsilon\), take \(\|\ell\kappa-\epsilon F\|_\infty\le\epsilon\). Then \(\ell|\kappa|\ge12\epsilon\) everywhere on \(A_0\). The normalized physical surface area density relative to coordinate measure converges uniformly to 1 because the graph, its first derivatives and the metric converge uniformly to the round one-cell cylinder. Choose the same amplitude small enough that the density is at least \(0.99\). The physical area fraction of \(A_0\) is at least \(0.99(3/207)\). Repeating the cell and dilating the device preserve this fraction. [Original graph, metric and field](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

For the given packet one can certify the second and fourth moments of the full polynomial. With flat probability measure they obey
\[
  L_2>5.94\times10^9,\qquad
  \int F^4 <5.51 L_2^4 .
\]
To reproduce both inequalities, run the following from the N-220 computations directory. All products use the existing 384-bit outward-rounded intervals. In the complex Fourier basis each of the signed frequencies has coefficient \(a_{j\nu}/2\). Its square has coefficients given by discrete convolution. Parseval applied first to \(F\) and then to \(F^2\) gives both integrals, including coincident frequencies in the convolution. The lower and upper integers below include the factors 2 and 4 separately to avoid rounding small coefficients. [Interval arithmetic and certified radial functions](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py)

~~~python
from fractions import Fraction
from itertools import product
import finite_packet as packet

table, _ = packet.device_coefficients()
signed = {}
for (j, n), amplitude in table.items():
    u, du = packet.radial_values(j, n, Fraction(1))
    a = (amplitude * (du - u)).times_nonnegative_integer(j)
    signed[j, -n] = signed[-j, n] = a
square = {}
for ((j, n), a), ((k, m), b) in product(signed.items(), repeat=2):
    freq = (j + k, n + m)
    square[freq] = square.get(freq, packet.Interval(0, 0)) + a * b
S = packet.SCALE
second = sum(a.magnitude_lower()**2 for a in signed.values())
fourth = sum(c.magnitude_upper()**2 for c in square.values())
assert len(signed) == 52 and second > 4 * S**2 * 5_940_000_000**2
assert 100 * fourth * S**2 < 551 * second**2
~~~

Set \(Y=F^2/L_2^2\). On \(A_0\), the square \((Y-7.35)^2\ge0\) bounds \(14.7Y\le Y^2+7.35^2\). On the complement \(14.7Y\le3.675\). Integrating the common bound \(14.7Y\le Y^2+7.35^2{\bf1}_{A_0}+3.675\) gives \(z>(14.7-5.51-3.675)/7.35^2>0.102\). This is a second-moment lower-tail estimate for \(Y\). The curvature bound on the same set improves to \(\ell|\kappa|\ge (L_2/2-1)\epsilon>2.9\times10^9\epsilon\), and its physical area fraction exceeds \(0.99(0.102)\). The factor \(\epsilon/\ell\) is essential when using these large coefficients.

## Gross power, normal stress and the finite-pulse reading

At the readout assume the original harmonic field, scalar force balance with the raw kinetic trace pressure, and a core that supplies \(p\ge429000\) Pa. These conditions make \(p\) spatially uniform. Assume local neutrality, the spin-two semiclassical electron occupation ceiling, a neutral D/T/e/fully stripped helium mixture or the same proved inertia envelope, and the specular material law of N-345. For physical wall-area mean gross incidence \(\overline Q\le600\ {\rm W\,m^{-2}}\), N-345 gives \(\overline{P_{nn}}<0.000323p<0.00035p\). Nonnegativity and Markov's inequality bound the area where \(P_{nn}>0.1p\) by \(0.0035\). Its complement intersects \(A_0\) on physical wall fraction at least \(0.99(3/207)-0.0035>0.0108\). No independence of the two sets is required. [N-345 incidence bound for arbitrary kinetic pressure tensors](shaped-wall-kinetic-wall-impulse.md) · [Core pressure floor](shaped-wall-burn-equilibrium-distance.md)

With the full packet the overlap exceeds \(0.99(0.102)-0.0035>0.0974\). On this intersection, if \(P_{\tau\tau}\ge p\), then \(P_{\tau\tau}-P_{nn}\ge0.9p\). If \(P_{\tau\tau}<p\), then \(p-(P_{nn}+P_{\tau\tau})/2\ge0.45p\), so (2) gives \(R\ge1.305\times10^9p\epsilon/\ell\). The single-coefficient proof gives \(R\ge5.4p\epsilon/\ell\) on its smaller guaranteed area. More generally a measured \(A\le\alpha p\) with \(0\le\alpha<0.9\) forces \(R\ge2.9\times10^9(0.9-\alpha)p\,\epsilon/\ell\) throughout the full-packet intersection where this additional reading holds.

If only the **whole gate** mean of \(Q\) is capped, assume (1)–(2) at almost every time, the fixed guide and geometry throughout, scalar \(p(t)>0\) spatially uniform and its gate mean at least \(429000\) Pa. N-345 gives \(\langle P_{nn}\rangle<0.00035\langle p\rangle\) over normalized physical area and time. Applying the overlap argument with probability weighted by \(p(t)/\langle p\rangle\) gives the same \(9.74\%\) lower bound in pressure-weighted wall area and time. This quantifier allows the affected set and the alternative it realizes to vary across the pulse. An unweighted time fraction requires additional bounds on \(p(t)\). Existence and stability for the unrestricted nongyrotropic candidate remain open.
