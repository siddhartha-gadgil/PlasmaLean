# The maximum size of a fuel-free region during pressure-matched ignition

| Field | Value |
| --- | --- |
| ID | N-385 |
| Kind | Sharp geometric obstruction and dual characterization of the pressure-transport tensor |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-379 shaped-vessel preparation, N-381 interior Maxwell comparison, N-383 staged pressure matching, N-384 velocity-moment and second-order ignition test |
| Requires | For the physical application, a common initial pressure and pressure rate, the passive initial fields and second-order interior traces of N-384. The geometric result uses a positive semidefinite tensor with a measured trace bound. |
| Produces | Sharp constants for a ball and a periodic slab, a curvature-corrected test on closed layers, and a necessary amount of spatially distributed pressure production even when fuel is present everywhere |
| Difficulty | The kinetic tensor can vary in all directions, including oscillations on scales shorter than the tested region. The proof uses its sign and speed moment without differentiating its eigenvectors. |
| Status | Manuscript proof of the distributional representation and geometric tests. Lean checks the dominated linear extension, radial integral, sharp comparison and attaining tensor, the curved-layer estimate and the physical margins. |
| Last updated | 11 December 2026 |

In the nominal model a tritium-free part of a pressure-matched launch cannot contain a ball of radius **\(2.00\times10^9\) m**. A complete fuel-free layer whose area varies by at most 10% and whose curvature meets the budget below must have half-thickness **below \(8.77\times10^8\) m**. These are bounds on the project’s large dilations. They do not rule out comparable fuel staging in a small device. On a region of arbitrary shape all the admissible kinetic velocity moments obey an explicit test involving only second derivatives of a scalar measurement. [Second-order kinetic comparison](shaped-wall-fuel-buffer-curvature.md) · [Companion Lean certificate](../../PlasmaLean/Design/FuelBufferGeometry.lean)

## What the geometry must supply

Let \(w_s=\boldsymbol p\cdot\boldsymbol v_s/3\), \(p_*=\sum_s\int w_s f_s\,d^3p=480652.9902\) Pa at ignition and
\[
 A_{ij}(x)=\sum_s\int w_s v_{s,i}v_{s,j} f_s(x,\boldsymbol p)\,d^3p .
\]
Positivity and \(|v_s|\le c\) give \(A\succeq0\) and \(\operatorname{tr}A\le M=c^2p_*\). The measured trace can replace this ceiling. In a tritium-free buffer N-384 identifies the second derivative of the transported scalar pressure with a local term plus \(\partial_i\partial_j A_{ij}\), summing over the coordinate indices. This formula uses the actual reversal-even launch, scalar pressure and passive Maxwell fields. Maintained scalar equilibrium must match the hot-core pressure derivative through second order on interior tests. Thus it requires \(\partial_i\partial_j A_{ij}=F\), where \(F\) is hot curvature minus local curvature, both in Pa/s². N-384 also treats a cold buffer with both fuels when the accepted launch reaction is absent and the incipient reaction source obeys its bound. The constant floor \(F\ge C\) can differ among the rate choices. [Kinetic moment and field hypotheses](shaped-wall-fuel-buffer-curvature.md)

### A criterion on arbitrary open regions

On an open gas region \(U\subset\mathbb R^3\), let \(M(x)\) be bounded, nonnegative and measurable. For a real symmetric matrix \(Z\), put \(h(Z)=\max(0,\lambda_{\max}(Z))\). A distribution \(F\) on \(U\) equals \(\sum_{ij}\partial_i\partial_jA_{ij}\) for some measurable \(A\succeq0\) with \(\operatorname{tr}A\le M(x)\) almost everywhere **if and only if**
\[
 \langle F,\phi\rangle\ \le\ \int_U M(x)h(D^2\phi(x))\,dx
 \quad\text{for every real }\phi\in C_c^\infty(U).                          \tag{1}
\]
In particular the tensor can be eliminated exactly from this relaxed moment test. Actual particle distributions are subject to additional transport equations.

To see necessity, the support function of \(\{P\succeq0:\operatorname{tr}P\le1\}\) in the Euclidean trace pairing is \(h\). Diagonalize \(Z\); its pairing is bounded by the largest positive eigenvalue times the trace budget. The zero matrix or a projection onto a maximal eigenvector attains the maximum. For sufficiency, \(D^2\phi\mapsto\langle F,\phi\rangle\) defines a linear functional on the test Hessians. A compactly supported smooth function extends by zero to \(\mathbb R^3\); if its Hessian vanishes it is affine everywhere, hence zero. The right side of (1) is a continuous sublinear functional on \(L^1(U;\mathrm{Sym}_3)\). The dominated Hahn–Banach theorem extends the functional to this entire space with the same one-sided bound. The bounds on it and its negative imply continuity, so componentwise \(L^1\) duality represents it by an \(L^\infty\) symmetric field \(A\). For a constant symmetric \(Z\), test with \(Z\mathbf1_E\) for every measurable \(E\) of finite measure. This gives \(A(x):Z\le M(x)h(Z)\) almost everywhere. Take a countable dense collection of \(Z\) and then pass to every \(Z\) by continuity. Choosing \(Z=-u\otimes u\) and \(Z=I\) gives positivity and the trace bound. Testing on \(D^2\phi\) identifies \(F\). Lean checks the range extension and equivalence at the linear-functional level. [Dominated Hahn–Banach theorem](https://www.math.uzh.ch/gorodnik/functional_analysis/lecture6.pdf) · [Mathlib extension theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Cone/Extension.html#exists_extension_of_le_sublinear)

### Sharp constant in a ball

Fix a ball of radius \(R\) in \(U\) and uniform cap \(M\). With \(r=|x-x_0|\), let \(\phi=(R-r)_+\). Inside the ball away from its centre, \(D^2\phi=-(I-n\otimes n)/r\) for \(n=(x-x_0)/r\). In three dimensions this is locally integrable and the centre adds no point mass, as is seen by integration by parts outside a ball of radius tending to zero. At \(r=R\) the outward derivative jumps from \(-1\) to zero, adding \(n\otimes n\) times surface measure. Consequently the positive cost of the Hessian is at most \(4\pi R^2M\). This argument needs no trace of a merely bounded \(A\) on a preselected sphere. First use a smaller closed ball in \(U\) and convolve its tent with a compact positive unit mollifier. Its interior negative matrix measure stays negative, and its positive part is bounded in the support-function integral by convolution of the boundary area measure. Then tend to the full radius. For \(F\ge C\) the result is
\[
 C\int\phi\,dx=C\,4\pi\int_0^R(R-r)r^2dr=C\,\pi R^4/3\le4\pi M R^2,
 \qquad C R^2\le12M.                                                       \tag{2}
\]
The equality on the left evaluates the comparison at the floor \(C\). For smooth \(A\), or for almost every radius by mollification/coarea when \(F\) is an ordinary bounded function, the sharper inequality reads \(CR^2/12\le\fint_{\partial B_R}n^\top A n\). Indeed integration against the tent subtracts \(\int_{B_R}(\operatorname{tr}A-n^\top A n)/r\) from the boundary radial moment. At \(R=10^9\) m and \(C=130000\), the pressure-weighted RMS radial speed on the test sphere exceeds \(1.50\times10^8\) m/s.

For \(C\ge0\) take \(A=C(x-x_0)\otimes(x-x_0)/12\). Its double divergence is \(C\): the three same-coordinate terms each contribute \(2C/12\), and the six other terms each contribute \(C/12\). Its trace is \(Cr^2/12\), so (2) is also sufficient for the tensor problem with constant forcing on the ball. It gives the infimum \(12/R^2\) of \(\int h(D^2\phi)\) over smooth signed compact tests of integral one, by the attaining stress and the mollified tents. An actual kinetic history realizing that rank-one stress would require separate evidence.

### A curved fuel-free layer

Measure signed distance \(s\) from a smooth closed starting surface **inside** the gas. Assume its complete parallel surfaces \(0\le s\le2w\) form a regular compact tube there, with \(\|D^2s\|_{\mathrm{op}}\le\kappa\). Write \(a_{\min},a_{\max}\) for positive lower and upper bounds on their area, \(\rho=a_{\max}/a_{\min}\). Test with \((w-|s-w|)_+\), extended by zero outside the layer. The positive jumps of its normal derivative at the two end faces contribute at most \(2Ma_{\max}\); the negative jump at the centre has nonpositive pairing. The ordinary Hessian term on either side is \(\pm D^2s\), costing at most \(2w\kappa M a_{\max}\) by the coarea formula. The integrated tent has mass at least \(a_{\min}w^2\). Mollification as above proves for arbitrary measurable bounded stresses that
\[
 Cw^2\le 2M\rho(1+\kappa w).                                               \tag{3}
\]
A regular signed distance is linear along the normals in its tubular neighborhood, and the curvatures here are those of its intermediate surfaces. [Tubular geometry and integration over closed surfaces](https://link.springer.com/article/10.1186/s40687-016-0053-1)

In a flat tangentially periodic slab, \(\rho=1,\kappa=0\) and \(A=(C/2)(s-w)^2 n\otimes n\) attains (3). For any actual smooth N-220 collar satisfying the tube conditions, dilation by \(D\) multiplies \(w\) by \(D\), divides \(\kappa\) by \(D\) and fixes \(\rho\). If the reference half-width is \(w_0\), (3) requires \(D^2\le 2M\rho(1+\kappa_0w_0)/(Cw_0^2)\). This conclusion applies to a complete shell without fitting a straight periodic strip into the bent device. It is unnecessary for that shell to follow a magnetic surface.

## Operating margins and distributed sources

Use the lower curvature requirements of N-384 for the actual common initial pressure; first-order mismatch already excludes a maintained launch. For the last row the rate is stationary in time and may vary in space. The matched slope forces \(\nu_{\rm cold}>0.35\,{\rm s}^{-1}\); the hot rate is at most \(2\,{\rm s}^{-1}\). [Rate and curvature bounds](shaped-wall-fuel-buffer-curvature.md)

| Common pressure-rate test | Floor \(C\), Pa/s² | Necessary ball radius | Necessary half-width with \(\rho\le1.1,\ \kappa w\le0.05\) |
| --- | ---: | ---: | ---: |
| Nominal common \(\nu=1\,{\rm s}^{-1}\) | 130000 | \(R<2.00\times10^9\) m | \(w<8.77\times10^8\) m |
| Any common constant \(\nu\) meeting the matched-slope test | 25000 | \(R<4.56\times10^9\) m | \(w<2.00\times10^9\) m |
| Stationary spatial rate with bounded hot rate and the specified cold source bound | 11800 | \(R<6.63\times10^9\) m | \(w<2.91\times10^9\) m |

An additional, distributed source can be tested even if no ball is entirely tritium-free. If the local curvature equation measured on the entire trial ball has \(\partial_i\partial_j A_{ij}=C-S(x)\), with integrable additional production \(S\) and constant \(C\ge130000\), the same tent gives
\[
 \frac{\int_{B_R}(R-r)S(x)\,dx}{\int_{B_R}(R-r)\,dx}
 \ge C-\frac{12M}{R^2}.
\]
At \(R=10^{10}\) m that source must supply a weighted mean **above 124800 Pa/s²**. The input refers to the actual local curvature terms in the evolving plasma, including any altered rates, fields or reaction derivatives. The result gives no pointwise tritium-density threshold without a relation between those densities and \(S\). Changes to the launch field, missing moment derivatives, or an inertial pressure law require their own kinetic force tests.

The eleven Lean theorems verify the dominated extension on Hessian ranges, the radial mass and trace inequality, the positive rank-one quadratic form, its trace and actual double derivative, the curved-shell inequality, the size limits and the distributed-source requirement. The passage from an extended functional to a tensor, the distributional tent and shell Hessians, and the physical identification of the forcing are manuscript arguments. [Lean checks](../../PlasmaLean/Design/FuelBufferGeometry.lean)
