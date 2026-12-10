# The Taylor coefficient changes sign at alignment on the N-220 pressure sheet

Use the N-236 pressure construction on an actual marked N-220 torus with limiting radius \(A\) and full-turn rotation \(\iota\in\{\sqrt2/8,\sqrt2/2\}\). Take the core field in the N-220 normalization. For every sufficiently small positive wall amplitude \(\epsilon\), then for every sufficiently small **accepted** positive pressure action \(t\) at that fixed device, there are collinear points with strictly negative and strictly positive outward Taylor coefficients. At selected negative points the ratio of absolute geodesic to absolute normal curvature of the common direction can be made arbitrarily small in these ordered limits. This result uses the analytic N-220/N-236 constructions at manuscript level. The coefficient bounds below use rational interval arithmetic.

## The exterior trace to first order in pressure

In physical-flow linearizing angles on one fixed torus, write the inner covector as \(\alpha\), its constant period representative as \(a\), and the accepted outer covector as \(\alpha+I_t\). The exact pressure Hamiltonian is \(K=\omega\cdot I+\tfrac12 I^TG^{-1}I\), with \([I_t]=t[a]\). The graph family has a smooth extension in the action with values in \(C^k\) of the angles for every fixed \(k\). Indeed Proposition 4.2 of Eliasson–Fayad–Krikorian gives an angle-analytic, parameter-smooth generating function, and Corollaries 4.3–4.4 give the smooth frequency selection and the invariant graphs at admitted frequencies. Composing with the finite normal-form transformation and inverting the base projection preserve smooth dependence. The extended graphs are closed and have the prescribed periods by exact symplecticity. [EFK, §4.2](https://arxiv.org/pdf/1311.7334#page=17) · [N-236 action selection](moving-sheet-extension.md)

Differentiate the constant-energy equation along accepted \(t\downarrow0\). One can subtract its value at a fixed base angle before taking the difference quotient, avoiding any differentiation of a Cantor set. This gives \(\omega\cdot I'_0=\mathrm{constant}\). Since \(I'_0=a+du\) and the irrational flow is dense, periodicity forces \(du=0\). Consequently \(I_t/t\to a\) in \(C^1\), and \(\alpha\wedge(\alpha+I_t)/t\to\alpha\wedge a\). In physical coordinates denote this same closed covector \(a\) by \(b_\epsilon\). It has the core periods, and \(b_\epsilon(H)=c_\epsilon\) is constant. These properties characterize it by the same density argument. The norm constants at this step can depend on the entire fixed device.

## The full-turn clock locates the alignment curve

Use cell length \(2\pi\), \(\kappa=1/N\), \(N=\lceil L/\epsilon^2\rceil\), transverse Cartesian position \(X=(x,y)\) and clock \(s\). The physical metric is \(dX^2+(1+\kappa x)^2ds^2\). The potential is \(s+\epsilon f+\epsilon^2 g+O(\epsilon^3)\) in fixed cell norms on interior collars, modulo a constant. For a field trajectory starting at \(X\),
\[
 X(s)=X+\epsilon Z(s)+O(\epsilon^2),\qquad
 Z(s)=\int_0^s\nabla_\perp f(X,v)\,dv,\qquad Z(0)=Z(2\pi)=0.
\]
Its physical flow time increment is \(dT/ds=(1+\kappa x(s))^2/\partial_s\Phi(X(s),s)\). Expansion and integration over a single cell give
\[
 T_{\rm cell}(X)=2\pi[1+\epsilon^2D(r)+2\kappa x]+O_{C^k}(\epsilon^3),
 \qquad D(r)=\langle f_s^2+|\nabla_\perp f|^2\rangle_s .
\]
Here \(g_s\) and \(f_s\) have zero cell average. The trajectory correction \(-\int\nabla_\perp f_s\cdot Z=\int|\nabla_\perp f|^2\) follows by integration by parts with the two zero endpoints. Every longitudinal frequency in \(f\) carries just one helicity, so the displayed \(D\) depends only on \(r\). The bending term \(2\kappa x\) survives the sum over all \(N\) cells.

Let \(K_\epsilon(u)\) parametrize the section at \(s=0\) in the rotation conjugacy of the full return, with \(u\) in radians. Fix the angle origin so \(K_\epsilon(u)\to (A\cos u,A\sin u)\) in any predetermined finite norm. This is the fixed-frequency a posteriori invariant-circle theorem applied to the approximate parametrization of the round circle: in flux coordinates the full return converges in higher fixed norms to the twist map having this parametrization, with nonzero limiting shear. Take sufficiently many derivatives at the start. The one-cell return preserves the same circle: its image has the same magnetic area; any disjoint image enclosing the same central point would be strictly nested; intersection and minimality under the full return imply equality. It commutes with the irrational rotation and so acts by a rotation on \(u\). Its physical lift is \(u\mapsto u+2\pi\iota/N\), since its \(N\)th iterate has rotation number \(\iota\) in the specified full-turn lift. [N-220, §3](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Invariant-circle theorem and estimates](https://empslocal.ex.ac.uk/people/staff/mag208/publications/GdlL07.pdf)

For an explicit regularity budget in that theorem, choose their Diophantine exponent \(\sigma=2\), input \(\ell=21.5\), intermediate exponent \(17.5\), and output norm \(C^6\). In their estimate (81) the initial circle error \(E\) tends to zero in \(C^0\) with uniformly bounded higher norms; the inverse averaged torsion and the coordinate-change norms are bounded. Take their smoothing scale \(\rho_1=E^{1/20}\) for \(E>0\). Then \(E\rho_1^{-9}\to0\) in (81), while the two terms in the \(C^6\) estimate are proportional to \(\rho_1^{6.5}\) and \(E\rho_1^{-10}\). The exact case \(E=0\) uses the initial parametrization. This gives the required convergence without a uniform complex strip for the full return maps.

Write \(d=2\pi\iota\). The physical full-return time \(T_N(u)\) is the sum of \(T_{\rm cell}(K_\epsilon(u+jd/N))\) for \(0\le j<N\). The \(D\)-term tends to an angular constant because \(N\epsilon^2\to L\) and \(r\to A\) in the chosen norm. The sum of cell errors is \(O(N\epsilon^3)=O(\epsilon)\). The cosine Riemann sum, with its angular derivatives, therefore gives
\[
 T_N(u)-\overline T_N
 \longrightarrow \frac{4\pi A}{d}\big[\sin(u+d)-\sin u\big].
\]
The mean is \(2\pi N+O(1)\). Write \(q_\epsilon(u)\) for a primitive of \(K_\epsilon^*b_\epsilon\), normalized to have zero mean. It is periodic because the section is meridional. Advancing the full circuit increases a longitudinal primitive by \(2\pi N\), so
\[
 q_\epsilon(u+d)-q_\epsilon(u)
     =c_\epsilon T_N(u)-2\pi N,\qquad c_\epsilon=2\pi N/\overline T_N\to1 .
\]
The inverse difference operator on zero-mean functions loses a fixed finite number of derivatives uniformly in \(\epsilon\). Indeed its multiplier is \(1/(e^{imd}-1)\), bounded by \(C|m|\) for the fixed bounded-type \(\iota\). Taking, for example, convergence of the right-hand side in \(C^6\) gives convergence in \(C^2\) of the zero-mean solutions. Thus \(q'_\epsilon\to(2A/\iota)\cos u\) in \(C^1\). Dropping the bending term from the one-cell roof would miss this order-one angular derivative.

In the first suspended cell use coordinates \((u,s)\) obtained by starting from \(K_\epsilon(u)\) and following the field to clock \(s\). The meridional angle there tends to \(u\) in fixed norms. A primitive of \(b_\epsilon\) in this chart is \(q_\epsilon(u)+c_\epsilon T(u,s)\), where the partial-cell time is \(s+O_{C^k}(\epsilon)\) uniformly for \(0\le s\le2\pi\). A primitive of \(\alpha\) is the actual magnetic potential \(s+O_{C^k}(\epsilon)\). Hence the \(du\wedge ds\) coefficient of \(\alpha\wedge b_\epsilon\) tends in \(C^1\) on this cell to
\[
                          -\frac{2A}{\iota}\cos u .
\]
Converting covectors to vectors multiplies their signed determinant by a smooth nonvanishing area factor. The simple zero at \(u=\pi/2\) persists for the true \(\alpha\wedge(\alpha+I_t)\), divided by \(t>0\), by the ordered \(C^1\) convergence. On any specified compact range of \(s\) one obtains a graph \(u_{\epsilon,t}(s)\) as close to \(\pi/2\) as desired, first restricting \(\epsilon\) and then \(t\). Thus this argument locates alignment on a specified axial section. No derivative of the magnetic KAM torus with respect to \(\epsilon\) is used.

The same trace occurs in every cell. To see uniqueness for an accepted graph, write any second exact trace with the same periods as \(\beta+dv\), where \(\beta=\alpha+I_t\). Their constant energies agree by evaluating at an extremum of \(v\). Subtraction gives \(dv(\beta^\sharp)=-|dv|^2/2\). The accepted trace flow is conjugate to a linear torus flow and has a full-support invariant probability measure. Integration gives \(dv=0\) everywhere. The one-cell isometry preserves the metric, core field and marking, hence gives a second solution with the same periods and must preserve \(\beta\). This repeats the adverse point in all \(N\) cells regardless of the mechanics chosen to supply the outer winding.

## The two curvatures on the physical sheet

With unit core tangent \(h=H/|H|\), the curvature vector is \(D_hh=\nabla_\perp\log|H|\) for a vacuum. In the last formula the projection is now orthogonal to \(h\). The physical field strength is \(1+\epsilon f_s+O_{C^1}(\epsilon^2)\); \(h\) tends to the axial unit vector and the outward surface normal tends to \(e_r\). Thus at the located collinear points the normal curvature divided by \(\epsilon\) tends to \(f_{rs}(A,\pi/2,s)\). The absolute geodesic curvature divided by \(\epsilon\) tends to \(|f_{\theta s}(A,\pi/2,s)|/A\). These use the derivative of the actual strength on the filled collar, independently of any order-\(\epsilon\) change of mean radius of the sheet.

For \(f=\sum u_{jn}(r)\sin(j\theta-ns)\), compute \(f_{rs}=-\sum n u'_{jn}\cos(j\theta-ns)\). At \(s=\pi/2\) or \(3\pi/2\), every sine in \(f_{\theta s}=\sum jn u_{jn}\sin(j\theta-ns)\) vanishes exactly by matching \(j,n\) parity. The following open intervals enclose \(f_{rs}\) at \(\theta=\pi/2\).

| Surface | \(s=\pi/2\) | \(s=3\pi/2\) | \(s=\pi/4\) |
|---|---:|---:|---:|
| Inner marked torus | \((-2437128,-2437127)\) | \((-13294906,-13294905)\) | \((87776,87777)\) |
| Outer N-236 sheet | \((-6057831,-6057830)\) | \((-30171120,-30171119)\) | \((281038,281039)\) |

For reproducibility, use the functions \(\texttt{radius}\) and \(\texttt{radial}\) in the original shell checker with \((4727775906,8)\) and \((5216421740,2)\), respectively, and the signed first dictionary from \(\texttt{device_coefficients()}\). Sum \(-n c_{jn}\partial_r U_j(n,A)\) times the exact cosine at each indicated angle. The quarter-period cosines are integers. For the eighth-period cosines enclose \(\sqrt2/2\) by \([707106781,707106782]/10^9\), verified by squaring. The Bessel interval bounds already include their infinite tails. The sign change also follows independently of the last column since \(f_{rs}(A,\pi/2,\cdot)\) has zero mean and takes strictly negative values. [Radius and interval evaluator](computations/shell_pressure_rank.py) · [Signed N-220 packet](../2026-12-09-shaped-wall/computations/finite_packet.py)

At alignment the outward Taylor coefficient equals \(2\Delta p\,\kappa_n\). At the outer sheet's \(s=3\pi/2\) section, for every \(\eta>0\) one can take \(\epsilon\) sufficiently small and then \(t\) sufficiently small among accepted actions so that \(\kappa_n<-30{,}000{,}000\,\epsilon\) and \(|\kappa_g|<\eta|\kappa_n|\) at an actual aligned point. Units of curvature refer to the unit minor-radius normalization. With \(B_+=kH\) there, \(k^2=1+2\mu_0\Delta p/|H|^2>1\), so taking \(\eta<1\) also gives \(\kappa_n+|\kappa_g|/|k|<0\). At \(s=\pi/4\) the same device and pressure have an aligned point of the opposite Taylor sign. The strict adverse point meets the sign and collinearity conditions of Trakhinin's frozen linearized criterion under its plasma model. A dynamical conclusion for the whole device requires the corresponding global operator or energy argument. The allowable \(\epsilon,t\) thresholds and physical-time growth rate are unquantified. [Taylor sign and source conventions](sheet-alignment.md)
