# A magnetic axis and a low-transform inner region of the shaped vacuum field

| Field | Value |
|---|---|
| ID | N-391 |
| Kind | Return-map continuation, elliptic magnetic axis and a restriction on the radial extent of C1 |
| Addresses | G-1, G-2, G-11, Q-21, Q-39 |
| Depends on | N-220 filled vacuum field, repeated-cell return expansion, exact Fourier–Bessel packet and annular KAM construction |
| Requires | The original degree-five N-220 vacuum solution with \(L=2^{-37}\), sufficiently small positive wall amplitude, and the untwisted circular framing. Winding is about the actual central field line in each meridional plane. |
| Produces | A locally unique, stable elliptic magnetic axis, an additional embedded invariant torus of transform \(5\sqrt2/64\), and a bound below \(1/8\) on every asymptotic field-line winding in an invariant solid torus containing over 20% of the gas volume. |
| Status | Manuscript application of the Cartesian Neumann-return expansion and invariant-circle theorems. Exact rational checks of the packet numbers. Lean checks the modal coefficient algebra, return-angle comparison, iterate and volume bounds, and the obstruction in the native C1 predicate. |
| Last updated | 11 December 2026 |

The two originally marked surfaces have transforms \(\sqrt2/8\) and \(\sqrt2/2\). The same vacuum field has an elliptic magnetic axis whose limiting linearized transform is about **0.00004396746 turns per circuit**. A third magnetic torus inside the two marks encloses over **one fifth of the whole vessel**. Every field line in this solid torus away from its axis advances by less than 0.12 poloidal turns per full toroidal circuit in the sense below. Thus a \(1/8\) lower bound on the two marked surfaces can coexist with lower winding throughout a substantial part of the 15 keV core. C1 allows the surface set to be specified. Adding the third surface to that set makes the \(1/8\) condition false. The calculation concerns the filled harmonic field itself. [N-220 original construction](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Normative C1 surface predicate](../../PlasmaLean/Theory/Contract/StellaratorContract.lean)

## The return at the center of the disk

Use \(z=x+iy\) in the meridional disk, in units with minor radius one. The section maps \(F_{\epsilon,\tau}\) run from azimuth zero to fraction \(\tau\) of one complete physical circuit, \(0\le\tau\le1\). For every fixed disk \(|z|\le r_1<1\) and every fixed finite \(k\), the comparison is
\[
 F_{\epsilon,\tau}(z)
 =G_\tau(z)+O_{r_1,k,L}(\epsilon)\quad\text{in }C^k,\qquad
 G_\tau(z)=e^{2\pi i\tau L\Omega(|z|)}z .
\]
Here \(\Omega\) is the sum of the squared-amplitude contributions in N-220. To include the center, do the one-cell ODE expansion in Cartesian coordinates, where the Bessel packet and its field derivatives are smooth on a slightly larger disk. Its leading drift on the punctured disk is \(iz\Omega(|z|)\). The series below show that this expression extends smoothly across zero, so the Cartesian identity extends there with all fixed derivatives. The one-cell error is \(O(\epsilon^3)\). The \(N=\lceil L\epsilon^{-2}\rceil\) steps on the larger disk accumulate \(O_L(\epsilon)\) by the same differentiated discrete Grönwall estimate. Their trajectories stay in the larger disk by the zeroth-order estimate and continuation. Partial cells add \(O(\epsilon)\) in \(C^k\). The comparison uses the fixed-cell elliptic estimate for the original period-normalized Euclidean Neumann field. [One-cell derivation and uniform estimates](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Harmonic Poincaré maps under shape variation](https://arxiv.org/abs/2406.08178)

Let \(I=|z|^2/2\). For one angular mode of index \(j\), longitudinal frequency \(n>0\) and actual signed amplitude \(c_{jn}\), put \(u=c_{jn}2^jj!I_j(nr)/n^j\). N-220 obtained
\[
 \Omega_{jn}
 =\frac{j}{2n}\left[n^2(u/r)^2+\big((u/r)'\big)^2+
 (j^2-1)(u/r^2)^2\right].
\]
For \(j=1\), \(u=c_{1n}r(1+n^2r^2/8+O(r^4))\); for \(j=2\), \(u=c_{2n}r^2(1+n^2r^2/12+O(r^4))\). Both give convergent series in \(I\) for the rotation. Their contributions at the axis and to its action derivative are
\[
\begin{array}{c|cc}
j& \Omega_{jn}(0)&\partial_I\Omega_{jn}(0)\\\hline
1& n c_{1n}^2/2&5 n^3 c_{1n}^2/16\\
2&4 c_{2n}^2/n&4n c_{2n}^2 .
\end{array}
\]
Every active mode contributes positively to both quantities. For the actual amplitudes the intervals are
\[
\begin{split}
 0.0000439674&<L\Omega(0)<0.0000439675,\\
 0.0054756520&<L\partial_I\Omega(0)<0.0054756521.
\end{split}
\]
The same rational arithmetic gives the following outward windows, in the unscaled \(\Omega\) units: at \(29/64\) the floor is \(14196226600\), and at \(117/256\) it is \(15781467466\). The upper bounds are the respective floors plus one. The following replay uses the unchanged N-220 checker from its own directory. [Exact packet linear systems](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py)

~~~python
from fractions import Fraction as Q
from finite_packet import Interval, LENGTH, SCALE, averaged_twist, device_coefficients

packet, _ = device_coefficients()
a = b = Interval(0, 0)
for (j, n), coefficient in packet.items():
    weights = (Q(n, 2), Q(5*n**3, 16)) if j == 1 else (Q(4, n), Q(4*n))
    axis, shear = (Interval.from_rationals(x, x) for x in weights)
    a += coefficient.square() * axis
    b += coefficient.square() * shear
for value, lo in ((a, 439674), (b, 54756520)):
    assert lo < 10**10 * LENGTH * value.lo / SCALE
    assert 10**10 * LENGTH * value.hi / SCALE < lo + 1
for r, lo in ((Q(29, 64), 14196226600), (Q(117, 256), 15781467466)):
    v = averaged_twist(packet, r)
    assert lo*SCALE < v.lo <= v.hi < (lo+1)*SCALE
~~~

## Continue a stable magnetic axis

The derivative of \(G_1-\mathrm{id}\) at zero is a rotation by \(2\pi L\Omega(0)\) minus the identity, hence invertible. A sufficiently small disk and the \(C^1\) return comparison give a unique zero \(a_\epsilon=O(\epsilon)\) of \(F_{\epsilon,1}-\mathrm{id}\) in that disk. For example, multiply the displacement by the inverse limiting derivative and subtract it from the identity to obtain a strict contraction taking a fixed small closed disk into itself. This argument works separately at each \(\epsilon\) across jumps of the integer \(N\). The one-cell map commutes with its \(N\)-th iterate and moves \(a_\epsilon\) into the uniqueness neighborhood. It therefore fixes \(a_\epsilon\). The partial return estimate gives \(\sup_\tau |F_{\epsilon,\tau}(a_\epsilon)|=O(\epsilon)\). Suspending the point gives an embedded closed magnetic axis, repeating its transverse geometry in every cell.

The full return preserves a positive smooth flux density \(1+O(\epsilon)\). A local area-flattening chart, centered at the fixed point and converging smoothly to the identity, makes the map symplectic. Its derivative converges to the limiting rotation. The strict trace bounds \(-2<2\cos(2\pi L\Omega(0))<2\) therefore imply ellipticity on each sufficiently weak member. Its linearized rotation in the physical framing converges to \(L\Omega(0)\). In particular finite low-order resonances are absent: for all such members \(q\iota_{\rm axis}\) lies strictly between zero and one for every \(1\le q\le1000\). The first Birkhoff twist coefficient is a continuous function of the third return jet on this nonresonant neighborhood, as follows by solving the finite quadratic and cubic normal-form equations. In the limiting Cartesian flux coordinates the coefficient of \(|z|^2\) in the angle is \(\pi L\partial_I\Omega(0)>0\). The coefficient stays nonzero on the actual axis. Moser's elliptic invariant-curve theorem gives invariant closed curves accumulating at that axis, and their suspended magnetic tori give nonlinear stability as a field-line orbit. This conclusion does not assert C3 plasma stability. [Normal form and twist criterion, Forni et al., §4.5](https://math.umd.edu/~wmg/AHL_2024__7__1099_0.pdf#page=13) · [Invariant curves around an elliptic point with nonzero first twist](https://www.maths.tcd.ie/EMIS/journals/EM/expmath/volumes/14/14.3/Kamphorst.pdf#page=3)

## The low-winding region has macroscopic volume

On the interval \(29/64<r<117/256\), the strictly increasing function \(L\Omega(r)\) crosses \(\beta=5\sqrt2/64\), with \(L\Omega(117/256)<0.115\). The crossing radius \(r_*\) is unique and has positive shear. The quadratic irrational \(\beta\) is Diophantine. For instance, \(2048p^2-25q^2\) is a nonzero integer for every \(q\ge1\); factoring this difference gives \(|q\beta-p|\ge1/(3000q)\) by treating \(|q\beta-p|\ge1\) separately. The same exact flux and twist-map theorem used on the two original collars gives an embedded invariant circle of rotation \(\beta\) tending to the circle \(r=r_*\). Its suspension remains a graph with \(r=r_*+o(1)\) at every azimuth by the intermediate \(C^1\) estimates. Thus it encloses the round tube \(r\le0.45\) on sufficiently weak members. The whole vessel fits inside \(r\le1.005\) in the same units. The exact round torus volume \(2\pi^2Rr^2\) proves a volume share above \(0.45^2/1.005^2>0.20\). Uniform physical dilation leaves this ratio unchanged. [Fixed prescription and invariant-circle inputs](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [KAM theorem used for the two original tori](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

For any initial location inside the new circle write \(z=a_\epsilon+v\), \(v\ne0\). On a disk slightly larger than the enclosed domain the derivative estimate, the smoothness of \(G_\tau\), and integration on the segment from \(0\) to \(v\) yield
\[
 \left|F_{\epsilon,\tau}(a_\epsilon+v)-F_{\epsilon,\tau}(a_\epsilon)
             -e^{2\pi i\tau L\Omega(|v|)}v\right|\le C\epsilon |v| .
\]
This relative estimate remains uniform arbitrarily close to the axis. Divide by the nonzero rotated vector. The quotient stays in a disk of radius \(C\epsilon\) about one throughout the full physical circuit, starts at one and has a continuous principal argument uniformly tending to zero. This determines the integer in the lift: the complete poloidal advance around the moving axis differs from \(L\Omega(|v|)\) by \(o(1)\) turns. It also identifies the lift for the linearized return by passage to tangent vectors. For sufficiently small amplitude, the physical advance on every full circuit beginning at section zero is therefore in \((0.00004,0.12)\) turns. Here \(|v|\le r_*+o(1)\), \(\Omega\) is increasing, and the lower margin comes from the positive axis value. The interior disk is invariant under the full return, which fixes its center field line. Summing the per-circuit inequalities bounds the lower and upper asymptotic windings in \([0.00004,0.12]\) for every other line in this region, including lines that have no rotation limit. Starting at a different azimuth adds bounded partial circuits. Orbits confined to this solid torus thus cannot attain the \(1/8\) lower rotation threshold about the central axis.

Both original marked graphs keep positive clearance from the axis. The reference may be moved from the geometric center to the true axis without changing their poloidal winding: the relative vector for the new reference divided by the old stays in a disk about one of radius \(O(\epsilon)\) at every azimuth. The correction to the lifted angle is bounded and periodic on the parametrizing torus. Their previously identified physical transforms and zero vacuum current persist. The family demonstrates the distinction between a lower transform on selected surfaces and one throughout the core. Field-line trapping in this interior region by itself supplies no thermal-particle loss estimate. An effective upper bound on \(\epsilon\) for these nonlinear assertions, a Lean formalization of the Neumann and KAM steps, and the complete five-clause operating witness remain open. [Lean return bounds and C1 implication](../../PlasmaLean/Design/VacuumReturn.lean)
