# An axisymmetric pressure sheet cannot match a vacuum guide to the original wall

| Field | Value |
|---|---|
| ID | N-306 |
| Kind | Rigidity of a closed surface one-form and exclusion on the prescribed Fourier wall |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-220, N-229, N-294 |
| Dependency requirement | A smooth coaxial magnetic torus with an axisymmetric required exterior strength, a connected vacuum gap of positive clearance, and the actual positive embedded N-220 wall tangent to the field |
| Produces | An exact classification of smooth closed traces for a prescribed squared strength on a torus of revolution. On every admissible N-220 wall, the exterior field vanishes for all such sheets, with arbitrary magnetic periods. |
| Status | The surface argument, vacuum uniqueness and physical gap geometry are manuscript proofs. The interval computation below uses the original checked packet. Lean checks the orbit and integral comparisons, the weighted-cut sign and the pressure-jump implication. |
| Last updated | 11 December 2026 |

A surface current cannot connect an axisymmetric Grad–Shafranov core directly to a nonzero vacuum guide on the original N-220 wall when its free boundary is a torus of revolution about the device axis. This holds even if the outside field is allowed a different direction, and both of its circulation periods are free. The result covers **every positive amplitude for which the prescribed N-220 wall is an embedded positive radial graph**, including any accepted operating branch. A positive drop of scalar gas pressure from the core to the vacuum side is consequently impossible. The free sheet must have the usual equality of normal total stress, without an independently supported surface load. [Earlier smooth direct-matching result](shaped-wall-axisymmetric-core-matching.md) · [Lean reductions](../../PlasmaLean/Design/AxisymmetricSheetTrace.lean)

## A closed surface trace of prescribed speed

Use periodic meridional arclength \(s\) of period \(S\), azimuth \(\phi\) of period \(2\pi\), and metric \(ds^2+R(s)^2d\phi^2\), with \(R>0\). Let \(\beta=u\,ds+v\,d\phi\) be a \(C^1\) closed one-form satisfying
\[
 u^2+v^2/R^2=h(s)\ge0,\qquad \partial_s v=\partial_\phi u .
\]
Then **both components \(u,v\) are independent of \(\phi\)**. Let \(P,L\) be the meridian and longitude periods divided by \(S,2\pi\), respectively. Closedness makes these independent of the other angle, and \(\beta=P\,ds+L\,d\phi+d\psi\) for a periodic \(\psi\). Let \(a=\min_s R(s)\sqrt{h(s)}\). At a minimizing latitude \(|v|\le a\), hence its longitude mean obeys \(|L|\le a\).

**If \(|L|<a\)**, put \(b(s)=\sqrt{h(s)-L^2/R(s)^2}>0\) and choose \(t=PS/\int_0^S b\,ds\). The difference \(\beta-\beta_0=d\chi\) for \(\beta_0=t b\,ds+L\,d\phi\) has a periodic primitive. At a global maximum of \(\chi\) the two forms agree, and the prescribed norm forces \(t^2=1\). Hence \(\beta_0\) itself has the target norm everywhere. Subtract the two squared norms:
\[
 2\beta_0^\sharp\chi+|d\chi|^2=0,\qquad
 \beta_0^\sharp=t b\,\partial_s+(L/R^2)\partial_\phi .
\]
Integrating against \(b^{-1}ds\,d\phi\) kills the directional derivative by periodicity, one term in each angle. The remaining integral of a nonnegative continuous function against a strictly positive density vanishes. Thus \(\beta=\beta_0\). In particular the only allowed meridian periods are \(\pm\int b\,ds\).

**If \(|L|=a\)**, the previous density can be singular. Use a conserved quantity instead. Along the complete flow of \(\beta^\sharp=u\partial_s+(v/R^2)\partial_\phi\), the axial momentum \(\lambda=v\) is constant. In fact
\[
 \beta^\sharp v=u\,\partial_\phi u+(v/R^2)\partial_\phi v=\tfrac12\partial_\phi h=0 .
\]
Suppose \(|\lambda|>a\). The orbit cannot meet a minimizing latitude by the norm equation. Its lift in \(s\) remains in one interval of length \(S\), so \(F=P s+\psi(s,\phi)\) stays bounded along the orbit. Nevertheless
\[
 \dot F=h-L\lambda/R^2
        =u^2+\lambda(\lambda-L)/R^2
        \ge |\lambda|(|\lambda|-|L|)/(\max R)^2>0 .
\]
This contradicts boundedness in forward time. Thus \(|v|\le a\) everywhere, a bound valid also in the subcritical case. If \(L=a\), the continuous function \(a-v\) is nonnegative with zero integral along each longitude and vanishes there. The same argument with \(a+v\) covers \(L=-a\), including \(a=0\). Now \(v=L\) everywhere, and closedness gives \(\partial_\phi u=0\). The allowed critical traces have \(u(s)^2=h(s)-L^2/R(s)^2\) with a differentiable signed root. For instance a unique nondegenerate minimum of \(R^2h\) precludes a critical trace: its single quadratic zero requires \(u\) to change sign there, impossible on the circle. A root identically zero gives a purely azimuthal trace. [Classical axial momentum for geodesics of revolution](https://audin.pages.math.unistra.fr/livres/Audin_Integrability.pdf)

There is a local constructive counterpart. For analytic \(h,R\), analytic meridional profile, and any subcritical \(L\), the two displayed closed forms are analytic. On each surface chart prescribe their scalar primitives and zero normal derivative as Cauchy data for the Euclidean Laplace equation. The analytic surface is noncharacteristic for Laplace; on overlaps the solutions differ by constants by local uniqueness. Their gradients glue on a collar of positive width by compactness. The construction retains both possible periods and supplies local axisymmetric vacuum fields.

## Symmetry in the actual exterior gap

At a free coaxial magnetic interface, the vacuum trace is closed and tangent. Normal traction specifies \(h(s)=|B_-|^2+2\mu_0(p_--p_+)\), axisymmetric for the proposed core and exterior scalar pressure. Negative \(h\) is impossible and the theorem applies even if it vanishes. It forces the exterior **vector** trace to rotate with the surface; no hypothesis on the sheet-current direction enters. In a full collar of this compact interface compare the vacuum field with its rotated copy. The difference is curl-free and solenoidal and has zero vector trace on the interface. Extend it by zero across the inner boundary. Both differential equations persist distributionally because the normal and tangential jumps vanish. Harmonic analyticity then makes it zero in a collar. The infinitesimal rotation defect is harmonic in the whole connected vacuum gap, since Euclidean rotations commute with divergence and curl. Unique continuation proves infinitesimal axisymmetry in the gap even where rotating a point through a full circle would leave it. In particular \(R B_\phi=C\) is constant, by Cartan's formula on the closed vacuum form. [Vacuum rotation-defect proof](shaped-wall-axisymmetric-core-matching.md)

**Toroidal component.** Use the wall's normalized coordinates \(R=N+r\cos\theta,\ Z=r\sin\theta,\ z=N\phi\), reserving \(s\) above for meridional arclength. Set \(w=1+\epsilon h_w+\epsilon^2k_w\) for the wall radius and \(\kappa=1/N\le2^{37}\epsilon^2\). The positive-wall bound gives \(\epsilon<10^{-10}\), \(w<3\), and \(N>10^9\). A vacuum \(C/R\) passing through meridional disk sections has constant flux, by tangency at both boundaries and solenoidality. Removing the coaxial core subtracts a constant cut integral. For \(C\ne0\) this requires the following function to be constant:
\[
 A(z)=\frac1{2\pi}\int_0^{2\pi}\!\int_0^{w(\theta,z)}
                 \frac{r}{1+\kappa r\cos\theta}\,dr\,d\theta .
\]
At \(\kappa=0\) its ordinary real \(\cos(2z)\) coefficient is
\(\epsilon^2(A_2+\epsilon B_2+\epsilon^2 D_2)\). Here \(A_2,B_2,D_2\) are respectively the same coefficients of the angular means of \(k_w+h_w^2/2,\ h_wk_w,\ k_w^2/2\). Bounds from the original packet are \(A_2<-9\times10^{17}\), \(B_2<3\times10^{27}\), \(D_2<0\). To restore the bending factor, subtract the integral to \(r=1\) first since it is independent of \(z\). On the remaining radial segment the integrand differs from \(r\) by at most \(18\kappa\), its length is at most 2, and a real cosine coefficient is at most twice the supremum. Therefore the correction satisfies \(|E|\le72\,2^{37}\epsilon^2\). The actual coefficient is less than \(-5\times10^{17}\epsilon^2\). Thus \(C=0\) at every admissible amplitude. [Wall scale and bore certificate](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-size-obstruction.md)

**Meridional components.** Every \((j,n)\) in both real wall cosine series has \(j\equiv n\bmod2\). Hence the cuts \(z=0,\pi\) meet exactly at \(\theta=\pi/2\). At that point on the latter cut,
\[
 \partial_z w=\epsilon D_1+\epsilon^2D_2',\qquad
 D_1>13481109,\quad D_2'>-510718094629701 .
\]
It is strictly positive for every admissible amplitude. The two full cuts cannot be identical. The real \(\cos(3\theta)\) coefficient in their difference is \(2\epsilon^2 S_3\), where \(-7572460328903<S_3<-7572460328902\). By the analytic implicit-function theorem there is a local function \(z(\theta)\) solving \(w(\theta,z(\theta))=w(\theta,0)\), with \(z(\pi/2)=\pi\). It cannot be constant on this interval, since analyticity would then make the two full cuts identical. On an open subinterval \(z'(\theta)\ne0\) and \(w_z\ne0\), so their two meridional tangents differ there. This argument also handles an accidental tangency at the central crossing for a particular amplitude.

The meridional vacuum field has the same value on both projected curves at a crossing. To see this, take a common radial band just inside \(\min_z w(\theta,z)\), clear of the coaxial core by its positive wall clearance. All azimuths are present in that band. The component functions are axisymmetric there, and analytic continuation along each crossing ray gives equality up to the common boundary point. With \(B_\phi=0\), wall tangency on both cuts forces the meridional vector to vanish on the projected open crossing arc. Equivalently, near an interior part of this arc one may use a slightly larger cut, available since \(w_z\ne0\), to extend the local meridional field beyond the arc. Revolve the zero trace locally and extend by zero across this artificial surface. Divergence and curl remain zero, hence harmonic uniqueness gives zero on an open set and then throughout the gap. This reasoning requires only continuity up to the actual wall. [Meridional continuation argument](shaped-wall-axisymmetric-core-matching.md)

## Reproducing the coefficient bounds

The following uses the original outward 384-bit Bessel and Fourier intervals. Run it from the wall Fourier checker's directory. The factor \(1/2\) in each product is the real cosine product rule. Terms with both indicators true must both be counted. [Original packet and interval implementation](../reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py)

~~~python
from fractions import Fraction
import wall_fourier as w

h, k = w.wall_coefficients()
zero = w.fp.Interval(0, 0)
assert all((j - n) % 2 == 0 for j, n in h.keys() | k.keys())

def mean_cos_two(f, g):
    total = zero
    for (j, n), x in f.items():
        for (l, m), y in g.items():
            weight = int(j == l and abs(n - m) == 2) + int(j == -l and n + m == 2)
            if weight:
                total += w.multiple(x * y, Fraction(weight, 2))
    return total

def projection(f, coefficient):
    return sum((w.multiple(x, coefficient(j, n)) for (j, n), x in f.items()), zero)

def moving_weight(j, n):
    return -n * (1 if j % 4 == 1 else -1) if n % 2 else 0

half = Fraction(1, 2)
values = [k[0, 2] + w.multiple(mean_cos_two(h, h), half),
          mean_cos_two(h, k), w.multiple(mean_cos_two(k, k), half),
          projection(h, moving_weight), projection(k, moving_weight),
          projection(k, lambda j, n: int(abs(j) == 3 and n % 2))]
intervals = [(x.lo // w.fp.SCALE, -((-x.hi) // w.fp.SCALE)) for x in values]
assert intervals == [
    (-948149516024788962, -948149516024788961),
    (2935737588746428649501382655, 2935737588746428649501382656),
    (-958461234380723062304790695226631764466, -958461234380723062304790695226631764465),
    (13481109, 13481110), (-510718094629701, -510718094629700),
    (-7572460328903, -7572460328902)]
~~~

Since \(B_+=0\), a positive inside pressure drop violates the jump condition, even if the inner magnetic trace has zeros. More generally a realizable trace would require \(p_+-p_-=|B_-|^2/(2\mu_0)\) pointwise. The same symmetry argument can be iterated across finitely many coaxial free sheets separated by connected current-free shells with constant scalar pressures. If all outward pressure drops are nonnegative, a positive drop at any stage is impossible. Start with the zero outermost vacuum field; the outer jump then forces the preceding trace and drop to vanish. The preceding vacuum field vanishes by the same zero-trace continuation. A freely shaped nonaxisymmetric interface, distributed current in the gap, an independently supported membrane or winding, or an imposed wall normal flux changes the matching problem. The two original nonaxisymmetric marked tori require their own sheet-matching test.
