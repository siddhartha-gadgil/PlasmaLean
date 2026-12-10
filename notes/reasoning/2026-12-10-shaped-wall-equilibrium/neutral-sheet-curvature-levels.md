# Curvature on every potential meridian of the two N-220 target tori

For the specified degree-five N-220 packet and sufficiently small positive amplitude, **each guide-potential meridian on each designated torus contains both signs of normal curvature**. A closed, locally vacuum-realizable zero-current exterior trace can place all its alignment points in strictly favorable curvature while having a positive, spatially varying strength jump. For a **constant positive pressure jump**, the trace satisfies a different, decisive restriction. On either fixed device torus, *every* sufficiently small positive pressure and *every* smooth zero-current trace solving the jump equation at that pressure must have an adversely aligned point. This covers hypothetical solutions in the gaps of the constructed pressure set. The proof combines the signed test below with the independently derived full-turn clock and negative-curvature patch. [Period and Taylor-sign identities](sheet-alignment.md) · [Specified packet and target radii](../2026-12-09-shaped-wall/packet-certificate.md) · [Full-turn clock and curvature signs](shaped-sheet-curvature.md)

## Both curvature signs on each meridian

Write \(n\) for the unit normal out of the core, \(H\) for its prescribed vacuum field and \(S=|H|\). Since \(\operatorname{curl}H=0\) and \(H\) is tangent to the target torus, its unit-direction normal curvature is

\[
 k_H=\frac{\langle D_HH,n\rangle}{|H|^2}=\partial_n\log S.
\]

The target torus is \(C^1\)-close to the limiting cylinder of radius \(r_*\), uniformly over all cells. Its radial graph has \(n=e_r+o(1)\) in the physical cell frame. On its collar \(S=1+\epsilon f_s+O(\epsilon^2)\) with one derivative. The normalized guide potential is \(s+O(\epsilon)\) with positive \(s\)-derivative along the radial graph. Thus its level of phase \(s_0\) is a meridian parameterized by \(\theta\) with \(s=s_0+O(\epsilon)\), modulo the full device period. Uniformly in phase and angle,

\[
 k_H=\epsilon F(\theta,s_0)+o(\epsilon),\qquad
 F(\theta,s)=-\sum_{j,n} n u'_{j,n}(r_*)\cos(j\theta-ns).
\]

This uses the actual filled vacuum guide and the \(C^1\) convergence of its suspended target tori; no derivative of the tori with respect to \(\epsilon\) enters. Bending, including the circular-axis curvature, is \(O(\epsilon^2)\) at fixed \(L\). [N-220, §§2–4](../2026-12-09-shaped-wall/05_final_manuscript.md)

There is no angular constant term in \(F\). Let \(P(z)=\sum_{k=0}^{12}a_k z^k\) with \(a_k=(2k+1)u'_{1,2k+1}(r_*)\). The amplitude of the first angular harmonic is \(|P(e^{-2is})|\). To rule out simultaneous cancellation at exceptional longitudinal phases, use \(z=(1+ix)/(1-ix)\) and set

\[
 Q(x)=\sum_k a_k(1+ix)^k(1-ix)^{12-k}
      =\sum_{h=0}^{12} i^h b_h x^h,\qquad
 |Q(x)|^2=\sum_{h=0}^{12}c_h x^{2h}.
\]

The exact interval calculation below gives \(c_h>g\binom{12}{h}\) for every \(h\), with \(g=6.0\times10^{-7}\) on the inner torus and \(g=8.6\times10^{-7}\) on the outer. Hence \(|P(z)|^2>g\) on the entire unit circle, including \(z=-1\) by the leading-coefficient bound. For each phase, average \(F\) against the nonnegative angular weights \(1\pm\cos(\theta-\theta_0)\), choosing \(\theta_0\) as the phase of its first harmonic. The normalized averages are \(\pm |P|/2\) by orthogonality. Therefore, for all sufficiently small positive \(\epsilon\), each actual meridian contains a point with \(k_H>\epsilon/4000\) and a point with \(k_H<-\epsilon/4000\) in the dimensionless N-220 length unit. No numerical upper threshold for \(\epsilon\) follows from this leading-order check.

## What the period and curvature data permit

Let \(\alpha=H^\flat|_\Sigma\), with meridian fibres \(C\) of its circle-valued primitive, oriented by \(\tau=n\times H/|H|\). On the actual torus choose a smooth \(w\ge0\) supported where \(k_H>0\) such that \(w>0\) somewhere on every fibre. For example use a smooth function of \(k_H\) supported above \(\epsilon/8000\) and positive above \(\epsilon/6000\). Define the smooth function

\[
 q(x)=1-\frac{\operatorname{length}(C_x)}{\int_{C_x}w\,d\ell}\,w(x).
\]

Every fibre integral of \(q\) is zero. There is a global smooth \(u\) with \(\tau u=q\): take the arclength primitive on each circular fibre and normalize it to have mean zero there. In a local trivialization the primitives and normalizations depend smoothly on the base. Uniqueness glues the primitives even across the twist of the bundle. For \(c>1\) and nonzero sufficiently small \(\eta\), the exterior one-form \(\beta=c\alpha+\eta\,du\) is closed, has zero meridional period, and satisfies \(|\beta|>|\alpha|\) everywhere. Alignment is equivalent to \(\beta(\tau)=0\). Yet \(\beta(\tau)=\eta\) everywhere that \(k_H\le0\). All alignments occur strictly inside the favorable region.

The example can be made analytic on this analytic surface. Extend \(u\) smoothly to a compactly supported function in ambient Euclidean space and convolve it with a narrow Gaussian. Its analytic restriction approximates \(u\) in \(C^1\), preserving the strict gap in magnitudes and the strict separation from alignment on \(k_H\le0\). The resulting closed analytic trace has patchwise harmonic Cauchy extensions with zero normal component, whose gradients glue in a vacuum collar. The squared-strength difference is allowed to vary over \(\Sigma\). Using this construction as a constant-pressure equilibrium would require precisely the pointwise equality omitted here.

## A guide-only test for the actual constant-pressure traces

There is a useful uniqueness statement even for outer traces far from the constructed branch. Suppose \(\beta_1,\beta_2\) are two closed tangent covectors on the same torus, both with zero meridional period and the same strictly positive prescribed norm function. Neither can be exact, since a single-valued potential on the compact torus has a critical point. Their cohomologies therefore differ by a nonzero real factor \(c\). At an extremum of the primitive of \(\beta_2-c\beta_1\), equality of pointwise norms forces \(|c|=1\). After choosing a sign, \(\beta_2=\beta_1+du\). Equality of norms then says

\[
 \beta_1^\sharp u=-|du|^2/2 .
\]

If the first vector field has a full-support invariant probability measure, integration forces \(du=0\). This applies in particular to every accepted pressure of the Diophantine graph in the local construction. **At each such pressure every zero-current exterior trace agrees with that graph up to reversal.** One cannot move its alignment by choosing a different longitudinal drive at the same prescribed pressure.

For an explicit small-pressure test choose physical-time rectifying angles \(\phi\) on the *inner* torus, in which \(H=\omega\) is constant and \(\alpha=a\cdot d\phi+dU\). The local construction gives \([\beta_t]=(1+t)[\alpha]\), with \(\beta_t=\alpha+t\zeta+o(t)\) in \(C^0\) along its accepted positive \(t\). Here the derivative is furnished by its smooth family of candidate graphs. Since its energy derivative is \(\omega\cdot a\), the first variation of \((|\beta_t|^2-|\alpha|^2)/2\) gives \(\zeta(\omega)=\omega\cdot a\). The closed form \(\zeta-a\cdot d\phi\) is exact, and its primitive is invariant under the irrational constant flow. Hence

\[
 \zeta=a\cdot d\phi,\qquad
 t^{-1}\alpha\wedge\beta_t\ \longrightarrow\
 D=\alpha\wedge(a\cdot d\phi).
\]

Equivalently \(a\cdot d\phi=\alpha+dv\), where \(Hv=\langle |H|^2\rangle_\phi-|H|^2\). This last equation uses only the filled guide and its invariant angular measure; its solution in rectifying angles is \(-U+\mathrm{constant}\). If the scalar coefficient of \(D\) takes opposite strict signs in a connected adverse-curvature patch, every sufficiently small accepted pressure has an adverse alignment. Conversely, if \(D\) is nowhere zero on the compact set \(k_H\le0\), then the strongly controlled small-pressure traces avoid adverse and marginal alignments. The first implication holds much more generally.

## All smooth zero-current solutions, including pressures outside the existence theorem

Fix the device and its physical-time coordinates. Write \(A=G^{-1}\) for the positive inverse metric and \(\langle\,\cdot\,\rangle\) for normalized flat angle average. Suppose a smooth closed covector \(\beta\) with zero meridional period solves
\((|\beta|^2-|\alpha|^2)/2=C=\mu_0p>0\) everywhere. No closeness, symmetry, dense outer flow, or controlled derivatives of \(\beta\) are assumed. Its longitudinal period is nonzero. Reverse its sign if needed and write \([\beta]=(1+t)[\alpha]\), \(1+t>0\). At an extremum of the primitive of \(\beta-(1+t)\alpha\),

\[
 2C=(2t+t^2)|\alpha(x)|^2 .
\]

It follows that \(t>0\), and \(t\) is bounded between \(\sqrt{1+2C/\max|\alpha|^2}-1\) and \(\sqrt{1+2C/\min|\alpha|^2}-1\). Thus \(t\to0\) with pressure, uniformly over all such solutions at the fixed device.

In the linearizing angles set \(I=\beta-\alpha=t a+du\). Pointwise,
\(\omega\cdot I+I^TAI/2=C\). At an extremum of \(u\), and then by integrating the equation, one obtains

\[
 0\le C-t\,\omega\cdot a\le \tfrac12 t^2 M,\quad
 \langle I^TAI\rangle=2(C-t\,\omega\cdot a),\quad
 \langle|\omega\cdot\partial u|\rangle\le t^2 M,\qquad
 M=\max_\Sigma a^TAa .
\]

The last bound follows by subtracting the constant and integrating the absolute value of the nonnegative quadratic term and its average. For any smooth periodic vector test \(Y\), solve \(\omega\cdot\partial v=-\operatorname{div}Y\) with zero mean. The right side has zero mean, and the fixed Diophantine frequency gives a smooth solution by Fourier division. Integration by parts twice yields

\[
 \big|\langle Y\cdot(I-t a)\rangle\big|
   =\big|\langle v\,\omega\cdot\partial u\rangle\big|
   \le M\|v\|_\infty t^2 .
\]

Thus \(I/t\) tends to \(a\) against every fixed smooth test, uniformly over all smooth solution branches at small pressure. In particular, choose two nonnegative smooth bump functions supported where \(D\) has opposite signs in a single connected open adverse patch. Testing the coefficient of \(\alpha\wedge I/t\) uses smooth vector tests obtained by multiplying each bump by the coefficients of \(\alpha\). Both integrals retain their respective strict signs. The determinant therefore takes opposite signs somewhere in the same patch and vanishes between those two points. The argument needs no uniform pointwise convergence and does not imply a smooth graph of all zeros. Weak convergence alone would not justify the preceding converse.

For N-220, the full-turn clock on either selected torus gives the coefficient of \(D\) in the first suspended cell as \(-(2r_*/\iota)\cos\theta+o(1)\) in the meridional-angle/longitudinal orientation. The two sign tests can be placed on opposite sides of \(\theta=\pi/2\) in a small connected patch around \(s=3\pi/2\). The packet's \(f_{rs}\) is strictly negative throughout that patch and \(f_{\theta s}\) vanishes at its center. A second patch around \(s=\pi/4\) has positive \(f_{rs}\). These statements use only the core guide. Consequently, for every sufficiently small \(\epsilon>0\) and then for every sufficiently small \(p>0\) on that fixed device, **any** smooth zero-current pressure-jump trace has both adverse and favorable aligned points. By first shrinking the adverse patch one can also bound the absolute ratio of geodesic to normal curvature there by any prescribed positive tolerance in this order of limits. The finitely many cells at fixed \(\epsilon\) can be tested separately if the unknown outer trace lacks the symmetry. This universal necessity is compatible with existence only on a positive-measure set. Its stability consequence is the local frozen-coefficient test in the specified plasma–vacuum model; a global ideal spectrum or pulse growth rate needs separate analysis. [Complete suspension and actual curvature enclosures](shaped-sheet-curvature.md) · [Trakhinin's sign and collinearity criterion](https://doi.org/10.3934/cpaa.2016.15.1371) · [Existence and prescribed periods](moving-sheet-extension.md)

## Reproducing the sign certificate

Run the Python below from the repository root. It uses the existing standard-library dyadic interval implementation and its rational modified-Bessel series tails. The two rational radius brackets are verified against the prescribed rotation using the strictly increasing averaged twist. \(U_1'(n,r)\) increases in \(r>0\) by its positive power series, allowing a rigorous enclosure throughout each bracket.

~~~python
from fractions import Fraction as F
from math import comb
import sys
sys.path.insert(0, 'notes/reasoning/2026-12-09-shaped-wall/computations')
import finite_packet as p
I, unit = p.Interval, p.SCALE
f, _ = p.device_coefficients()
zero = I(0, 0)
def smul(x, m):
    return I(min(m*x.lo, m*x.hi), max(m*x.lo, m*x.hi))
for q, lo, hi, gain in [
    (8, F('0.4727775906023120'), F('0.4727775906023122'), 60),
    (2, F('0.5216421740040025'), F('0.5216421740040027'), 86)]:
    lower, upper = (p.averaged_twist(f, r) for r in (lo, hi))
    target = 2*(2**37*unit)**2
    assert (q*lower.hi)**2 < target < (q*upper.lo)**2
    a = []
    for n in range(1,26,2):
        left, right = (p.radial_values(1,n,r)[1] for r in (lo,hi))
        a.append(smul(f[1,n]*I(left.lo,right.hi), n))
    b = []
    for h in range(13):
        def weight(k):
            return sum((-1)**(h-i)*comb(k,i)*comb(12-k,h-i)
                       for i in range(max(0,h+k-12),min(h,k)+1))
        b.append(sum((smul(v,weight(k)) for k,v in enumerate(a)),zero))
    for h in range(13):
        c = sum((smul(b[i]*b[2*h-i], (-1)**(h+i))
                 for i in range(max(0,2*h-12),min(12,2*h)+1)),zero)
        assert c.lo*10**8 > gain*comb(12,h)*unit
    print(q, 'lower squared-amplitude bound', F(gain, 10**8))
~~~
