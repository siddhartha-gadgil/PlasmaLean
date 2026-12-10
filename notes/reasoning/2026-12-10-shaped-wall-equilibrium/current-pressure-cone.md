# A current floor for a stable pressure sheet on either N-220 target

Fix the actual N-220 guide inside either of its two selected tori. Take smooth curl-free tangent traces, constant positive core pressure above vacuum, a freely moving interface, and the passive ideal plasma–vacuum energy of the companion calculation. For all sufficiently small wall amplitudes, then for every sufficiently small positive pressure jump on that fixed device, **nonnegative ideal energy requires**

\[
                 |I_{\rm tor}|>\frac{\ell_0}{B_0}\,\Delta p .
\]

Here \(I_{\rm tor}\) is the enclosed toroidal plasma current at this sheet in amperes, \(B_0\) is the N-220 magnetic field unit in tesla, \(\ell_0\) its unit minor radius in metres, and \(\Delta p\) is in pascals. The numerical coefficient one is a conservative bound for the specified degree-five packet. A zero total current at a more distant wall allows a return sheet outside this one. The pressure threshold and wall-amplitude threshold are unevaluated, so this does not give a nominal operating-current requirement at a specified finite pressure. [Guide determinant and curvature](shaped-sheet-curvature.md) · [Ideal-energy trial and boundary model](adverse-sheet-stability.md)

## A quantitative test on one fixed geometry

Use the scaled quantities \(C=\mu_0\Delta p/B_0^2,\ v=\mu_0 I_{\rm tor}/(B_0\ell_0)\), and dimensionless one-forms in units \(B_0\ell_0\). Orient the angles \((\phi_m,\phi_l)\) of the physical-time linearizing conjugacy in the given marking; both are \(2\pi\)-periodic. The inner covector is \(\alpha=a+dU\), with constant representative \(a=\Gamma\,d\phi_l/(2\pi)\), \(\Gamma=2\pi N\). Write \(H=\omega\) in these angles, \(A=G^{-1}\), and let brackets denote flat probability average. Then \(\omega\cdot a=\langle|H|^2\rangle>0\). The closed one-form \(b=d\phi_m/(2\pi)\) has unit meridional and zero longitudinal period. Reverse the external field if necessary so its longitude has nonnegative period, reversing the signed \(v\) at the same time. Write

\[
 [\beta]=(1+t)[a]+v[b],\qquad I=\beta-\alpha=t a+v b+dF,\qquad
 \omega\cdot I+\tfrac12 I^TAI=C.
\]

Let \(m=\min|\alpha|,\ M=\max|\alpha|,\ B=\max|b|\), in the physical surface metric. At an extremum of the single-valued primitive of \(\beta-(1+t)\alpha-vb\), put \(h=|\alpha|\). The reverse triangle inequality gives

\[
 \big|t-(\sqrt{1+2C/h^2}-1)\big|\le |v|B/m .
\]

For \(0<C\le M^2,\ |v|\le m C/(4BM^2)\), this implies \(C/(4M^2)\le t\le 2C/m^2\). The lower bound follows from \(\sqrt{1+2C/M^2}-1\ge C/(2M^2)\). These estimates also rule out zero longitudinal period under this current restriction.

With \(x=t a+v b\), evaluation at an extremum of \(F\) gives \(0\le C-\omega\cdot x\le\max|x|^2/2\). Averaging yields \(\langle I^TAI\rangle=2(C-\omega\cdot x)\) and \(\langle|\omega\cdot\partial F|\rangle\le\max |x|^2\). For any smooth vector test \(Y_i\) solve \(\omega\cdot\partial z_i=-\operatorname{div}Y_i\) by Fourier division, with zero mean. Two integrations by parts give

\[
 \left|\langle Y_i\cdot(I-x)\rangle\right|
 \le \|z_i\|_\infty\,\max |x|^2.
\]

For nonnegative test bumps \(w_\pm\) in the same connected patch with \(\kappa_n+|\kappa_g|<0\), let \(A_i=\langle w_i(\alpha\wedge a)_{ml}\rangle\), \(B_i=\langle w_i(\alpha\wedge b)_{ml}\rangle\). Choose their positions so \(A_-<0<A_+\). Take \(Y_i=w_i(-\alpha_l,\alpha_m)\) and \(E_i=\|z_i\|_\infty\). The following positive constants give an explicit fixed-geometry test; omit ratios whose denominator vanishes:

\[
\begin{split}
 \eta&=\min\big(\{|\Gamma|\}\cup\{|A_i|/(4|B_i|)\}\big),\\
 c_*&=\min\{m/(4BM^2),\,\eta/(4M^2)\},\qquad
 D=\max|a|+\eta B,\\
 t_*&=\min\big(\{1\}\cup\{|A_i|/(4E_iD^2)\}\big),\qquad
 C_*=\min\{M^2,m^2t_*/2\}.
\end{split}
\]

If \(0<C<C_*\) and \(|v|\le c_*C\), then \(0<t<t_*\), \(|v|\le\eta t\), and the linear current correction and nonlinear moment error are each at most \(t|A_i|/4\). The signed determinants tested at the two bumps have opposite signs. Some point of the patch therefore has \(\beta^\sharp=kH\), \(|k|=\sqrt{1+2C/|H|^2}>1\). There \(\kappa_n+|\kappa_g|/|k|<0\), giving a negative variable-coefficient ideal-energy trial. This argument uses neither an existence theorem at the selected periods nor uniform regularity of possible outer traces. [General signed moment and curvature identities](neutral-sheet-curvature-levels.md) · [Energy trial](adverse-sheet-stability.md)

## A common lower bound for the two actual marks

It is useful to change the complementary cohomology representative to \(b^\circ=b-(\omega\cdot b/\omega\cdot a)a=(d\phi_m-\iota\,d\phi_l)/(2\pi)\). Denote the coefficient of \(a\) in \(x\) in this basis by \(t'=t+v\,\omega\cdot b/(\omega\cdot a)\). The signed determinant \(D_0=\alpha\wedge b^\circ\) never vanishes because \(b^\circ(H)=0,\ \alpha(H)=|H|^2>0\). In the suspension coordinates \((u,s)\) of the first physical cell it is particularly simple. The restriction of \(b^\circ\) to the initial meridional section is invariant under full return since its Lie derivative and contraction by \(H\) vanish. Irrational rotation in \(u\) makes the restriction \(du/(2\pi)\), by its period. Flow invariance gives the same expression throughout the suspension. Thus \(D_{0,us}=-\alpha_s/(2\pi)\to-1/(2\pi)\). The full-turn roof calculation gives \(D_{a,us}=(\alpha\wedge a)_{us}\to-(2r_*/\iota)\cos u\). Their ratio provides a sign test for any tilted direction:

\[
             -D_a/D_0\ \longrightarrow\ -\frac{4\pi r_*}{\iota}\cos u .
\]

Here and below the convergence is on the first cell, and the actual cohomology forms belong to the full device. To give explicit room in the adverse patch, take \(|u-\pi/2|\le1/4,\ |s-3\pi/2|\le1/100\). The limiting signed normal and absolute geodesic coefficients are \(F=f_{rs}\) and \(|G|=|f_{\theta s}|/r_*\). At the center \(G=0\), while \(-F>13{,}294{,}905\) on the inner mark and \(>30{,}171{,}119\) on the outer. For the packet \(u_{jn}=c_{jn}U_j(n,r_*)\), set \(e_{jn}=n(|u'_{jn}|+j|u_{jn}|/r_*)\). The following strict integer bounds control \(|F-F_{\rm center}|+|G|\) by the first column times \(|u-\pi/2|\) plus the second times \(|s-3\pi/2|\).

| Limiting mark | \(\sum j e_{jn}\) upper bound | \(\sum n e_{jn}\) upper bound |
|---|---:|---:|
| Inner | 26,001,835 | 274,631,328 |
| Outer | 58,044,344 | 627,880,060 |

Both total changes are strictly smaller than the respective adverse central margins. The compact rectangle therefore has strictly negative \(\kappa_n+|\kappa_g|\) for all sufficiently small positive amplitudes. At \(u=\pi/2\pm1/5,\ s=3\pi/2\), the limiting values of \(-D_a/D_0\) have opposite signs and magnitude greater than \(1.8\) on each torus (use the bracketed radii and \(\sin(1/5)>1/5-(1/5)^3/6\)). Thus for all sufficiently small \(\epsilon\) small smooth test bumps at these positions have respective ratios uniformly above \(3/2\) and below \(-3/2\). The ratio is independent of area-coordinate orientation. [Clock and adverse central values](shaped-sheet-curvature.md) · [Verified limiting-radius brackets](neutral-sheet-curvature-levels.md)

Now fix such an \(\epsilon\) with \(c_\epsilon=\omega\cdot a=2\pi N/\overline T_N\le9/8\), possible since \(c_\epsilon\to1\). Allow any \(|v|\le C\). The triangle inequality at the period extremum gives \(|t|\le C(m^{-2}+B/m)\). Therefore \(|t'|\le K C\) with \(K=m^{-2}+B/m+|\omega\cdot b|/c_\epsilon\), and \(\max|x|\le L_1C\) with \(L_1=K\max|a|+\max|b^\circ|>0\). The energy estimate in this basis gives \(0\le C-c_\epsilon t'\le L_1^2 C^2/2\). For an entirely analytic cutoff, put \(J_i=\langle w_i|D_{0,ml}|\rangle>0\) and take

\[
 0<C<\min\left(\{1,(5L_1^2)^{-1}\}
       \ \cup\ \left\{J_i/(10E_i L_1^2):E_i>0\right\}\right).
\]

Then \(t'>4C/5\) and \(|v/t'|<5/4\). The two tests have opposite linear signs with magnitude at least \(t'J_i/4>CJ_i/5\); their nonlinear errors are at most \(CJ_i/10\). This proves the SI current floor in the opening statement. The physical pressure cutoff is the displayed dimensionless one multiplied by \(B_0^2/\mu_0\). Its value depends on the actual torus and test supports; no uniform pressure cutoff as \(\epsilon\to0\) is asserted.

For comparison, the tilted action ray \(x=t'(a+\sigma b^\circ)\) has leading pressure \(C/t'=\omega\cdot a+O_\epsilon(t')\). Taking \(|\sigma|>\sup_\Sigma|D_a/D_0|\) gives an everywhere transverse first-order determinant. On its smooth accepted graphs transversality persists for small \(t'\), with ratio \(|v|/C\to|\sigma|/c_\epsilon\). This provides a way to miss the adverse-alignment cone by paying a finite, first-order toroidal current. Uniform transversality alone supplies no sign for all ideal perturbations. The cone concerns enclosed plasma current, so an impressed winding or neutralizing sheet farther out cannot remove its local requirement.

**Reproducing the derivative bounds.** Run from the repository root. The endpoint enclosures of \(U_j,U_j'\) dominate the full radius brackets by their nonnegative power series. All arithmetic below is integer or rational.

~~~python
from fractions import Fraction as F
import sys
sys.path.insert(0, "notes/reasoning/2026-12-09-shaped-wall/computations")
import finite_packet as p
packet, _ = p.device_coefficients()
for lo, hi, M1, M2 in [
    (F("0.4727775906023120"), F("0.4727775906023122"), 26001835, 274631328),
    (F("0.5216421740040025"), F("0.5216421740040027"), 58044344, 627880060),
]:
    angular = longitudinal = F(0)
    for (j,n), c in packet.items():
        u, du = p.radial_values(j,n,hi)
        e = n*F(c.magnitude_upper(),p.SCALE)*(F(du.hi,p.SCALE)+j*F(u.hi,p.SCALE)/lo)
        angular += j*e
        longitudinal += n*e
    assert angular < M1 and longitudinal < M2
~~~
