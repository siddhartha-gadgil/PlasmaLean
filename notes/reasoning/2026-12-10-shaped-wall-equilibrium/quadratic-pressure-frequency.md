# An explicit quadratic frequency on every small outer-sheet pressure slice

On the marked **outer** torus, fix an admissible N-220 seed with sufficiently small shaping. For every sufficiently small positive pressure \(e=\mu _0\Delta p/B_0^2\) on that device, one can choose the exterior rotation in \(\mathbb Q(\sqrt5)\) by a formula involving only \(e\) and the cell count \(N\). Its unique current in the local pressure chart lies in \(3e<j<6e\), where \(j=\mu_0 I_{\rm tor}/(2\pi B_0\ell_0)\). Its normalized full-flow vector in \(2\pi\)-periodic marked angles satisfies

\[
           |k\cdot\Omega|\ge \frac{1}{20N|k|_2}
                 \quad (0\ne k\in\mathbb Z^2).
\]

The proof uses the N-220 full-turn clock and the N-238 manuscript's analytic energy/action chart. The arithmetic selection below is independent of their uncomputed smallness thresholds. It selects one current for each prescribed pressure, for which the tilted sheet is uniformly noncollinear on that particular device. In SI units its current lies between \(6\pi\ell_0\Delta p/B_0\) and \(12\pi\ell_0\Delta p/B_0\). [Pressure chart and separation cone](tilted-sheet.md) · [N-220 packet and marks](../2026-12-09-shaped-wall/packet-certificate.md)

## The frequency interval at prescribed pressure

Write \(\alpha=\sqrt2/2\), \(a_*\in(0.521,0.522)\) for the limiting dimensionless radius, \(R(e,j)=\Omega_1/\Omega_2\), and \(Y(R)=(R-\alpha)/(R+\alpha)\). The physical-time angle marking gives \(\omega_2=c_\epsilon/N\), \(c_\epsilon\to1\). With \(b=(1,-\alpha)\), \(v_0=(0,1/\omega_2)\) in this angle basis, and inverse metric average \(A=\langle G^{-1}\rangle\) in the core's linearizing angles, differentiation of the smooth extended action chart at the seed gives

\[
        R_j(0,0)= b^T A b/\omega_2,\qquad
        R_e(0,0)= b^T A v_0/\omega_2 .
\]

In cell coordinates \((u,s)\), \(b=du\) and \(v_0\to ds+(2a_*/\alpha)\cos u\,du\), in the metric tending to \(a_*^2du^2+ds^2\). The angle average is the invariant probability of the physical core field. For a cell-periodic scalar it equals the average with weight \(du\,dT=(\partial_sT)\,du\,ds\) on a single cell. Indeed advancing between cells translates \(u\) in the suspension, and \(\partial_s T\to1\) uniformly. The squared norm of \(b\) thus tends in mean to \(a_*^{-2}\). The cross term tends in mean to zero by integrating \(\cos u\) over a full section. Consequently \(R_j(0,0)/N\to a_*^{-2}\) and \(R_e(0,0)/N\to0\). This uses both the nonconstant roof correction to the angle covector and its zero mean. [Full-device clock calculation](shaped-sheet-curvature.md)

For fixed \(\lambda>0\), the ordered limit, first shrinking projective action at fixed seed and then taking the seed amplitude to zero, is
\[
   \lim_{\epsilon\to0}\lim_{e\downarrow0}
         \frac{Y(R(e,\lambda e))}{Ne}
       =\frac{\lambda}{2\alpha a_*^2}.
\]
The lower endpoint for \(\lambda=3\) is strictly below 8 and the upper endpoint for \(\lambda=6\) strictly exceeds \(31/2\). The stated radius bracket and \(0.707<\alpha<0.708\) suffice. Since \(R_j>0\) throughout a small chart, every \(Y\) in \([8Ne,(31/2)Ne]\) has a unique preimage on that pressure slice. Shrink \(e\) at fixed \(\epsilon\) so the entire cone segment lies in the chart, \(Y<1\), and \(\Omega_2\ge 1/(2N)\). The cone is strictly separated since \(2a_*/\alpha<3\).

## A six-element explicit choice

Let \(T=1+\sqrt2,\ s=1/T,\ L=T^4=17+12\sqrt2<34\), and \(\phi=(1+\sqrt5)/2\). The continued fraction of \(\alpha\) is \([0;1,\overline{2}]\). Let \(F_n(t)\) keep the prefix through digit \(n\ge1\) and replace the next complete quotient by \(t>1\). For instance \(F_1(t)=t/(t+1)\), and \(F_{n+1}(t)=F_n(2+1/t)\). Direct substitution gives the exact group action

\[
  Y(F_n(t))=(-1)^nT^{-2n}\frac{T-t}{t+s}.
\]

For a word \(w\) of positive integers, let \(t_w=[w_1;w_2,\dots,w_m,\overline1]\); equivalently start at \(\phi\) and apply \(t\mapsto w_i+1/t\) in reverse order. For each row take
\[
 C_i=T^{4v_i-2s_i}(-1)^{s_i}(T-t_{w_i})/(t_{w_i}+s).
\]

| Word \(w_i\) | \(s_i\) | \(v_i\) | Strict bounds on \(1000 C_i\) |
|---|---:|---:|---:|
| 3,8,1 | 1 | 1 | 1158, 1159 |
| 4,8,1 | 1 | 1 | 2189, 2190 |
| 8,1,8 | 1 | 1 | 4057, 4058 |
| 1,1,8 | 0 | 1 | 7619, 7620 |
| 2,2,2 | 1 | 3 | 13308, 13309 |
| 2,1,4 | 1 | 2 | 24948, 24949 |

Take all \(Y=L^{-h}C_i\) for integer \(h\ge4\). Each equals \(Y(F_n(t_{w_i}))\) with \(n=2(h-v_i)+s_i\ge1\). Consecutive entries of the combined sorted sequence differ by a multiplicative factor strictly below \(19/10\), including the wraparound \(LC_1/C_6\). The target interval's endpoint ratio is \(31/16>19/10\). For all sufficiently small \(Ne>0\), take the largest entry no greater than \(31Ne/2\). It is greater than \(8Ne\). Its slope is \(R=\alpha(1+Y)/(1-Y)=F_n(t_{w_i})\). This formula determines the slope before solving for the current.

Every positive-index partial quotient of \(R\) is at most 8. The convergent error formula gives \(|q_\ell R-p_\ell|>[(8+2)q_\ell]^{-1}\). For \(q_\ell\le q<q_{\ell+1}\), best approximation of the second kind gives \(|qR-p|\ge|q_\ell R-p_\ell|\), and hence \(|qR-p|\ge1/(10q)\) for **all** integers \(p\), \(q\ge1\). For a nonzero meridional Fourier index take \(q=|k_1|\); for \(k_1=0\) use \(|k_2\Omega_2|\ge1/(2N)\). This proves the full-vector bound. The exponent one is available in the normal-trace estimate. To apply the EFK theorem itself, fix an exponent strictly greater than one, for example three, and a smaller cutoff before constructing its extended frequency chart at this device. The bounded-type frequencies and the core frequency satisfy that weaker condition. The paper uses unit-period angles, so divide the angular frequencies by \(2\pi\) if using that normalization (a cutoff \(1/(1000N)\) suffices). [Continued-fraction best approximations](https://metaphor.ethz.ch/x/2020/fs/401-3110-20L/ex/Lecture_Donior.pdf#page=5) · [Eliasson–Fayad–Krikorian, Proposition 4.2 and Corollaries 4.3–4.4](https://arxiv.org/pdf/1311.7334#page=17)

If the larger window \(3e<j<112e\) is available, even prefixes alone with the golden tail \(t=\phi\) suffice. Their positive \(Y\)'s have exact adjacent ratio \(L<34\). The window contains \([8Ne,280Ne]\), of ratio 35, by the same endpoint calculation. All digits are then at most 2 and the full divisor lower bound improves to \(1/(8N|k|_2)\).

The \(N^{-1}\) dependence is intrinsic to the time convention: the test \(k=(0,1)\) measures the longitude frequency itself, which is of order \(1/N\). In physical units for the magnetic flow \(dX/d\sigma=B(X)\), multiply the divisor constants by \(B_0/\ell_0\). This is the time parameter of the magnetic flow. Charged-particle flight times and confinement require a dynamical model. For the close ideal liner the selected \(\tau=1\) gives a distance estimate proportional to \(d^{1/10}\), holding its other geometry constants fixed. Their actual evaluation, the admissible pressure threshold and an acceptable engineering clearance remain open. [Quantified ideal-liner standoff](quantified-liner-gap.md)

## Exact check of the finite menu

The integer square roots bracket both radicals before any division. The checks include the wraparound, all six displayed enclosures, and the endpoint comparisons.

~~~python
from fractions import Fraction as Q
from math import isqrt

scale = 10**12
def radical(n):
    a = isqrt(n * scale**2)
    return Q(a, scale), Q(a+1, scale)

lo2, hi2 = radical(2)
lo5, hi5 = radical(5)
Tlo, Thi = 1 + lo2, 1 + hi2
slo, shi = 1/Thi, 1/Tlo
menu = [
    ((3,8,1), 1, 1, 1158, 1159),
    ((4,8,1), 1, 1, 2189, 2190),
    ((8,1,8), 1, 1, 4057, 4058),
    ((1,1,8), 0, 1, 7619, 7620),
    ((2,2,2), 1, 3, 13308, 13309),
    ((2,1,4), 1, 2, 24948, 24949),
]
for word, parity, v, lower, upper in menu:
    lo, hi = (1+lo5)/2, (1+hi5)/2
    for digit in reversed(word):
        lo, hi = digit+1/hi, digit+1/lo
    nlo, nhi = (lo-Thi, hi-Tlo) if parity else (Tlo-hi, Thi-lo)
    power = 4*v-2*parity
    assert nlo > 0
    assert lower < 1000*Tlo**power*nlo/(hi+shi)
    assert 1000*Thi**power*nhi/(lo+slo) < upper
for a, b in zip(menu, menu[1:]):
    assert a[-1] < b[-2] and 10*b[-1] < 19*a[-2]
assert Thi**4 < 34 and 10*34*menu[0][-1] < 19*menu[-1][-2]
assert menu[-1][-1] < Tlo**4*menu[0][-2] and Q(31,16) > Q(19,10)
assert 3/(lo2*Q(521,1000)**2) < 8
assert 6/(hi2*Q(522,1000)**2) > Q(31,2)
assert 112/(hi2*Q(522,1000)**2) > 280
~~~
