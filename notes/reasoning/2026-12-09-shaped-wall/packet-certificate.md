# An explicit degree-five packet at radius one half

The annular construction can use longitudinal frequencies at most 26. On the probe \(p=(r_0,0,0)\), \(r_0=1/2\), they reproduce the required scalar potential jets through degree six. With \(U_j(n,r)=2^j j! I_j(nr)/n^j\), use the removable value \(U_j(0,r)=r^j\). Define the 13-component column
\[
 v_j(n)=\big((n^q U_j(n,r_0))_{q=0}^{6},\
            (n^q\partial_r U_j(n,r_0))_{q=0}^{5}\big)^T .
\]
Let \(A_j\) have columns \(v_j(n)\) in increasing order on the indicated set. The exact coefficients \(c_{j,k}=A_j^{-1}[n^k]v_j(n)\) use a Taylor coefficient, including its factorial normalization. The bounds in the table are for these exact solutions.

| \(j\) | Frequencies | Determinant enclosure | Strict upper bounds for \(\|c_{j,k}\|_1,\ k=0,1,3\) |
|---|---|---|---|
| 0 | \(2,4,\ldots,26\) | \(2^{123}\le\det A_0<2^{124}\) | \(2^{15},2^{16},2^{15}\) |
| 1 | \(1,3,\ldots,25\) | \(2^{90}\le\det A_1<2^{91}\) | \(2^{12},2^{13},2^{12}\) |
| 2 | \(2,4,\ldots,26\) | \(2^{64}\le\det A_2<2^{65}\) | \(2^{14},2^{15},2^{13}\) |

**Why matching 13 rows matches the full jet.** The radial equation is \(U''=(n^2+j^2/r^2)U-U'/r\). Induction expresses \(\partial_r^a U\) through \(U,U'\) with polynomial coefficients in \(n\) of degrees at most \(a,a-1\), respectively, smooth in \(r>0\). Each \(s\)-derivative of the phase contributes one power of \(n\), and each angular derivative only a constant depending on \(j\). Thus every mixed derivative of order at most six at \(p\) is a linear combination of the 13 row functions with constants independent of \(n\). Cartesian derivatives have the same property because \(r_0>0\). This applies both to \(\sin(j\theta-ns)\) and to the products used for the second packet. [Modified Bessel equation and series, DLMF §10.25](https://dlmf.nist.gov/10.25)

**Explicit prescriptions.** In the first packet, use \(c_{2,0}/2\) multiplying \(U_2\sin(2\theta-ns)\), and \(-c_{1,0}/2\) multiplying \(U_1\sin(\theta-ns)\). This gives the jet of \((x-\tfrac12)y\), with total amplitude \(\ell^1\)-norm below 10,240 in this normalization. In the second packet set \(P_0=I_0(nr)\sin(ns)\), \(P_1=U_1(n,r)\cos\theta\sin(ns)\). The desired jet is
\[
 -[n^3]P_0-\tfrac1{16}[n]P_0+(\lambda+\tfrac14)[n]P_1 .
\]
Use the coefficient vectors \(-c_{0,3}-c_{0,1}/16\) and \((\lambda+1/4)c_{1,1}\) for \(P_0,P_1\), respectively. Direct expansion gives \(\lambda xs+s^3/6-s((x-1/2)^2+y^2)/4\). For \(\lambda>0\) the total amplitude norm is below \(38{,}912+8{,}192\lambda\). [Annular construction](05_final_manuscript.md)

## Fixed physical rotations for this packet

Take the wall reference radius \(a=1\), \(L=2^{-37}\), \(\lambda=2^{37}\) and \(N=\lceil 2^{-37}\epsilon^{-2}\rceil\). Use the two section collars \([15/32,31/64]\) and \([33/64,17/32]\), which leave a radial gap of \(1/64\) on each side of the probe. For each mode of the actual first packet put \(u=(c_{2,0})_n U_2/2\) or \(u=-(c_{1,0})_n U_1/2\), respectively. The checker evaluates the sum
\[
 \Omega(r)=\sum_{j,n}\frac{j}{2n}
 \left[n^2(u/r)^2+\big((u/r)'\big)^2+(j^2-1)(u/r^2)^2\right].
\]
Each table value \(K\) certifies \(K<\Omega(r)<K+1\).

| \(r\) | \(K\) |
|---|---:|
| \(7/16\) | 9,339,709,342 |
| \(15/32\) | 21,741,637,742 |
| \(31/64\) | 33,545,826,290 |
| \(1/2\) | 52,138,798,714 |
| \(33/64\) | 81,622,734,754 |
| \(17/32\) | 128,689,114,725 |

The limiting physical rotation in **turns per full toroidal circuit** is \(L\Omega\). Squaring positive bounds proves
\[
 L\Omega(15/32)<\frac{\sqrt2}{8}<L\Omega(31/64),\qquad
 L\Omega(33/64)<\frac{\sqrt2}{2}<L\Omega(17/32).
\]
These prescribed rotations exceed \(1/8\). Both obey \(|q\alpha-p|\ge1/(192|q|)\) for integers \(q\ne0,p\). Indeed for \(\alpha=\sqrt2/k,\ k=8,2\), the nonzero integer \(2q^2-k^2p^2\) has absolute value at least one. If \(|q\alpha-p|<1\), the conjugate factor \(|q\alpha+p|\) is at most \(3|q|\); the other case is immediate. The interval checker also proves \(d(L\Omega)/dI>6\) on the whole inner collar and \(>27\) on the outer one, where \(I=r^2/2\). For each of \(j=1,2\) the three nonzero squared terms have nonnegative power-series coefficients in \(I\), since \(U_j=r^j\) times a positive series in \(r^2\). In \(j=1\) the apparently singular last term vanishes. Convexity in \(I\) therefore bounds the derivative below by the backwards secant from \(7/16\) or \(1/2\) to the left endpoint of the respective collar. The stated integer margins are checked with rational arithmetic.

The inputs fix \(g\) as well as \(f\) and the return frequencies. The perturbation and KAM arguments still require \(\epsilon\) to be sufficiently small with these inputs held fixed. The large coefficient \(2^{37}\) in \(g\) can make this requirement restrictive. The computation supplies no numerical \(\epsilon\) threshold or engineering operating point.

To reuse the actual coefficients, run the following command from the note directory. It verifies the certificate and prints 26 rows for \(f\) and 26 for \(g\). Each row records \(j,n\) and two signed integer endpoints with common denominator \(2^{48}\). These are outward enclosures of the interpolating amplitudes. Rounding to a single endpoint need not preserve the exact jet.

~~~bash
python3 computations/finite_packet.py --coefficients
~~~

Alternatively import the script and call \(\texttt{f, g = device_coefficients()}\). Each dictionary maps a pair \((j,n)\) to an interval with endpoints \(\texttt{lo}/2^{384},\texttt{hi}/2^{384}\) at the default precision. Both interfaces include the signs and factors \(1/2,\ 1/16,\ \lambda+1/4\) in the physical packet definitions above.

## Exporting the physical wall

The radial prescription \(r=1+\epsilon h(\theta,s)+\epsilon^2 k(\theta,s)\) uses 26 real cosine modes in \(h\) and 114 coefficient locations in \(k\). Each output row denotes one cosine of the indicated signed meridional and positive longitudinal frequency, \(\cos(j\theta-ns)\); the negative-frequency conjugate is already included. Run the following command in this note directory.

~~~bash
python3 computations/wall_fourier.py --wall
~~~

The columns give the wall term, \(j,n\), and two signed integers enclosing the actual amplitude after division by \(2^{48}\). All 140 interval widths are at most \(2^{-48}\). Importing the same script and calling \(\texttt{wall_coefficients()}\) returns the two full-precision dictionaries. To embed the wall in physical space, set \(x=r\cos\theta,\ y=r\sin\theta\) and use \(((N+x)\cos(s/N),(N+x)\sin(s/N),y)\) with \(s\) modulo \(2\pi N\). [Wall Fourier checker](computations/wall_fourier.py)

**Construction of the coefficients.** For the first packet write \(A_i=j_i\theta-n_i s\), \(f=\sum_i u_i(r)\sin A_i\), and evaluate radial functions at \(r=1\). The zero-mean primitive of \(f_r\) is \(h=\sum_i H_i\cos A_i\), \(H_i=u_i'/n_i\). Bessel's equation gives \(u_i''=(n_i^2+j_i^2)u_i-u_i'\). In the source \(k_s=g_r+h f_{rr}-h_\theta f_\theta-h_s f_s\), the nonlinear coefficient multiplying \(\sin A_i\cos A_l\) is
\[
 H_l u_i''+(j_i j_l+n_i n_l) H_i u_l .
\]
Use \((\sin(A_i+A_l)+\sin(A_i-A_l))/2\). A difference can have zero longitudinal frequency only if \(i=l\), since the first packet assigns each frequency a single helicity. Its factor is then exactly \(\sin 0=0\). Every term in \(g_r\) has a nonzero longitudinal frequency. In the positive-\(n\) sine convention, the \(j=0\) contribution has a minus sign and the \(j=1\) contribution has a minus half at each of the two angular indices \(+1,-1\), by \(\cos\theta\sin(ns)=-(\sin(\theta-ns)+\sin(-\theta-ns))/2\). Collecting equal frequencies and dividing each sine coefficient by \(n\) produces its positive-\(n\) cosine primitive in \(k\). An independent 512-bit computation in the signed complex exponential basis, explicitly including both conjugates, reproduced all exported intervals and the vanishing constant term.

**A purely geometric amplitude bound.** Integer interval arithmetic gives
\[
 \sum |h_{jn}|<663{,}224{,}983,\qquad
 \sum |k_{jn}|<152{,}920{,}470{,}055{,}880{,}297{,}903 .
\]
For every \(0<\epsilon\le2^{-35}\) the resulting radial displacement is strictly less than \(1/4\), so \(3/4<r<5/4\). At the upper endpoint \(N=2^{33}\), and \(N\) only increases for smaller amplitudes. In particular \(N+x>0\). The physical azimuth recovers \(s\bmod 2\pi N\), and the nonvanishing meridional displacement recovers \(\theta\bmod 2\pi\). The map is an immersion because the meridional angular derivative has norm at least \(r\) while the \(s\) derivative has a nonzero azimuthal component. It thus embeds the wall and bounds a smooth positive-radius solid torus. These numbers certify the geometry alone. No explicit KAM, particle or engineering threshold has been obtained at \(\epsilon=2^{-35}\).

**Reproduction.** Run the standard-library Python checker below. At radius \(r>0\), the positive Bessel summands start at \(r^j\) and have successive ratio \(n^2r^2/[4(k+1)(k+j+1)]\). The radial derivative has summands \((2k+j)/r\) times the originals. After 128 terms both ratios are at most \(1/2\) at each certified radius and decrease, so twice the first omitted term bounds each tail. The script sums rational series terms, rounds endpoints outwards to multiples of \(2^{-384}\), and uses integer interval Gaussian elimination with row permutations. All 39 pivot intervals exclude zero. Interval back-substitution gives simultaneous enclosures for all 26 first-packet amplitudes used in the winding calculation as well as the second-packet coefficient norm bounds. This is a reproducible rational-arithmetic verification with the Bessel series and averaged winding formula as analytic inputs. The continuum KAM and particle deductions are informal. [Finite packet checker](computations/finite_packet.py)
