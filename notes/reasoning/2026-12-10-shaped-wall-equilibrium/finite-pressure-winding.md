# The two N-220 winding targets at 320 kPa

The original inner and outer section collars still bracket the prescribed rotations \(\sqrt2/8\) and \(\sqrt2/2\) for **every** \(0.1288\le s\le0.1289\) and \(1<b/a\le1+s/16\). Here \(a\) is the unperturbed plasma radius and \(b=1\) is the unperturbed conducting-wall radius. For each fixed pair in this set, the small-amplitude equilibrium and invariant-curve arguments give both exact rotations on the same stepped-pressure core. The finite calculation supplies strict twist and endpoint margins. The admissible wall amplitude remains existential and may depend on the gap and pressure. [Equilibrium and ideal interface stability](close-wall.md) · [Return-map continuation](ift-check.md) · [Original N-220 packet](../2026-12-09-shaped-wall/packet-certificate.md)

For a quasineutral singly ionized plasma with \(n_e=10^{20}\ {\rm m}^{-3}\), \(T_i=T_e=10\ {\rm keV}\) and axial guide \(B_*=5\ {\rm T}\), the summed ion and electron pressure is \(p=320435.3268\ {\rm Pa}\). The branch has \(p=B_*^2s/(8\mu_0)\), giving nominal \(s=0.12885469\) and core \(\beta=2\mu_0p/B_*^2=s/4\simeq0.03221\). The checker covers the reference value even with \(\mu_0\) varied in \([1.256637060,1.256637063]\,10^{-6}\ {\rm N\,A}^{-2}\). This is a nominal operating screen. [NIST 2022 CODATA constants, p. 1](https://physics.nist.gov/cuu/pdf/all.pdf#page=1)

## What the intervals establish

Entries enclose the limiting full-toroidal-turn rotation in turns per circuit. Radii are in units of the original wall radius. A \(1\ {\rm mm}\) gap per metre of plasma minor radius means \(b/a=1.001\). At the upper gap the same metre gives about \(8.05\ {\rm mm}\). The last row includes both examples.

| Wall gap | \(15/32\), inner left | \(31/64\), inner right | \(33/64\), outer left | \(17/32\), outer right |
|---|---:|---:|---:|---:|
| \(b/a=1.001\) | [0.157149, 0.157231] | [0.242460, 0.242587] | [0.589902, 0.590208] | [0.930024, 0.930504] |
| \(b/a=1+s/16\) | [0.150997, 0.151519] | [0.232922, 0.233733] | [0.566471, 0.568474] | [0.892909, 0.896089] |
| All allowed gaps | [0.148125, 0.161003] | [0.228444, 0.248458] | [0.555353, 0.604743] | [0.875204, 0.953616] |

For every gap the derivative of the limiting rotation in action \(I=r^2/2\) exceeds \(5.57\) throughout the inner collar and \(21.31\) throughout the outer collar. The reported numerical boxes are outward-rounded. The checker compares squared positive endpoints with the exact targets \(2/8^2\) and \(2/2^2\). The original quadratically irrational targets satisfy the same Diophantine bound as in the vacuum construction. The bracketing, twist and return-map convergence therefore give exact target circles for sufficiently small positive wall amplitude at each fixed \(s,a\). They do not furnish a radius or amplitude for a realizable reactor. [Finite packet and Diophantine estimate](../2026-12-09-shaped-wall/packet-certificate.md) · [Exact interval checker](computations/finite_pressure_winding.py)

## Transfer of one wall harmonic

Use the original helical phase \(j\theta-nz\). A source potential \(cU(r)\sin(j\theta-nz)\) has \(U=U_j(n,r)\) regular at the origin and normalized as in the packet. The outer cosine displacement has coefficient \(h=cU'(b)/n\) because \(\partial_z h_{\rm wall}=\partial_r f\). Let \(v\) be the cosine displacement of the free interface. The signed equilibrium frequencies on the core and the two shell faces are
\[
F_i=-n,\qquad F_a=-n B_e+jK/a^2,\qquad F_b=-n B_e+jK/b^2,\qquad
B_e=\sqrt{1-3s/4},\quad K=a\sqrt{s}.
\]
All \(F_a,F_b\) are strictly negative in the checked box. Using the real part of \(e^{i(j\theta-nz)}\) for displacement, core tangency gives \(\varphi_-(a)=i F_i vU(a)/U'(a)\). The shell data from total-pressure balance and tangency are
\[
 \varphi_+(a)=\frac{i v}{F_a}\left(F_i^2\frac{U(a)}{U'(a)}-\frac{K^2}{a^3}\right),
 \qquad \varphi_+'(a)=i F_a v,\qquad \varphi_+'(b)=i F_b h .
\]
The negative term comes from differentiating the exterior magnetic pressure \(K^2/(2\mu_0r^2)\) at the displaced interface. The sign of the term linear in \(K\) in \(F_a,F_b\) follows from the declared helicity.

Write \((C,D)\) for the bottom row of the radial evolution matrix from \(a\) to \(b\) of the state \((u,ru')\). Then \(b\varphi_+'(b)=C\varphi_+(a)+Da\varphi_+'(a)\). The core sine coefficient is \(nv/U'(a)\). Dividing by the original sine coefficient gives
\[
R_{jn}=\frac{U'(b)}{U'(a)}
  \frac{b F_a F_b}
       {aD F_a^2+C\big(F_i^2 U(a)/U'(a)-K^2/a^3\big)} .
\]
Each interval denominator is positive. All 26 multipliers lie in \([0.995594,0.999564]\) for the millimetre example and \([0.970780,0.992582]\) at the upper gap. The common enclosure over every gap is \([0.955671,1.013673]\). The exact formula reduces to one in the zero-gap limit. At \(s=0\) the transparent interface transmits exactly the original harmonic for any radius, which the checker tests independently for all modes at one positive gap.

## How to reproduce the bounds

The shell radial ODE has off-diagonal entries \(1/r\) and \(n^2r+j^2/r\) and zero diagonal. They are nonnegative. Each iterated integral in its ordered exponential lies entrywise between the corresponding integrals for constant lower and upper entrywise bounds. If those off-diagonal entries are denoted by \(A,B\), respectively, and \(t=b-a\), the bounding constant-matrix bottom row is given by
\[
C=tB\sum_{q\ge0}\frac{(t^2AB)^q}{(2q+1)!},\qquad
D=\sum_{q\ge0}\frac{(t^2AB)^q}{(2q)!}.
\]
The checker verifies \(0\le t^2AB\le1\), uses the first 32 terms and bounds the remainder by twice the first omitted term. The core radial function and its derivative have positive power series and increase with radius for \(j=1,2\). Endpoint Bessel enclosures suffice for any interval of \(a\). The finite packet, its Bessel bounds and the action-rotation formula are imported directly from the original checker. All rounded arithmetic uses directed dyadic endpoints with denominator \(2^{384}\). Square roots use integer square root and outward rounding.

For the all-gap row, divide \(16(b/a-1)/s\in[0,1]\) into 16 equal closed intervals and enclose the 26 transmitted coefficients over each slice. Take the hull slice-by-slice for each mode, form the averaged rotations and enclose the four endpoints. The squaring in the rotation sum makes the action series convex for either sign of each real coefficient. A backward secant in action from \(r=7/16\) to \(15/32\), or from \(1/2\) to \(33/64\), bounds the shear below throughout the corresponding collar. The N-220 longitudinal indices are pairwise distinct. Accordingly the zero-longitudinal-frequency quadratic products have zero angular index, and the second-order core potential adds no transverse mean. This is what permits reuse of the first-packet rotation formula with precisely the transmitted coefficients and the original \(L=2^{-37}\). [Core averaging argument](close-wall.md) · [Source packet checker](../2026-12-09-shaped-wall/computations/finite_packet.py)

From the repository root, run

~~~sh
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/finite_pressure_winding.py
~~~

This certificate uses standard-library Python and rational bounds. The shape and KAM implications still rely on the analytic continuum arguments. For the particle problem there is one additional deduction at this same \(s,a\). The transmitted first-order strength on \(r=1/2,\theta=0\) has at least one nonzero longitudinal harmonic, since \(R_{jn}>0\), \(U_j(n,1/2)>0\), at least one original coefficient is nonzero, and each frequency occurs only once. A regular level in its range therefore defines an axial mirror. Choosing the position and pitch cuts from this transmitted packet before following any trajectories gives the companion deterministic finite-bounce estimate at each fixed pair. Its birth fraction, bounce constants and amplitude threshold have no numerical lower bounds from this calculation. An all-time three-dimensional magnetic-strength well would require further information on the transverse derivatives. [Finite-bounce estimate and its hypotheses](stable-core-wells.md)
