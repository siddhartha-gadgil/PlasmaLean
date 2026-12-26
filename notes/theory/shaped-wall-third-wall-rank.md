# Two harmonics exclude arbitrary grazing retuning of the prescribed cold layer

| Field | Value |
| --- | --- |
| ID | N-454 |
| Kind | Rank of three measured surface functions on the actual weakly shaped torus |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-456 fixed degree-five packet and Neumann expansion, N-447 prepared layer, N-451 pressure-weighted anisotropy, N-453 angular slope formula |
| Requires | Sufficiently small positive shaping for the fixed unit-radius packet, the physical N-453 second time trace and regularity, position-independent angular and radial profiles in the material frame, scalar pressure at least 480652 Pa, charged inertia at most 0.52 kg/m³ and gross specular incidence at most 600 W/m². |
| Produces | A third-order incompatibility independent of the number and signs of angular notches and of the third and higher normal derivatives of the initial phase density that preserve the stated trace conditions. |
| Status | Lean checks the radial series tail comparison, leading Fourier minor, exact elimination, stability of independence and contradiction with nonzero anisotropy. Surface expansions, identification of the physical angular law and the projection limits are manuscript calculations. |
| Last updated | 21 December 2026 |

On the prescribed weakly shaped wall the angular profile cannot be repaired merely by adding further grazing notches. **Three independent surface measurements force the pressure-weighted velocity anisotropy to vanish.** The measured pressure and heat force that anisotropy to be strictly negative. This test uses the second time trace at the material. It continues to apply when a cubic change inside the gas removes the separate grazing or magnetic obstruction. [Original launch](shaped-wall-grazing-notch.md) · [Cubic stress adjustment](shaped-wall-third-reflection.md) · [Magnetic adjustment](shaped-wall-third-magnetic-response.md) · [Lean checks](../../PlasmaLean/Design/ThirdWallRank.lean)

## Separate the geometric factors

Let \(L=\nabla_T N\) for inward unit normal \(N\), \(\kappa=\mathrm{tr}\,L\), \(G=\det L\) and \(H\) the tangent harmonic guide. Define
\[
 C=\kappa^3,\qquad D=\kappa G,\qquad
 M=\kappa |H|^2+2L[H\times N,H\times N].
\]
For each even zonal wall profile \(A_s(r,u)\) use \(J_j=\int_{-1}^1 u^j(1-u^2)A_s'(r,u)/u\,du\) with derivative in pitch. The profiles have \(J_0=0\) at each radius, are flat in an open grazing band and have the same coefficients in every local normal frame. Use the N-447 linear inward extension and the second-order data giving N-453's second time trace, including the signed inflow with zero curvature moment. Write \(X,Z\) for the integrals of \(J_{-2},J_2\) against \(2\pi r^2 w_s V_s^2 dr\) summed over species, and \(Y\) for the same integral of \(J_{-2}\) with the additional weight \(q_s^2/r^2\). All three are constants over the wall. N-453's third reflection and the zero normal slope of the second pressure derivative require
\[
        (5X+3Z) C +(-12X+20Z) D + 6Y M =0 .                         \tag{1}
\]
The identity uses the angular integrations and the prescribed first two normal derivatives there. The sign of the derivative of \(A_s\) can change arbitrarily often. Neither the proof of (1) nor the rank argument uses a common angular cutoff width across energies when the integrations are justified. Integration by parts gives \(Z=2b\) for the pressure-weighted normal-minus-tangential velocity moment of N-451. In particular \(Z<0\) under the stated wall bounds. [Second time trace and its angular integral](shaped-wall-third-angular-obstruction.md) · [Moment sign](shaped-wall-third-reflection.md)

## The mean and two Fourier projections

Normalize the leading guide strength and minor radius to one. Uniform dilation scales \(C,D\) by the inverse cube of length and \(M\) by inverse length times field strength squared. Independence is invariant under these nonzero scalings. In cell angle \(\theta\) and axial coordinate \(s\), use the graph \(1+\epsilon h+O(\epsilon^2)\) and harmonic potential \(s+\epsilon f+O(\epsilon^2)\). Bending enters at second order. This is the fixed N-456 packet, with the cell and field expansions pulled back to the reference wall. Use coordinate Fourier integrals on that cell, so there is no perturbed area weight in the projections. [Wall and harmonic expansion](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

At zero shaping \(L=\mathrm{diag}(-1,0)\) in the meridional and axial orthonormal frame. Its variation is \(\nabla^2 h+\mathrm{diag}(h,0)\). The tangential field components vary by \((f_\theta,f_s)\). Thus
\[
 (C,D,M)_0=(-1,0,-3),\qquad
 \delta\kappa=(1+\Delta)h,\quad
 \delta C=3\delta\kappa,\quad \delta D=h_{ss},\quad
 \delta M=\delta\kappa+2(h+h_{\theta\theta})-6f_s .
\]
In particular the constant column can be removed by replacing \(M\) by \(M-3C\). On the mode \(h=H_n\cos(\theta-ns)\), \(f=F_n\sin(\theta-ns)\) at radius one, the two variation coefficients are
\[
    \delta D=-n^2 H_n,\qquad
    \delta(M-3C)=8n^2H_n+6nF_n .
\]
The first normal-graph condition \(h_s=f_r\) gives \(nH_n=R_n F_n\), \(R_n=nI'_1(n)/I_1(n)\). For \(n=1,3\), both amplitudes are nonzero. In units of \(2^{-48}\) the physical \(H_1\) lies between \(-941658590981012\) and \(-941658590981011\), and \(H_3\) between \(8597123489937328\) and \(8597123489937329\). These are the first and third rows of the repository's rational interval export, reproducible with the command below. [Coefficient enclosure](../reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py) · [Packet arithmetic](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

~~~sh
python3 notes/reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py --wall
~~~

For an elementary strict separation, put \(a_k=(n^2/4)^k/(k!(k+1)!)\). From the radial power series \(R_n=\sum(2k+1)a_k/\sum a_k\), so the sign of \(R_n-3/2\) is that of \(\sum (4k-1)a_k\). The initial term is \(-1\). For \(n=1\) the positive terms start at \(3/8\) and each successive ratio is at most \(1/4\), so their sum is at most \(1/2\). For \(n=3\) the first positive term alone is \(27/8\). Consequently the two slopes \(-(8+6/R_n)\) are distinct.

Take the matrix of the mean and the two cosine coefficients of \(C,D,M-3C\), with the two cosine rows divided by \(\epsilon\). The limiting mean row is \((-1,0,0)\) and the last two columns of the lower rows have nonzero determinant by the strict separation. The actual matrix is invertible for every sufficiently small positive shaping parameter. Equivalently, eliminate the first column using the actual mean row before testing the two modes. This argument allows the three unknown coefficients to depend on shaping or dilation without any bound on their magnitude.

## Verdict and scope

Equation (1) forces \(Y=0,\ 5X+3Z=0,\ -12X+20Z=0\), whence \(Z=0\), contradicting the measured sign. The exclusion covers the N-447 wall-homogeneous zonal preparation with the N-453 second time trace, including arbitrary smooth changes at cubic and higher normal orders that retain those hypotheses. It holds for every physical dilation in the stated weak-shaping regime. The argument gives an existence threshold in shaping. It does not identify a numerical upper endpoint for that regime. Position-dependent spectra, other second normal derivatives changing the second time trace, and nonclassical reflected solutions require separate tests. The earlier fixed dilute operating pulse has its own finite-window verdict. [Fixed operating preparation](shaped-wall-fixed-pulse-verdict.md)

## A change that removes this obstruction everywhere

Let \(s(y)\) be the normal slope of \(p_{tt}\) **required by third reflection** for the old second time trace, computed by N-453. For a sufficiently weak member the inward trace \(\kappa\) stays uniformly away from zero at each fixed dilation, since the reference cylinder has trace \(-1\) in unit coordinates. In a single occupied radial band change the initial gas by
\[
                  \tfrac12 z^2\,a(y)\,\psi(r)E(u).
\]
Take \(\psi\) smooth, nonnegative and supported strictly inside a compact positive radial band away from zero. Take \(E\) to be the difference of two normalized smooth even bumps in disjoint ordered absolute-pitch intervals away from zero and one, positive on the higher interval. Its integral is zero, its first vector moment vanishes and \(m=\int u^2 E(u)\,du>0\). Therefore all launch radial and first moments throughout the layer are unchanged. The wall heat and wall distribution are identical. Shrinking the collar keeps positivity and occupation. The change to \(\partial_N f_1\) is odd, equal to \(-Vu\,a\psi E\), so the first two reflection tests survive.

The second time trace now gains \(V^2 u^2 a\psi E\), in addition to the term from recomputing \(\nu_t\) by the pressure law of N-447. The latter multiplies \(M_s-f_0\) with vanishing curvature moment. Tangential derivatives of the new coefficient multiply reflection-even angular functions and hence drop out of the odd transport equation. Integration by parts gives \(J_0(u^2E)=\int(1+u^2)E=m\). Set
\[
      W=2\pi m\int r^2 w V^2\psi(r)\,dr>0,\qquad
      a(y)=2s(y)/(\kappa(y)W).
\]
The required slope becomes \(s-\kappa a W/2=0\) everywhere. This explicitly removes the **integrated pressure condition** at the price of changing the second time trace. Unlike the position-independent retuning in (1), this uses an angular change inside the gas that varies along the actual wall. Pointwise third reflection, the changed magnetic response, and subsequent evolution remain to be verified together.
