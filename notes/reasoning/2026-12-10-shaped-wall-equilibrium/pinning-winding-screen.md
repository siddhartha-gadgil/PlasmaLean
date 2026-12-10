# Positive translation stiffness and both target rotations at intermediate coupling

Fix the N-220 outer wall, \(R=1,\ b=999/1000,\ A_c=A_o=1,\ A_s=0\). Choose \(\Lambda=10\), take a sufficiently small fixed middle thickness \(\delta=b-a>0\), and set \(K^2=10\delta\). The same current-neutral branch then has positive projected periodic translation stiffness and the prescribed rotations \(\sqrt2/8,\sqrt2/2\) on **two different interior collars**. The reduced centered thin-layer Hessian lies between \(5.0465\,10^{18}\) and \(5.2894\,10^{18}\) in the normalization of the eccentric force. The absolute size reflects the N-220 packet amplitude. The equilibrium stiffness carries a further factor \(\epsilon^2\). The certificate gives no operational pressure floor or bound on all Bloch modes. The passage to a finite shaped torus uses the companion smooth free-boundary and KAM arguments. [Eccentric shape force](eccentric-response.md) · [Uniform thin-layer continuation](neutral-winding.md)

## The interface as a source layer

In one axial Fourier sector \(n>0\), let \(S_d\) be the radius-\(b\) circle with center \(d\) inside the fixed disk of radius \(R\). The full-disk Neumann solution for the wall load is \(\phi^0=B_{jn}I_j(nr)e^{ij\theta}\), dropping a common phase. For the supplied coefficient \(c_{jn}\) of the regular radial basis \(U_j\), \(B_{jn}=2^j j!c_{jn}/n^j\). Different \(n\)'s are orthogonal in energy, with a single angular order \(j\) per \(n\). The core and outer potential variations have respective outward radial derivatives \(i nA v_a,i nA v_b\), measured in the direction of increasing radius. Changing both \(v\)'s together while fixing their difference forces the two potential traces to agree. Thus the common potential on the full disk is
\[
 \phi=\phi^0+G_d\sigma,\qquad \sigma=i nA(v_a-v_b),
\]
where \(G_d\) is the screened Neumann single-layer potential for \(-\Delta+n^2\). Its normal derivative on the two sides differs by \(\sigma\) (interior minus exterior). Use \(S\) for its positive trace operator and the angular scalar product with arclength factor \(b\). An overall common real-mode angular factor is normalized to one, as in the eccentric force calculation. The excess axial-field energy at prescribed \(\sigma\) is \(2\Re\langle\phi^0,\sigma\rangle+\langle\sigma,S\sigma\rangle\), by Green's identity. The thin middle layer adds \(\langle\sigma,P\sigma\rangle\), with diagonal entries
\[
 P_m=\frac{\Lambda m^2}{b^2(nA)^2(m^2+n^2b^2)} .
\]
In particular \(P_0=0\), even at large coupling. The optimized energy change and the stationary core trace are respectively
\[
 -\langle\phi^0,(S+P)^{-1}\phi^0\rangle,\qquad
 P(S+P)^{-1}\phi^0 .
\]
These expressions follow by completing the square and substituting \(\sigma=-(S+P)^{-1}\phi^0\). The prescribed-wall work is already included through \(\phi^0\); the equilibrium periods stay fixed. [Thin-layer quadratic energy, equation (2)](neutral-winding.md)

## Only the adjacent angular orders enter

Write \(I_m=I_{|m|}(nb)\), \(q_m=K_{|m|}(nb)/I_m\), \(\beta_m=-K_{|m|}'(nR)/I_{|m|}'(nR)\), \(p_m=P_m/(b I_m^2)\), \(D_m=q_m+p_m\), \(W_m=1/(D_m+\beta_m)\). At \(d=0\) the core amplitude is multiplied by
\[
 t_{jn}=p_j W_j. \tag{1}
\]
For a shift \(d\) along the positive \(x\) axis let \(T_{\ell m}=I_{\ell-m}(nd)\). Regular screened cylindrical harmonics translated to the circle have precisely these coefficients times \(I_m\). This follows directly by expanding \(\exp(n x\cdot e_\alpha)\) in angular Fourier series before and after the translation. In the free-space Green function the trace on the translated circle is diagonal \(b I_m K_{|m|}(nb)\); its smooth Neumann correction at the outer circle is \(b\,\mathrm{diag}(I_m)T^*\mathrm{diag}(\beta_m)T\mathrm{diag}(I_m)\), obtained by cancelling the outer radial derivative harmonic by harmonic. The energy decrease per mode, with positive sign for its magnitude, is therefore
\[
 |B_{jn}|^2\big[T(D+T^*\beta T)^{-1}T^*\big]_{jj}.
\]
Fourier series of the screened Green function and its regular interior corrections converge in neighborhoods separated from the wall. Center derivatives can equally be obtained in the original, unscaled trace problem: the first derivative couples only orders \(j\pm1\), the second only \(j,j\pm2\). [Modified Bessel addition theorems](https://dlmf.nist.gov/10.44)

To compute the quadratic coefficient put \(s=nd/2\) and \(X_{m,m\pm1}=1\), all other entries zero. In the second-order jet \(T^{-1}=1-sX+s^2X^2/2\). The inverse matrix for the displayed \(jj\)-entry can be written \(T^{-*}DT^{-1}+\beta\). Its \(s\)-coefficient on adjacent indices is \(-(D_j+D_m)\); its \(s^2\)-coefficient on the \(jj\) diagonal is \(\sum_{m=j\pm1}(D_j+D_m)\). Expanding the inverse gives the scalar pinning coefficient in \(U=\tfrac12\nabla_d E_{\min}\):
\[
 H=-\sum_{j,n}\frac{n^2|B_{jn}|^2 W_j^2}{4}
    \sum_{m=j\pm1}(D_j+D_m)\big[(D_j+D_m)W_m-1\big]. \tag{2}
\]
All jet manipulations here can be made on a finite block padded beyond \(j\pm2\); the differentiated trace equations give the same \(jj\)-entry. No bound on the inverse of an infinite rescaled matrix is needed. Rotations of the displacement only change each incident harmonic by a complex phase, so \(D_d U(0)=H\,\mathrm{Id}\).

## Numerical bounds using only positive series and rationals

No second-kind Bessel function needs numerical evaluation. For \(m=j\pm1\), adjacent-order Wronskians and the radial Wronskian give
\[
 D_j+D_m=\frac1{nb I_j I_m}+p_j+p_m,\quad
 W_m^{-1}=p_m+\frac{1}{nR I_m(nR) I'_m(nR)}
                      +\int_b^R\frac{dr}{r I_m(nr)^2}.
\]
Here the \(I\)'s having an explicit argument denote ordinary Bessel functions. The positive integrand decreases, so multiplying its two endpoint values by \(R-b\) gives lower and upper bounds. The remaining evaluations use the original positive Bessel series with geometric tail bounds, the exact interpolation equations of the 26 N-220 modes, and outward 384-bit dyadic arithmetic. As an independent check of the sign and normalization, in the joint *auxiliary* limit \(\Lambda=0,\ b\uparrow R\) equation (2) reproduces \(\tfrac12\sum|\partial_r\phi^0(R)|^2\) to relative interval width less than \(2\,10^{-9}\). This value also follows directly from the mixed Dirichlet shape calculation. [Wronskians](https://dlmf.nist.gov/10.28) · [Original exact packet](../2026-12-09-shaped-wall/packet-certificate.md) · [Reproducible checker](computations/pinning_winding.py)

Use (1) to multiply every original coefficient before applying the square formula for the centered averaged rotation. The physical rotation is \(2^{-37}\Omega(r)\) in turns per full toroidal circuit. For \(\Lambda=10\) the enclosures are

| Radius about the core center | Rotation in turns |
| --- | --- |
| \(3/4\) | \([0.037398,0.037445]\) |
| \(25/32\) | \([0.102214,0.102347]\) |
| \(13/16\) | \([0.286827,0.287213]\) |
| \(53/64\) | \([0.485132,0.485797]\) |
| \(27/32\) | \([0.825720,0.826872]\) |

Take the first collar \([25/32,13/16]\) and the second \([53/64,27/32]\). Squared endpoint comparisons bracket the two exact Diophantine targets. The same positive-series argument as for N-220 makes the rotation increasing and convex in \(I=r^2/2\); backward secants give derivatives greater than \(2.70\) and \(15.4\) throughout the respective collars. Radial clearance to \(b\) exceeds \(0.155\) at the outer endpoint. Relocating the collars is necessary for this limiting witness. At \(17/32\), the outermost original radius, the rotation is \([0.000073,0.000074]\), below both prescribed targets. Run the checker with no arguments for the witness, or pass a rational \(\Lambda\) and radii for further tests. For the same gap \(\Lambda=100\) already gives strictly negative \(H\).

## Transferring both strict margins

First take \(\delta\downarrow0\) at the fixed \(\Lambda=10\), independently of the wall-amplitude limit. For each of the finitely many modes required by (1)–(2), the exact middle-annulus Neumann energy converges to \(P_m|\sigma_m|^2\) in arclength normalization and both local terms are \(O(\delta)\). Positive axial Neumann energies make the two-displacement blocks at \(d=0\) invertible. Thus their solutions and the centered force derivative converge in the finitely many jet blocks above. The uniform center estimates in the companion analysis apply to every fixed finite positive \(\Lambda\): the \(O(\Lambda\delta)\) negative part of the middle form is absorbed by the core bound, while the difference of exterior operators at two nearby centers is smoothing because the outer wall is a fixed positive distance away. This gives uniform higher center derivatives of the forced states and reduced force. The first bend force is \(-[(b^2-a^2)+K^2\log(b/a)]e_x\). With the prescribed bend ratio \(2^{37}\), the reduced force therefore has a simple equilibrium center \(d_\delta=O(\delta)\) on the positive \(x\) side, retaining positive derivative.

At \(d_\delta\), angular mixing and the mean second-order core potential must be included. The averaged core tangency condition eliminates \(\partial_z v_2\) exactly; all other mean Neumann terms are quadratic in the smooth first-order data. At \(d=0\) their mean is axisymmetric and gives zero mean transverse gradient. The uniform angular estimates and the separation of both collars from the edge bound the eccentric correction by \(C_k|d_\delta|\) in each required interior \(C^k\) norm. Consequently the averaged maps can be made arbitrarily close on these collars to the **specific centered \(\Lambda=10\) twist**. Choose a small \(\delta>0\) satisfying this tolerance and both pressure and stiffness margins, then keep \(\delta,K\) fixed. The one-cell free-boundary reduction and \(N=\lceil 2^{-37}\epsilon^{-2}\rceil\)-iterate averaging followed by the intersection-property invariant-circle theorem give both exact rotations for sufficiently small \(\epsilon>0\). This uses the same regularity and KAM hypotheses as the companion construction; it does not assume the eccentric average is integrable. [Second-order mean and transfer estimates](neutral-winding.md) · [Fixed-device invariant-curve argument](../2026-12-09-shaped-wall/05_final_manuscript.md)

For this sequence \(p_c=K^2(a^{-2}-b^{-2})/(2\mu_0)\sim 10\delta^2/(\mu_0 b^3)>0\), and the enclosed toroidal currents on the sheets cancel exactly. The two winding targets, positive pressure, and positive periodic translation coefficient belong to the same shaped equilibrium in the stated perturbation regime. Dynamic stability for long-wave Bloch perturbations, thermal operation, and the original mirror-well conditions require additional tests. The scalar-sector calculation is reproducible interval arithmetic; the shape, averaging and KAM arguments are analytic and have not been formalized in Lean here.
