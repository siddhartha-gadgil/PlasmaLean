# The eccentric two-sheet branch and its long-wave ideal energy

The signs and the single-mode Hessian in the [eccentric equilibrium construction](eccentric-response.md) survive an independent check. With its parameter order and regularity assumptions, the pinning also persists in the full-device ideal interface energy. Two points matter. The static fixed-period form has a negative mean-radius direction which a plasma's frozen axial flux removes. Also the long-wave reduction has two small parameters, wall amplitude and Bloch wave number. The one-cell pinning Hessian alone does not control their mixed term.

## Signs, normalizations and the fixed-current limit

Take the static force as *outer minus inner* total pressure, paired with the normal displacement directed from the inner to the outer region. In magnetic units the first variation of \(J=\sum_i\int(\mu_0p_i+|B_i|^2/2)\), at fixed pressures and circulations, is the **negative** of this force. Here and below apply the same positive average over axial length and division by \(\pi\) as in the equilibrium calculation. The magnetic first variation at fixed spatial coordinates is an exact potential variation, orthogonal to the equilibrium harmonic field because it is divergence-free and tangent. The remaining shape derivative is the boundary integral of the integrand. For a homogeneous axial field \(A\,ds\) this reproduces \(+A^2\,dV/2\) at fixed period. A frozen-flux axial field has a different volume derivative. The ideal restoring form below is the derivative of the force, hence the **negative** Hessian of this static functional, augmented by flux constraints.

The bend derivative has a second and short verification. Differentiating the metric factor \(1+\kappa x\) at a straight, longitudinally invariant reference gives

\[
 \partial_\kappa J=\int x\,[\mu_0p+(T^2-Z^2)/2]\,dx\,dy\,ds
\]

with the stated normalization. An exact potential correction again has zero pairing. Subtract the common exterior integrand and use \(x=d_x+r\cos\theta_d\). Only \(d_x\) survives the angular integration for the two translated circular regions. Thus \(\nabla_d\partial_\kappa J\) has horizontal component

\[
 \mu_0p_c a^2+(\mu_0p_s+A^2/2)(b^2-a^2)+K^2\log(b/a)
 =A^2(b^2-a^2)+K^2\log(b/a)
\]

and vertical component zero. The reduced residual derivative is its negative. It is independent of \(d\) throughout the disk where the outer annulus exists. The argument uses \(A_c=A_o=A,\ A_s=0\) in the displayed substitution.

At \(K=0\) and nonzero forced longitudinal frequency, the stationary static value becomes a center-independent volume term minus \(E(d)/2\), where \(E\) is the energy of the exterior Dirichlet-inner, Neumann-outer scalar solution. Therefore the reduced restoring derivative is \(D^2E/2\). For one real travelling wave \(\operatorname{Re}(g e^{i(j\theta-ns)})\), averaging the product on the axial and angular circle with the prescribed normalization gives the outer work \(R\operatorname{Re}(\bar g\,w(R))\). Translation by \(t\) puts the inner circle at \(b+t\cos\theta-t^2\sin^2\theta/(2b)\). The first correction has shifted traces \(-w'(b)/2\) at each \(j\pm1\). At second order the returning \(j\)-coefficient is \(w'(b)[1/(2b)-(L_{j-1}+L_{j+1})/4]\), using \(w''(b)=-w'(b)/b\). The Wronskian \(Rg W_j(R)=b w'(b)\) then gives

\[
 E(t)=E(0)+t^2 b|w'(b)|^2[1/(2b)-(L_{j-1}+L_{j+1})/4]+O(t^4).
\]

Thus the coefficient written in the companion is \(D^2E/2\), without an extra factor of two. Radiality and evenness hold because each nonzero longitudinal frequency has one wall helicity; translating the center after a rotation acts by a complex phase on that mode. The upper bound on \(L_k\) there gives a strict positive margin for the specified packet.

The order of the static inverse argument also matters. At fixed thickness and fixed positive clearance, the finite set of forced \(n\ne0\) has an axial-guide coercive \(H^{-1/2}\) estimate as \(K\to0\). In coordinates centered on the two circles the shell's order-one operator \(M\) is independent of \(d\). Applying the coercive bound to \((T_0+K^2M)(v_K-v_0)=-K^2Mv_0\), and then differentiating in \(d\), estimates the response in the weaker norm. One does not need a uniform bound on \(M:H^{-1/2}\to H^{1/2}\); that bound would be false. The smooth limiting solution is the argument of \(M\) on the right. After choosing the middle thickness and then a nonzero sufficiently small \(K\), ellipticity and the kernel proof on the full cell give the complementary inverse at this fixed \(K\). The argument does not interchange these two inverses or give a useful pressure or uniform stability threshold as \(K\to0\).

## A lower bound continuous across the trivial Bloch character

Assume the same smooth free-boundary branch and regular chart dependence of the harmonic Neumann problems as in the equilibrium construction, with enough derivatives to expand the forms below to second order. Both plasma subregions have current-free magnetic fields and constant isotropic pressure. Use the static, ideal, perfectly conducting, fixed-wall energy principle with frozen plasma flux, nonnegative adiabatic bulk modulus, magnetic vacuum exterior, and no equilibrium flow. It gives a sum of nonnegative bulk magnetic and compression terms and the interface term \(\sum_i\int_{\Sigma_i}\mu_0[\partial_n p_{\rm tot}]|v_i|^2\) in the same magnetic normalization. Here \(v\) is the interface normal displacement. Variations of zero interface trace have nonnegative energy. This discussion addresses ideal second variation; it makes no claim of a bulk spectral gap or nonlinear or passive resistive-wall stability. [Bernstein et al.](https://doi.org/10.1098/rspa.1958.0023), [Mills, Hole and Dewar](https://doi.org/10.1017/S0022377809008095).

Work in one cell of length \(2\pi\), writing physical Bloch amplitudes as \(e^{iqs}\) times periodic functions with \(-1/2\le q\le1/2\). A cell potential uses \(D_q w=dw+iqw\,ds\). For \(q\ne0\) its constant part can have size \(1/q\). Use the equivalent parametrization of the test-field space

\[
 {\cal D}_q(w,c)=dw+(iqw+c)\,ds,\qquad \int w=0,\quad c\in\mathbb C .
\]

At \(q=0\) this is periodic exact forms plus the axial class. Its \(L^2\) Gram form is coercive in \(\|w\|_{H^1}^2+|c|^2\): the mean-zero Poincaré inequality controls exact forms and \(ds\) has positive distance from that closed subspace, by its nonzero period. Thus the Gram inverse remains bounded and smooth in \(q\) across zero on smooth nearby cells. Apply this argument in each connected bulk region, with metric duals understood.

For outward normal displacement \(v_{\rm out}\) of a given region the boundary load on a test 1-form \(\omega={\cal D}_q(w,c)\) is \(-\int_{\partial\Omega_i}v_{\rm out}B\cdot\bar\omega\). The sign flips on the opposite face. For \(q\ne0\) these test forms are twisted gradients and the equality with the pairing against the physical perturbed field follows from the linearized tangency condition. In the plasma it also follows directly by integration by parts of \(\operatorname{curl}(\xi\times B)\). At \(q=0\) the same integration gives the relation for the axial closed test form by frozen flux. In a perfectly conducting flux-conserving vacuum it follows from the corresponding cut-flux condition. Maximizing \(2\operatorname{Re}(\mathrm{load})-\|\omega\|^2\) over this test space projects out a lower bound for the physical bulk magnetic energy. Add the interface term to obtain a self-adjoint interface form \(A_{\rm reg}(q)\) smooth across \(q=0\). Compressibility terms may be discarded in this lower bound. At exactly zero one can alternatively use only the core axial constraint if the external circuit does not fix the vacuum's axial flux; that endpoint is discussed below.

In the periodic sector let \(h_i=ds+d\psi_i\) be the harmonic axial class orthogonal to exact forms in region \(i\). Orthogonal projection shows exactly

\[
 A_{\rm reg}(0)=A_{\rm stat}
 +\sum_i\frac{|\ell_i(v)|^2}{\|h_i\|^2},\qquad
 \ell_i(v)=-\int_{\partial\Omega_i}v_{\rm out}B_i\cdot h_i .
 \tag{1}
\]

Here \(A_{\rm stat}\) uses periodic gradients only and equals the derivative of the fixed-period static residual on an equilibrium. To check this equality, the first harmonic correction \(\nabla\chi\) has Neumann data \(\operatorname{div}_\Sigma(v_{\rm out}B)\). Pairing the variation of \(B\cdot\nabla\chi\) with \(v\) and integrating by parts gives the positive Neumann energy after taking the outer-minus-inner jump; evaluating the old total pressure on the moved surface gives the stated local interface term. Further conserved cuts in an annulus give nonnegative terms by orthogonalizing their harmonic forms. An incompressible model restricts the allowed displacements; an adiabatic estimate can add \(\mu_0\gamma p|\int_{\partial\Omega}v_{\rm out}|^2/\operatorname{Vol}(\Omega)\) by Cauchy–Schwarz. Dropping those corrections only weakens the sufficient result.

At a flat eccentric center, for the constant radial core displacement \(v_a\) the normalized core axial correction is \(2A^2|v_a|^2\) when the common \(2\pi\) angular factor is omitted. It covers the negative static \(-K^2|v_a|^2/a^2\); the outer-radius term is \(+K^2|v_b|^2/b^2\). The zero-mean angular modes use the [annular form and positive core comparison](neutralized-sheets.md); the exterior energy is nonnegative even on the eccentric annulus. Thus \(A_{\rm reg}(0)\) is positive on a complement of the two common translations. For this assertion \(K\) and both gaps are fixed. Noncollinearity of the adjacent fields gives ellipticity of order one on each interface, and the interaction between separated interfaces is smoothing. The principal form has a positive multiple of \(\sum_{\rm sides}|B_i\cdot\zeta|^2/|\zeta|\) for nonzero surface covectors \(\zeta\). Compactness then gives a positive complementary \(H^{1/2}\) bound. This step also holds if only the core's axial rank is kept at \(q=0\).

## Center stiffness at zero and small nonzero \(q\)

Use the two common Cartesian translations as center coordinates. Eliminate their fixed complementary subspace by the static range equations. At the actual equilibrium, the two tangent vectors \(T_\epsilon\) so obtained are orthogonal to that complement for \(A_{\rm stat}\), even though its complementary block has a negative static mean-radius direction. The static form on these vectors is

\[
 A_{\rm stat}[T_\epsilon]=
  \epsilon^2 DU_K(d_K)+o(\epsilon^2)
\]

as a two-by-two matrix, in the normalization of the companion. The bend contribution has zero center Hessian. At the straight equilibrium each \(\ell_i(T_0)=0\): for axial regions the translation changes no cross-sectional area, and in the middle region \(B\cdot ds=0\). At first order in wall amplitude all forced graphs, fields, harmonic representatives and their center derivatives have nonzero longitudinal index. This is true at every nearby eccentric center, even when angular harmonics mix. A kernel gauge can be fixed by the center coordinates; an additional common translation would also have zero load. Hence

\[
                   \ell_i(T_\epsilon)=O(\epsilon^2).
\]

The imposed-volume and remaining cut-flux loads on these translations likewise vanish to first order. By (1) the rank terms on the center block are \(O(\epsilon^4)\), and their center-to-complement off-diagonal blocks are \(O(\epsilon^2)\). The corrected complementary inverse is uniformly bounded near the chosen flat point, so its Schur correction is \(O(\epsilon^4)\). This argument is necessary: adding a positive square to a form with a negative complementary direction need not increase its *reduced* Hessian. The regularized two-dimensional Schur matrix at \(q=0\) nevertheless retains the strict \(\epsilon^2 DU_K(d_K)\) pinning margin. The same proof using the core rank alone treats the exactly periodic sector under that weaker axial circuit constraint.

At zero wall amplitude and small \(q\ne0\) the straight translation matrix has positive coefficient of \(q^2\). The unperturbed cell operator preserves each longitudinal Fourier index, so the center reduction uses the \(n=0\) sector. For angular order \(|m|=1\), the flat core-plus-middle estimate bounds the form from below by

\[
 q^2\left[
 \frac{A^2a^2}{1+q^2a^2/4}
 -\frac{K^2b^2}{a^2(1+q^2b^2)}\right]|v_{a,m}|^2 .
\]

The remaining sectors have nonnegative energy at small \(q\), including the radius modes by the core mean bound. The lower estimate can be summed before adding the nonnegative eccentric exterior term. The Schur minimizer converges to the flat translation as \(q\to0\), so its two core \(m=\pm1\) amplitudes control the center norm. The preceding coefficient is bounded away from zero by the chosen strict \(A^2a^2>K^2b^2/a^2\). Reflection in \(s\) leaves the straight form unchanged upon \(q\mapsto-q\): the fields in each region are either purely axial or purely poloidal, and the load enters quadratically. Thus the straight center matrix starts with \(q^2D\), \(D>0\).

There is no first-order wall-amplitude contribution to the center matrix at any sufficiently small fixed \(q\), with the center, thicknesses and \(\gamma=\kappa/\epsilon^2\) held as separate parameters. At zero wall amplitude its range-corrected center test fields have only longitudinal index zero. The first variations of the metric pullback from wall and interface shape, the local pressures' normal derivatives, and the two harmonic variational problems all carry nonzero longitudinal indices. Their matrix elements between two such tests vanish by integration over the cell. The bend starts at \(\epsilon^2\). This eliminates in particular an \(i\epsilon q\) antisymmetric term which reality alone would allow. Smooth two-parameter Taylor expansion of the regularized Schur form, or subtraction of its two axis expansions using the vanishing first wall derivative, now gives along the actual equilibria

\[
 M(\epsilon,q)=\epsilon^2 DU_K(d_K)+q^2D+o(\epsilon^2+q^2).
\]

The shape charts can be fixed at the current limiting center before differentiating; the vanishing-index argument holds for all nearby centers. A smooth extension of the bulk-plus-surface form off the equilibrium branch suffices for the mixed derivative. Its identity with the static Hessian was used only at the actual \(q=0\) equilibria. Variation of the center to \(d_K\) and of the bounded bend parameter to \(\lambda\) changes the displayed leading coefficients by \(o(1)\). Both leading matrices are positive. The corrected complementary block stays positive by smoothness. This covers all sufficiently small Bloch characters uniformly at fixed \(K\), even \(q\) comparable to \(\epsilon\) or much smaller.

For \(q\) in a compact part of \([-1/2,1/2]\) away from zero the straight flat comparison is strictly positive on every nonzero interface trace. A longitudinal Fourier sector uses \(k=n+q\ne0\). The core and shell bounds exclude its kernel also at the eccentric center. Uniform first-order ellipticity, compactness in the cell, and continuity in \(q\) give a uniform positive minimum there which survives small shape perturbations. Thus all discrete full-device characters \(q=\ell/N\bmod 1\) have nonnegative ideal second variation, and the interface-trace part is strictly positive on each sufficiently small branch member. Bulk degeneracies with zero trace can remain. The estimates depend on the small fixed \(K\), the middle thickness, outer clearance and the positive pinning eigenvalues; they do not cover a joint vanishing-current or vanishing-thickness limit, magnetic diffusion in a real wall, kinetic-sheet realization, or a finite-pressure transport performance claim.

In particular the spectral argument applies **at each fixed** \(\delta=b-a>0,\ K^2=10\delta\) for which the actual branch has a simple root with positive center Hessian and the stated regular expansion. The flat inequality becomes \(A^2 a^4>10\delta b^2\), true for sufficiently small \(\delta\) at fixed positive \(A,b\). This application places no further upper bound on the ratio \(K^2/\delta\). A pinning or winding calculation performed only in the thin-layer limit needs its own finite-\(\delta\) error control, including the unpenalized angular mean in the middle Neumann response. Verified core twist and survival of invariant surfaces would be independent additions to the ideal stability result.
