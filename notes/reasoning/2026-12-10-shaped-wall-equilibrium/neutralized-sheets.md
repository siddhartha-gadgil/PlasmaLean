# Two opposite current sheets and the force needed to bend them

Two movable sheets can cancel the net toroidal current and avoid the long-wavelength kink of the single-sheet reference cylinder. A guide-field choice below gives nonnegative ideal energy for **every real axial wavenumber**, including all full-device Bloch modes. Its two concentric interfaces nevertheless cannot continue to the N-220 bent wall near that reference state at their fixed pressures and periods. The obstruction is a transverse force proportional to the integrated pressure excess plus the magnetic energy of the trapped poloidal field. Both the positive and the negative conclusions depend on the model below.

## A straight equilibrium with zero total current

Use a straight circular cylinder of period \(2\pi N\), with a fixed conducting wall at radius \(R\), and two free interfaces at \(0<a<b<R\). In the core, intermediate annulus and exterior annulus, prescribe the harmonic one-forms
\[
 A_c\,ds,\qquad A_s\,ds+K\,d\theta,\qquad A_o\,ds .
\]
The meridional periods of the two sheets give opposite signed axial currents \(2\pi K/\mu_0\). The total enclosed axial current is exactly zero. With region pressures \(p_c,p_s,p_o\) the static jump laws are
\[
 2\mu_0(p_c-p_s)=A_s^2+K^2/a^2-A_c^2,\qquad
 2\mu_0(p_s-p_o)=A_o^2-A_s^2-K^2/b^2.
\tag{1}
\]
These follow from continuity of \(p+|B|^2/(2\mu_0)\) across each magnetic interface. Azimuthal sheet currents may also be present if the axial periods differ.

For the positive straight example choose \(A_s=0\), \(A_o=A_c>0\) and \(A_c^2>K^2b^2/a^4\), with \(K\ne0\). The middle field is purely poloidal and nonzero throughout its annulus. Setting \(p_o=0\) gives \(p_s=(A_c^2-K^2/b^2)/(2\mu_0)>0\) and \(p_c=K^2(a^{-2}-b^{-2})/(2\mu_0)>0\). The middle plateau is hotter in pressure than the core. For example \(a=3/4,\ b=7/8,\ R=1,\ A_c=A_o=1,\ K=1/32\) works. The outer and core guide periods agree, while the axial guide is removed in the middle region. This makes a finite internal change in field direction even for small \(K\).

## Energy bound for every axial phase

Use the static, isotropic ideal-MHD interface energy with rigid outer wall, flat gas pressure in each open region, positive density in plasma and a possible vacuum exterior. Write the common radial displacement of each interface as \(v_a,v_b\) times \(e^{i(m\theta+ks)}\). Full-device periodicity gives \(k=\ell/N\) for any integer \(\ell\). In these formulas the same positive angular, axial and \(1/(2\mu_0)\) factors are omitted throughout. Each bulk magnetic energy is the norm squared of a divergence-free perturbation. Its lower bound for specified normal trace is the harmonic Neumann energy, by orthogonal projection. This only enlarges the set of allowed perturbations and is valid for a lower bound on ideal energy. The gas compression term is nonnegative. The jumps of the equilibrium normal derivative of total pressure give the two surface terms \(-K^2|v_a|^2/a^2+K^2|v_b|^2/b^2\), including the cylindrical surface areas. [Bernstein et al., energy principle](https://doi.org/10.1098/rspa.1958.0023) · [Hole, Hudson and Dewar, multi-interface cylinder](https://doi.org/10.1088/0029-5515/47/8/004) · [Mills, Hole and Dewar, ideal and relaxed perturbations](https://doi.org/10.1017/S0022377809008095)

Put \(m=|m_{\rm signed}|\ge1,\ x=v_a/a,\ y=v_b/b,\ t=m\log(b/a)\). With \(A_s=0\), the annular Neumann data are independent of \(k\): the physical radial perturbations at the two faces are \(im_{\rm signed} K v_a/a^2,im_{\rm signed} K v_b/b^2\). At \(k=0\), integration of the radial modes \(r^{\pm m}\), including the opposite outward normals, gives the annular energy plus the two surface terms
\[
 K^2\big[(m\coth t-1)|x|^2+(m\coth t+1)|y|^2
       -2m\,\mathrm{csch}\,t\,\mathrm{Re}(\bar x y)\big].
\tag{2}
\]
Equivalently set \(q=\log(r/a)\), solve \(u_{qq}=m^2u\) with \(u_q(0)=im_{\rm signed}Kx,\ u_q(\log(b/a))=im_{\rm signed}Ky\), and use the endpoint work. Both diagonal entries of (2) are positive and its dimensionless determinant is \(m^2-1\). Its only zero for nonzero boundary displacements is \(m=1,\ v_a=v_b\), the common transverse translation.

For arbitrary \(k\), the annular potential form contains the additional term \(k^2\int_a^b |u|^2r\,dr\), at most \(k^2 b^2/m^2\) times its \(k=0\) form. Duality for its fixed Neumann data gives \(E_s(k)\ge\eta E_s(0)\), with \(\eta=m^2/(m^2+k^2b^2)\). By (2), the possible uncovered negative energy is at most \((1-\eta)K^2|v_a|^2/a^2\). The core guide contributes at least \(a A_c^2 k^2 N_c(m,k)|v_a|^2\), where \(N_c\) is the outward core Neumann-to-Dirichlet multiplier. The unit boundary trace trial \((r/a)^m\) bounds the minimum Dirichlet energy and gives
\[
 a N_c(m,k)\ge \frac{a^2}{m+k^2 a^2/(2m+2)} .
\]
Thus \(A_c^2>K^2b^2/a^4\) suffices at all \(m\ge1\) and all \(k\). Indeed \([m+k^2a^2/(2m+2)]/[m^2+k^2b^2]\le1\). At \(k\ne0\) the two-interface form is strictly positive on nonzero interface displacements, also when \(v_a=0\) by the outer positive surface term. For \(m=0,\ k\ne0\), the constant unit-trace trial in the core yields \(a k^2 N_c(0,k)\ge2\), so \(2A_c^2|v_a|^2\) alone covers the negative term. At \(m=k=0\), ideal flux freezing in the core gives \(Q_z=-A_c(r\xi_r)'/r\). Cauchy–Schwarz gives \(\int_0^a|Q_z|^2r\,dr\ge2A_c^2|v_a|^2\) again. This last mode keeps its flux constraint even though its Neumann normal data vanish.

This proves nonnegative ideal second variation in the straight cylinder for arbitrary \(N\). Common translations are exact neutral modes, and nearby long wavelengths prevent a device-length-independent gap. In a straight cylinder an eccentric translation of the core and middle annulus is still an exact equilibrium, since the exterior axial field remains tangent to every translated interface. Neither strict displacement coercivity nor nonlinear stability follows from this estimate.

## The centered branch fails the bend compatibility

Return to arbitrary constant \(A_s\) for the next computation. Normalize the static stress residual on each interface as exterior magnetic squared strength minus interior magnetic squared strength, divided by two, minus the prescribed pressure difference times \(\mu_0\). Pair its linearization with the common horizontal-translation displacement \(v_a=v_b=\cos\theta\), using flat interface weights \(a,b\). For \(m=1,k=0\) the static operator is self-adjoint in those weights and annihilates this translation. Static uniform-radius variations have nonzero diagonal derivatives \(-K^2/a^3,+K^2/b^3\) at fixed periods and pressures. Those variations need not conserve frozen flux and their signs serve a different purpose from the ideal energy test.

In the physical bending metric \(dx^2+dy^2+(1+\kappa x)^2ds^2\), the axial one-form \(A_i ds\) is harmonic on any \(s\)-independent concentric region. Its half-squared strength varies at first order by \(-A_i^2 r\cos\theta\). The annular poloidal form requires the correction \(\kappa d(v(r)\sin\theta)\) from the weighted divergence. The radial equation and Neumann boundary conditions are
\[
  v''+v'/r-v/r^2=K/r,\qquad v'(a)=v'(b)=0.
\]
Its general solution is \(Kr\log r/2+Cr+D/r\), with \(D(1/a^2-1/b^2)=-K\log(b/a)/2\). Thus \(v(a)/a-v(b)/b=-K\log(b/a)\). The poloidal half-squared strength varies by \(K v(r)\cos\theta/r^2\). The two terms are orthogonal to the axial field. Omitting the common positive angular and axial integrals, the translation projection of the first bend derivative is therefore
\[
 (A_c^2-A_s^2)a^2+(A_s^2-A_o^2)b^2-K^2\log(b/a).
\tag{3}
\]
By (1), its vanishing requires
\[
  2\mu_0\left[a^2(p_c-p_o)+(b^2-a^2)(p_s-p_o)\right]+K^2\log(b/a)=0.
\tag{4}
\]
Both contributions have the same strict sign if both plateaux meet or exceed the exterior pressure and \(K\ne0\). This includes the nonmonotone profile of the energy-stable example.

For N-220, \(\kappa/\epsilon^2\to\lambda>0\). Leading outer-wall Fourier forcing has **one signed transverse helicity per positive longitudinal frequency** and no longitudinal mean. On the concentric flat domains the shape derivative preserves the pair of Fourier indices. At order \(\epsilon^2\) a product can contribute to longitudinal frequency zero only when its two original longitudinal frequencies are opposite. Their angular indices must then also be opposite, so the product has angular index zero. The prescribed second-order wall displacement also has zero longitudinal mean. Consequently there is no horizontal-translation projection from pure shaping at order \(\epsilon^2\). First-order common translations have angular indices \(\pm1\) at zero longitudinal frequency. Their quadratic products also have zero projection onto horizontal translation, and mixed products with the wall modes have nonzero longitudinal frequency. Equation (4) is thus necessary for a differentiable centered continuation having no additional unforced first-order modes. [N-220 wall frequency and second-order prescriptions](../2026-12-09-shaped-wall/packet-certificate.md)

For the strict straight example the obstruction also applies to solutions approaching the centered configuration without a differentiable path in \(\epsilon\). On the one-cell quotient the nonconstant static graph derivative has precisely the same harmonic and local surface terms used above, with \(k\in\mathbb Z\). It is elliptic of order one because the directions on each interface are nonparallel and nonzero. Coupling across the distant interface is smoothing. Equations (2) and the strict nonzero-mode bound exclude every kernel direction except the two translations. The uniform-radius block is invertible. The familiar fixed-domain harmonic Neumann map has the shape derivatives required to second order at sufficiently high smooth graph regularity. These are the same chart and elliptic-regularity assumptions as in the one-interface proof. [Fixed-domain shape map](ift-check.md)

Use the two-dimensional manifold of exactly translated reference equilibria to parametrize the kernel by the common center \(d\). The complementary derivative stays invertible near \(d=0\); the implicit function theorem solves the range equations locally. Project the remaining stress onto the translation cokernel at that translated reference. Its residual \(G(d,\epsilon,\kappa)\) vanishes at \((d,0,0)\) for every small \(d\). The derivative \(G_\epsilon(d,0,0)\) vanishes there as well, since the translated reference is still independent of \(s\) and every first-order outer-wall mode has nonzero longitudinal frequency. Therefore
\[
 G(d,\epsilon,\kappa)=\epsilon^2 U(d)+\kappa V(d)+o(\epsilon^2+|\kappa|)
\]
locally uniformly in the center (terms quadratic in \(\kappa\) and mixed terms are absorbed). The angular selection rule gives \(U(0)=0\). The horizontal component of \(V(0)\) is (3) up to a nonzero normalization. Along any proposed solution with \(d\to0\) and \(\kappa/\epsilon^2\to\lambda>0\), the scaled residual would tend to \(\lambda V(0)\ne0\). This excludes the specified near-centered, one-cell-periodic equilibrium family on the actual fixed wall. The stability test, in contrast, allowed perturbations of the *full* device period. These are distinct uses of periodicity.

The calculation identifies two separate design decisions. Removing the guide in the middle region can stabilize all straight-device Bloch modes at exact current neutrality. A concentric pair with these positive plateaux then lacks the transverse force to bend into the prescribed wall. A different limiting center \(d_*\) would require solving \(U(d_*)+\lambda V(d_*)=0\), followed by a nondegenerate center derivative and an independent energy test. An outer wall with different helicities sharing the same longitudinal frequency could supply a nonzero translational component of \(U(0)\), changing the wall recipe itself. Neither alternative has been established for a finite-pressure shaped equilibrium here.
