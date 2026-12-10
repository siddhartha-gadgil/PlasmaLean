# Starting a smooth force-free mantle on the actual shaped wall

| Field | Value |
|---|---|
| ID | N-312 |
| Kind | Nonlinear boundary-current lower bound and a linearized resonance test |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-220 for the physical wall packet, N-294 for smooth vacuum continuation, N-305 for the current-free interior collar, N-309 for the independent kinetic matching test |
| Status | The manuscript derives the exact conservative transport, radial mode equations and wall-flux estimate on the full Euclidean torus. Lean checks the signed divisor and drive, removal of the differentiated flux, Grönwall propagation and consequences of the nonlinear estimate. |
| Last updated | 11 December 2026 |

An order-\(\epsilon\) change of the magnetic field outside the N-305 pressure core cannot close the actual N-220 wall with a parallel current that vanishes with \(\epsilon\). More generally, if both the departure of the field from the natural circular vacuum reference and its normalized parallel-current factor are small, **their product must be at least \(c\epsilon\)**. Thus at least one is of order \(\sqrt\epsilon\) or larger. The assertion covers smooth nonanalytic current profiles, arbitrarily thin onset layers and full-device fields that break the wall's cell symmetry. It uses no derivative of the current factor and no differentiability in the family parameter. It leaves finite-amplitude and stronger-current continuations open. [N-305 equilibrium](shaped-wall-dirichlet-pressure-pedestal.md) · [N-220 wall coefficients](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Lean proofs](../../PlasmaLean/Design/MantleOnset.lean)

## Reference field and measured harmonic

Measure lengths in minor lengths \(\ell\), fields in \(B_*=5\) T, and let \(s\) have period \(2\pi N\). The Euclidean metric and actual wall are
\[
 dr^2+r^2 d\theta^2+h^2 ds^2,\quad h=1+\kappa r\cos\theta,\quad
 \kappa=1/N\le 2^{37}\epsilon^2,\qquad
 r=w=1+\epsilon H(\theta,s)+\epsilon^2 K(\theta,s).
\]
Both \(H,K\) repeat with \(s\)-period \(2\pi\). In the normalized orthonormal frame let \(B=(U,V,W)\) be the radial, poloidal and longitudinal components. On \(r_*=0.80\le r\le w\), take the **straight-limit** reference
\[
 B_c=(0,T(r),Z),\qquad T(r)=\Gamma/r,\qquad
 |\Gamma|\le0.1,\quad 0.98\le Z\le1.1 .
\]
The constants can depend on \(\epsilon\) within these bounds. This is exactly the type of vacuum collar from N-305 in the straight limit: \(q'=r^{-1}\int_0^{0.68}tS(t)dt\), the toroidal guide is constant there, and the pitch scale can be chosen arbitrarily small. The curved N-305 field need not coincide with \(B_c\). It is axisymmetric and current-free near \(r_*\). These facts give precisely the zero initial nonaxisymmetric modes needed below.

Let \(d=\sup\max(|U|,|V-T|,|W-Z|)\) in this annulus and \(A=\|\alpha\|_\infty\), where \(\operatorname{curl}_gB=\alpha B,\ \operatorname{div}_g B=0\). Assume the smooth field matches the N-305 core at an interior radius in its current-free collar, and is tangent to the actual wall. If \(d\le0.1\), \(B\) never vanishes, and zero Lorentz force ensures the stated proportionality with smooth \(\alpha\). In SI the factor is \(|\alpha|=\mu_0\ell|J_{\rm phys}|/|B_{\rm phys}|\) for parallel current. A fixed dimensionless lower bound is not a fixed SI current-density lower bound under dilation.

Use the normalized complex projection \(\widehat F(r)=\langle e^{-i(\theta-s)} F(r,\theta,s)\rangle_{\theta,s}\), integrating over the **whole** \(2\pi\times2\pi N\) section. It costs at most \(\|F\|_\infty\), and \(\widehat{\partial_\theta F}=i\widehat F,\ \widehat{\partial_s F}=-i\widehat F\). No periodicity of \(B\) on a single cell is assumed. In the actual packet \(-4<H_{11}<-3\) in the real cosine convention, so \(\widehat H=H_{11}/2\). This can be reproduced from the existing exact interval exporter:

~~~python
import wall_fourier as w
H, _ = w.wall_coefficients()
v = H[1, 1]
assert -4*w.fp.SCALE < v.lo <= v.hi < -3*w.fp.SCALE
~~~

The divisor \(D=T/r-Z\) is below \(-0.8\) throughout the annulus. At the wall reference \(r=1\), \(|D(1)\widehat H|>1.3\). Its sign and the surface mode both survive the small-amplitude limit, independently of \(N\). [Physical wall coefficient convention and reproduction](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

## Conservative transport gives a small radial primitive

Take \(r_-=1-C_w\epsilon\) below the common wall envelope, with \(C_w\) fixed using the known packet. For sufficiently small \(\epsilon\), \(r_*<r_-<w\) at all angles and \(w-r_-=O(\epsilon)\). On \(r_*\le r\le r_-\), solenoidality of \(\alpha B=\operatorname{curl}_gB\) gives the **exact** equation
\[
 \partial_r(rh\alpha U)+\partial_\theta(h\alpha V)+\partial_s(r\alpha W)=0.
\]
Set \(S=\widehat{rh\alpha U}\). Its projection yields
\[
 iD\widehat\alpha=-S'/r
    -i\,\widehat{(hV-T)\alpha}/r+i\,\widehat{(W-Z)\alpha}.
\]
Write \(\widehat\alpha=f'+g\) with \(f=-S/(irD)\), transferring the derivative of \(1/(irD)\) to \(g\). Since \(r\ge0.8\) and both \(1/D\) and its radial derivative are bounded uniformly,
\[
 \|f\|_\infty+\|g\|_\infty\le C(d+\kappa)A,\qquad f(r_*)=0 . \tag{1}
\]
A rapidly changing radial current can make \(f'\) large, but the field equation below only needs \(f\). All constants denoted \(C\) depend on the fixed packet, comparison radii and the displayed parameter bounds. They do not depend on \(N,\epsilon\), on derivatives of the candidate, or on its individual mode amplitudes.

## Propagation from the current-free core

In these coordinates the ordered orthonormal frame has orientation \(\sigma=-1\) relative to the laboratory orientation. For either orientation the exact longitudinal and poloidal curl equations and the divergence equation give
\[
 \begin{aligned}
 U_r&=-U/r-h_rU/h-V_\theta/r-h_\theta V/(rh)-W_s/h,\\
 V_r&=-V/r+U_\theta/r+\sigma\alpha W,\\
 W_r&=U_s/h-h_rW/h-\sigma\alpha V .
 \end{aligned}
\]
Consequently \(Y=(\widehat U,\widehat V,\widehat W)\) obeys
\[
 Y'=\mathcal L(r)Y+G(r)\widehat\alpha+E,\quad
 \mathcal L Y=(-Y_1/r-iY_2/r+iY_3,\ -Y_2/r+iY_1/r,\ -iY_1),
 \quad G=(0,\sigma Z,-\sigma T).
\]
Here \(\|E\|_\infty\le C(dA+\kappa d)\). For example, the product \(\alpha(W-Z)\) costs \(dA\). Replacing \(1/h\) by one in an \(s\)-derivative costs \(O(\kappa d)\) after Fourier integration by parts in \(s\), because \(h\) is independent of \(s\). Terms involving \(h_r,h_\theta\) applied to \(T,Z\) are independent of \(s\) and disappear. All other bend terms have the same bound.

The exact axisymmetric initial collar gives \(Y(r_*)=0\). By (1), \(Y-Gf\) satisfies an inhomogeneous linear ODE with bounded coefficient \(\mathcal L\), zero initial data, and forcing \((\mathcal L G-G')f+Gg+E\). The radial interval has uniformly bounded length, so Grönwall gives
\[
 |Y(r_-)|\le C[(d+\kappa)A+\kappa d]. \tag{2}
\]
The calculation uses a single nonresonant harmonic and moves derivatives off the unknown factor. Other angular or longitudinal harmonics of the field can have arbitrary frequencies.

## Testing the exact shaped wall

Set \(\varphi=e^{-i(\theta-s)}\). Integrate \(\operatorname{div}_g(\varphi B)\) across the thin region \(r_-\le r\le w(\theta,s)\), using the normalized angular integral. Periodic sides cancel and tangency eliminates the outer boundary contribution. The resulting identity is
\[
 -\langle\varphi\, r_-h_- U(r_-)\rangle
  =\left\langle \int_{r_-}^{w}
       \big[h V\,\partial_\theta\varphi + r W\,\partial_s\varphi\big]\,dr\right\rangle . \tag{3}
\]
The inner side differs from \(-r_-\widehat U(r_-)\) by \(O(\kappa d)\). In the right side, replacing \(V,W\) by \(T,Z\) costs \(O(\epsilon d)\). Its straight reference integrand is \(i[-T(r)+r Z]\varphi\). Replacing its radial coefficient by its value at \(r=1\) costs \(O(\epsilon^2)\), and \(h-1\) costs \(O(\epsilon\kappa)\). The constant part \(1-r_-\) integrates to zero against \(\varphi\), giving the leading term \(-i D(1)\epsilon\widehat H\). This weak test requires no uniform radial regularity near the moving outer boundary.

Combining its strictly positive magnitude with (2), absorbing \(\epsilon\kappa=O(\epsilon^2)\), and enlarging one fixed constant \(C>0\) gives
\[
 \boxed{\epsilon\ \le\
 C\big[(d+\kappa)A+\kappa d+\epsilon d+\epsilon^2\big].} \tag{4}
\]
For explicit quantifiers, set \(K_0=2^{37}\). If \(A\le1\), \(d\le\min(0.1,1/(4C))\) and \(\epsilon\le1/[4C(2K_0+1)]\) within the geometric regime of (1)–(3), then
\[
 d A\ge\epsilon/(2C),\qquad
 \max(d,A)\ge\sqrt{\epsilon/(2C)} .
\]
If \(d\le M\epsilon\) for fixed \(M>0\), then \(A\ge\min(1,1/(2CM))\) for all sufficiently small \(\epsilon\). If the orthonormal field components approach their radial references in the dimensionless \(C^1\) norm \(d_1\), the metric curl formula gives \(A\le C'(d_1+\kappa)\), hence \(d_1\ge c'\sqrt\epsilon\). Constants in the radial and wall estimates have not been numerically optimized or certified. These statements apply to finite smooth candidates in the specified parameter ranges; the limit notation summarizes uniform bounds.

## What continuity does and does not propagate

Within a current-free component the field is harmonic, and its rotation defect vanishes throughout if it vanishes on an open part. In a force-free mantle the factor \(\alpha\) is constant along each field line. Thus an orbit whose closure intersects the zero-factor collar must have \(\alpha=0\). Dense windings on individual invariant tori do not automatically reach other tori. The nonlinearity of \(\alpha B\) is precisely where (4) leaves room for a larger change. Smooth force-free fields can have a flat factor at the edge of an open vacuum set, as the explicit Euclidean example in N-309 shows. [Harmonic extension test](shaped-wall-axisymmetric-core-matching.md) · [Smooth flat-onset example](shaped-wall-cold-mantle-current.md)

There is a related **linearized** restriction around a more general nonzero circular screw field \(B_0=T(r)e_\theta+Z(r)e_s\), with smooth force-free factor \(\alpha_0(r)\) and axisymmetric matching core. Suppose a cell-periodic branch has a smooth Eulerian first variation in \(\epsilon\) up to the limiting round wall (or such a subsequential expansion). Bend has no linear term. For a fixed harmonic \(e^{i(m\theta-ns)}\), \(n\ne0\), write its first variation as \(b\) and that of the factor as \(g\). The linearized equations give
\[
 \operatorname{div}b=0,\quad \operatorname{curl}b=\alpha_0 b+g B_0,\quad
 i(mT/r-nZ)g=-\alpha_0' b_r .
\]
All components initially vanish on the matching annulus. Wherever \(D_{mn}=mT/r-nZ\ne0\), substitution leaves a homogeneous radial first-order system for \(b_r,b_\theta,b_s\), so the mode remains zero there. At an isolated simple zero \(r_c\) its coefficient norm is at most \(C/|r-r_c|\). A smooth mode that is identically zero on the inner side is flat at \(r_c\). On the outer side the ODE bounds \(|b(r)|\le |b(r_c+\delta)|[(r-r_c)/\delta]^C\) near \(r_c\); choosing a flatness power greater than \(C\) and taking \(\delta\downarrow0\) gives zero. This argument crosses finitely many such resonances. It also works if \(|\alpha_0'/D_{mn}|\) has at worst a simple pole.

If this regularity condition holds for two nonparallel driven packet modes right up to the limiting wall, their two linearized tangency conditions give \(mT(1)-nZ(1)=0\) for both, forcing \(T(1)=Z(1)=0\). For example the exact exporter gives \(-4<H_{11}<-3\) and \(30<H_{1,3}<31\). Thus a nonzero-wall-field radial base with those resonance hypotheses cannot have that smooth perturbation. A rational plateau or a higher-order singularity requires a new analysis. This last argument tests a differentiable branch about a potentially current-bearing base. Inequality (4) addresses arbitrary finite perturbations of the stated vacuum base. Neither result rules out every smooth nonlinear extension on an isolated wall or establishes kinetic stability of any such extension.
