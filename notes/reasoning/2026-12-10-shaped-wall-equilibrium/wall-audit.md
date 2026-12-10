# Pressure continuation on the N-220 wall

The degree-five vacuum field fails an exact first-integral test on the tori obtained by scaling its wall about the circular centreline. A pressure profile tied to those geometric surfaces cannot continue to the given vacuum field as its amplitude goes to zero. Letting the pressure surfaces move removes the leading defect. A separate virial identity rules out keeping the toroidal flux, the shape and the vacuum wall-stress trace all fixed while raising the mean pressure. Both tests apply on a single physical device.

## What is prescribed

Choose \(a=1,\ r_0=1/2,\ d=5,\ L=2^{-37}\), then fix sufficiently small \(\epsilon>0\) and \(N=\lceil L\epsilon^{-2}\rceil\). In physical cylindrical coordinates \((R,\phi,Z)\) the solid torus is
\[
 R=N+r\cos\theta,\qquad Z=r\sin\theta,\qquad \phi=s/N,\qquad
 0\le r<\rho(\theta,s)=1+\epsilon h+\epsilon^2 k .
\]
There are \(N\) repeated cells. The seed \(B_0\) is the Euclidean harmonic field tangent to this exact wall. Its scalar potential increases by \(2\pi\) per cell, hence by \(\Gamma=2\pi N\) round the generator in the normalized units. The closed form \(ds+\epsilon\,df+\epsilon^2\,dg\) approximates \(B_0^\flat\) through second order. Two internal vacuum tori have transforms \(\sqrt 2/8,\sqrt 2/2\); the wall transform is a separate observable. The geometric bound \(\epsilon\le2^{-35}\) certifies embeddedness. The KAM and particle conclusions require a sufficiently small threshold without an explicit value. [N-220 statement and field construction](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Fixed coefficient and geometry certificate](../2026-12-09-shaped-wall/packet-certificate.md)

N-220 specifies vacuum and no nonconstant pressure. For a finite-pressure branch first fix this device and state whether the edge pressure \(p_e\) is prescribed, which interior pressure label is used, which currents or fluxes are held fixed, and what stress the exterior or vessel provides. A rigid perfectly conducting boundary imposes \(B\cdot n=0\) in this problem and can support a varying traction. For a static plasma–vacuum interface with tangent field on each side and no mechanical surface force, the two traces of \(p+|B|^2/(2\mu_0)\) agree. A finite pressure family on domains changing with \(\epsilon\) does not by itself continue one fixed member's vacuum tori or particle wells. The estimates below apply to classical static isotropic MHD without flow, gravity or additional body forces. [Project equilibrium kernel](../../../PlasmaLean/Kernel/Equilibrium.lean) · [Magnetic stress formulation](https://doi.org/10.1088/0031-8949/51/4/011)

## An explicit gap for concentric copies of the actual wall

Take \(u=r/\rho(\theta,s)\). On the embedded torus \(u=1/2\), the derivative of this label along the field in the stated normalization is
\[
 du(B_0)=\epsilon F(\theta,s)+O(\epsilon^2),\qquad
 F=f_r(1/2,\theta,s)-\tfrac12 f_r(1,\theta,s).
\]
Indeed \(dr(B_0)=\epsilon f_r+O(\epsilon^2)\), \(ds(B_0)=1+O(\epsilon)\), and \(h_s=f_r(1)\). Replacing \(r\) by \(\rho/2\) in this expansion changes only the remainder. A toroidal bend of curvature \(1/N=O(\epsilon^2)\) leaves the leading coefficient intact. The remainder is uniform in the two angles for fixed packet and units.

For a \(j=2\) component let \(U(r)=8I_2(nr)/n^2=\sum_{k\ge0}a_k r^{2+2k}\), with \(a_0=1,\ a_1=n^2/12,\ a_k>0\), \(n\in\{2,4,\dots,26\}\). Put \(r_0=1/2\). The \(k=0\) contribution to \(r_0 U'(1)-U'(r_0)\) vanishes. Dividing each \(k\ge1\) contribution by \(a_k r_0^{2+2k}\) gives \((2+2k)(r_0^{-2k}-1)/r_0\ge24\). Also \(U(r_0)\ge1/4+1/48=13/48\). Consequently
\[
 r_0 U'(1)-U'(r_0)\ \ge\ 24(U(r_0)-1/4)\ \ge\ (24/13)U(r_0).
\]
The exact interpolation row is \(\sum_n c_{2,0;n}U_n(r_0)=1/4\), so at least one of the thirteen \(|c_{2,0;n}|U_n(r_0)\) is at least \(1/52\). The corresponding sine coefficient of \(f\) is \(c_{2,0;n}/2\). No other transverse mode has that longitudinal frequency. Thus at least one sine coefficient of \(F\) has magnitude \(\ge3/169\). With angular measure \(d\theta\,ds/(2\pi)^2\) on one cell,
\[
 \|F\|_{\rm RMS}\ge 3/(169\sqrt2).
\]
This number follows from the interpolation equations and positivity alone. In particular the true seed has nonzero normal component on this surface at every sufficiently small fixed \(\epsilon>0\). [Bessel series and normalizations](../2026-12-09-shaped-wall/packet-certificate.md) · [Modified Bessel function, §10.25](https://dlmf.nist.gov/10.25)

If \(p_\eta=p_e+\eta P(u)\) with \(P'(1/2)\ne0\), exact \(B_\eta\cdot\nabla p_\eta=0\) forces \(du(B_\eta)=0\) there for every \(\eta>0\). Since \(\|\nabla u\|_\infty=1+O(\epsilon)\) on that annulus,
\[
 \|B_\eta-B_0\|_\infty\ \ge\ \big[3/(169\sqrt2)-O(\epsilon)\big]\epsilon .
\]
The bound holds for every such equilibrium regardless of \(\eta\); it excludes convergence to \(B_0\) at fixed \(\epsilon\). It also applies if \(u\) is smoothly relabelled with nonzero derivative there. A prescribed profile versus a *movable* toroidal flux or enclosed-volume label does not prescribe these homothetic surfaces.

There is a constructive repair to second order in shape amplitude. On any fixed annulus \(0<b_1\le b\le b_2\le1\) set \(r=b+\epsilon H(b,\theta,s)+\epsilon^2 K(b,\theta,s)\). Define the zero-mean periodic primitives
\[
 H_s=f_r(b),\qquad K_s=g_r(b)+Hf_{rr}(b)-b^{-2}H_\theta f_\theta(b)-H_s f_s(b).
\]
For every \(b\), distinct frequencies are orthogonal in \(s\), and the same-frequency products are sine times cosine of the same phase. Both right sides have zero longitudinal average. The graphs are ordered since their \(b\)-derivative is \(1+O(\epsilon)\). At \(b=1\) the prescription reproduces the actual wall. The tangency defect for \(B_0\) is \(O(\epsilon^3)\), by N-220's graph equation applied at each \(b\). This yields a pressure-label approximation and identifies the leading displacement missed by homothetic scaling. It supplies neither an exact vacuum first integral nor finite-pressure force balance.

## An exact stress and flux test

Let \(B,p\) be any smooth static equilibrium in the same torus with \(B\cdot n=0\). Put \(b=B-B_0\), \(q=p+|B|^2/(2\mu_0)\), \(q_0=p_e+|B_0|^2/(2\mu_0)\), and let \(\Delta\Phi\) be the difference in oriented toroidal magnetic flux through a meridional disk. The two fields are solenoidal and tangent, so the flux difference is independent of the disk. Cut the torus along one such disk and integrate \(\nabla\varphi_0\cdot b\) by parts. The two potential traces differ by \(\Gamma\), giving \(\int B_0\cdot b\,dV=\Gamma\Delta\Phi\) with consistent orientations. This also identifies the harmonic seed as the minimum-energy field at its flux. Circulation normalizes the *harmonic* seed; fixing circulation of a field carrying current is a distinct condition. [Roussel, harmonic field and its normalization](https://arxiv.org/abs/2406.08178)

The equilibrium stress \(T=qI-B\otimes B/\mu_0\) is divergence-free and has traction \(Tn=qn\). Test it and the seed stress with the Cartesian position vector \(x\), subtract, and write \(V=|\Omega|\). This gives
\[
 3\int_\Omega(p-p_e)\,dV+\frac{\|b\|_2^2}{2\mu_0}
       +\frac{\Gamma\Delta\Phi}{\mu_0}
 =\int_{\partial\Omega}(q-q_0)\,x\cdot n\,dA. \tag{1}
\]
Thus at fixed cut flux, positive mean pressure above the edge requires a strictly positive stress integral on the wall. Holding the original total wall-stress trace fixed is impossible. Holding just that trace fixed while allowing the flux to vary requires \(\Gamma\Delta\Phi=-3\mu_0\int(p-p_e)-\|b\|_2^2/2\). The coordinate origin can be translated because \(\int_{\partial\Omega}(q-q_0)n\,dA=0\). No sign assumption on \(x\cdot n\) is needed. [Magnetic virial identity, Eq. (6.48)](https://library.institutpendidikan.ac.id/wp-content/uploads/2024/08/Miyamoto-Fundamentals-of-Plasma-Physics-and-Controlled-Fusion.pdf#page=70)

If the same fixed surface is a free interface against an exterior vacuum, there is a further conditional consequence. Suppose a compatible exterior seed exists, the exterior gas pressure and imposed external currents stay fixed, the exterior difference decays with finite energy, and its circulation through a generator of the exterior stays fixed. Equivalently the linked total toroidal current, including any interface sheet, is unchanged when the imposed currents are fixed. The exterior difference is curl-free, divergence-free and tangent, with zero period. Exterior Neumann uniqueness makes it vanish. Continuity of normal traction then fixes \(q\) on the wall, giving the obstruction in (1) at fixed toroidal flux. Exterior uniqueness here assumes all exterior current differences vanish even across prescribed current supports and there are no additional boundaries or uncontrolled periods. The interior-only N-220 construction imposes none of those exterior requirements.

### An aspect-ratio-independent estimate for this wall

Test instead with \(Z e_Z\). Assume equal cut flux. With \(\langle\cdot\rangle=V^{-1}\int_\Omega\cdot\,dV\), \(b_*=\langle|b|^2\rangle^{1/2}\) and \(v_*=\langle|B_{0Z}|^2\rangle^{1/2}\), the identity and its one-sided bound are
\[
\begin{aligned}
 \langle p-p_e\rangle &=
 \frac1V\int_{\partial\Omega}(q-q_0) Z n_Z\,dA
 +\frac{2\langle B_{0Z}b_Z\rangle+\langle b_Z^2\rangle-b_*^2/2}{\mu_0},\\
 \langle p-p_e\rangle &\le
 11\|q-q_0\|_{\infty,\partial\Omega}+(2v_* b_*+b_*^2/2)/\mu_0. \tag{2}
\end{aligned}
\]
The constant uses only the certified geometry. Write \(\phi=s/N\). Direct differentiation gives \(n_Z\,dA=R(\rho\sin\theta-\rho_\theta\cos\theta)\,d\phi\,d\theta\). At \(\epsilon\le2^{-35}\) the sum of absolute Fourier amplitudes of \(\rho-1\) is below \(1/4\), giving \(3/4<\rho<5/4\). The angular modes of \(h,k\) have degree at most \(2,4\) respectively, hence \(|\rho_\theta|<4(1/4)=1\). Integrating the Jacobian also gives \(V\ge2\pi^2(N-5/4)(3/4)^2\). Therefore \(\int|Zn_Z|\,dA/V\le10(N+5/4)/(N-5/4)<11\) for \(N\ge2^{33}\). In the normalized field \(v_*=O(\epsilon)\) by the seed expansion. The numerical constant 11 does not use this asymptotic. A specified wall-load margin and an RMS field-deformation bound therefore give a necessary ceiling in pascals on the mean pressure excess. For a profile specified by normalized enclosed **volume** \(v\), its mean is exactly \(\int_0^1[p(v)-p_e]\,dv\). For a toroidal flux label one must include its physical volume Jacobian. [Wall coefficient bounds](../2026-12-09-shaped-wall/packet-certificate.md)

## Why the straight-cylinder limit can be misleading

On the exactly round torus with vacuum field \(B_0=C e_\phi/R\), suppose a differentiable family of smooth equilibria starts at constant pressure. Write \(P=\partial_\eta p_\eta|_0\), \(J_1=\partial_\eta J_\eta|_0\), with sufficient regularity to differentiate force balance and take divergences. At leading order \(B_0\cdot\nabla P=0\), so \(P=P(R,Z)\). The current perpendicular to \(B_0\) is
\[
 J_{1\perp}=\frac RC(P_Z e_R-P_R e_Z),\qquad
 \nabla\cdot J_{1\perp}=2P_Z/C .
\]
The unknown toroidal component contributes \(R^{-1}\partial_\phi J_{1\phi}\) to the divergence. Periodicity forces \(P_Z=0\). A constant edge value of \(P\) now forces \(P\) constant throughout a circular-section torus: the boundary realizes every cross-sectional \(R\). This rules out a nonconstant first pressure derivative even with moving internal surfaces. It is the closed-line solvability condition on this purely toroidal base. The conclusion holds for a fixed finite \(N\); the source is small but its closed-line mean must vanish exactly. [Newcomb, Magnetic Differential Equations](https://doi.org/10.1063/1.1724405)

In a straight periodic cylinder, \(B=B_s(r)e_s\) with \(B_s^2=c-2\mu_0[p(r)-p_e]>0\) gives an exact equilibrium for smooth radial pressure (smooth on the axis). The constant can locally be adjusted to keep the axial flux fixed, since that flux increases strictly with \(c\). The boundary stress changes. The helical N-220 field has poloidal winding on two known tori, so the circular-torus closed-line proof cannot be transferred to it. A differentiable finite-pressure continuation there still requires a genuine vacuum first integral wherever its first pressure derivative varies, and a periodic solution of the associated parallel-current equation. Two invariant tori and the approximate foliation above leave both global requirements open.
