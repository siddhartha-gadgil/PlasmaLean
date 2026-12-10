# The wall force needed to bend a current-neutral column

A radially stratified circular column with a hot core and zero exterior poloidal field needs a definite outward component of the **difference in normal stress at the wall** when it is bent into a torus. Integrating the exact toroidal stress gives the coefficient for a smooth radial profile or any finite number of current sheets. On the centered N-220 flat limit, a regular vacuum collar driven by one helical boundary mode per axial frequency cannot supply that coefficient. This last statement has extra assumptions on the moving inner boundary and its vacuum response.

## Exact identity and its circular limit

Let \((R,\phi,Z)\) be global Euclidean cylindrical coordinates about the central hole of a toroidal vessel, with \(R>0\) on its closure. Write \(B_\phi=B\cdot e_\phi\), \(B_\perp=B-B_\phi e_\phi\). Assume static isotropic ideal MHD, \(B\) tangent to the outer wall, and distributional force balance for the stress

\[
 {\cal T}=\left(p+\frac{|B|^2}{2\mu}\right)I-\frac{B\otimes B}{\mu}.
\]

For a piecewise smooth equilibrium this includes continuity of total pressure across internal magnetic interfaces. A sheet with independent mechanical membrane stress or applied surface force would require its own term. Let \(H\) be the filled solid torus's smooth harmonic vacuum field tangent to the same wall with the exterior longitudinal period, and take constant reference pressure \(p_e\). The identity \(\nabla e_R=e_\phi\otimes e_\phi/R\) and the divergence theorem give the exact relation

\[
 \int_\Omega\left[p-p_e+
 \frac{|B_\perp|^2-B_\phi^2-|H_\perp|^2+H_\phi^2}{2\mu}\right]\frac{dV}{R}
 =\int_{\partial\Omega}q\,n_R\,dS,\qquad
 q=p-p_e+\frac{|B|^2-|H|^2}{2\mu}\bigg|_{\partial\Omega}.
 \tag{1}
\]

Here \(n_R=n\cdot e_R\), with \(n\) outward. Thus matching the reference wall field strength and pressure pointwise makes the right side zero. Tangency alone imposes no such stress matching. Toroidal virial constraints and external magnetic forces on plasma columns have a long history. [Shafranov (1960)](https://www.jetp.ras.ru/cgi-bin/dn/e_010_04_0775.pdf), [Shafranov (1971)](https://doi.org/10.1088/0029-5515/11/6/005).

Write \(R=\kappa^{-1}+x,\ Z=y,\ s=\phi/\kappa\), with flat transverse area \(dx\,dy\). Exactly \(dV/R=\kappa\,dx\,dy\,ds\). Divide both sides by the axial length \(\mathcal L\) of the full configuration, or by one identical cell length. Suppose in this axially averaged measure the pulled-back stresses converge in \(L^1\) to a centered circular column of radius \(b\). Convergence of fields in \(L^2\) and pressure in \(L^1\) after ordinary moving-domain identification suffices. In the limit write \(B=T(r)e_\theta+Z_0(r)e_s\), \(H=Z_e e_s\). Assume there is an exterior region with \(T=0,\ Z_0=Z_e,\ p=p_e\), or the same limiting radial total pressure at \(b\). The exterior-collar argument below will specifically require the region. Finite axis energy and regular radial force balance are understood.

Set \(P=p+(T^2+Z_0^2)/(2\mu)\). In each smooth interval \(P'=-T^2/(\mu r)\); total pressure is continuous across the current sheets. Thus

\[
 2\mu(p-p_e)+T^2+Z_0^2-Z_e^2=2\int_r^b\frac{T(u)^2}{u}\,du.
 \tag{2}
\]

Substitute (2) into the limiting integrand of (1). Since \(\int_0^b r\,dr\int_r^b T(u)^2\,du/u=\tfrac12\int_0^b rT(r)^2\,dr\), the wall force per axial length must satisfy

\[
 D_\kappa:=\mathcal L^{-1}\int_{\partial\Omega}q\,n_R\,dS
     =2\pi\kappa J+o(\kappa),\qquad
 J=\int_0^b r\left[2(p-p_e)+\frac{T^2}{2\mu}\right]dr .
 \tag{3}
\]

This conclusion requires convergence of the stresses, without shape differentiation. In true exterior vacuum \(p_e=0\), nonnegative pressure positive on any set of positive cross-sectional area gives \(J>0\). More generally it suffices that the displayed weighted integral be positive. A hot core alone at positive \(p_e\) does not ensure this if the rest of the column has a pressure deficit. For example one may set \(T=0\), choose a small smooth sign-changing \(p-p_e\) of weighted integral zero, and put \(Z_0^2=Z_e^2-2\mu(p-p_e)>0\). This is an exactly balanced straight example with \(J=0\).

It follows that no stress-matched family can have a limit with \(J>0\). More generally (3) specifies the required signed wall response. If \(q=\kappa d_1\cos\theta+o(\kappa)\) on an asymptotically circular wall with no larger varying stress, it requires \(d_1=2J/b\). For piecewise guide fields and \(T=K/r\) in a middle annulus \((a_1,a_2)\) only, multiplying \(J=0\) by \(2\mu\) reproduces the plateau criterion with magnetic term \(K^2\log(a_2/a_1)\). [Two-sheet derivation](neutralized-sheets.md).

## Actual normal and vacuum wall trace through second order

Now take a one-cell-periodic radial wall graph \(r_w=b+\epsilon w(\theta,s)+\epsilon^2w_2+o(\epsilon^2)\), \(x=r_w\cos\theta,\ y=r_w\sin\theta\). Directly crossing its two physical tangent vectors gives

\[
 n_R\,dS=(1+\kappa x)\partial_\theta(r_w\sin\theta)\,d\theta\,ds.
 \tag{4}
\]

In particular \(w_\theta\sin\theta\) contributes at the same order as \(w\cos\theta\). The \(s\)-slope contributes to the azimuthal component of the area vector. Let \(\kappa/\epsilon^2\to\lambda>0\). Suppose there is an outer **vacuum annulus** with pressure \(p_e\), bounded inside by a graph tending to a concentric circle \(r=a<b\). Require the field in this annulus to be its tangent harmonic Neumann representative, of zero meridional period and the same fixed longitudinal period as \(H\). Assume sufficient smoothness for second-order expansions of the two wall strength traces and first-order expansions of their potentials in fixed outer coordinates, uniformly on the chosen cell. Interface and wall graph remainders must give \(o(\epsilon^2)\) error in the stress pairing. Regular twice differentiable Neumann shape dependence on the two smooth graphs is one sufficient setting. The limiting annular field is then \(Z_e e_s\).

First work in the flat cylinder. Write the scalar potentials as \(Z_e s+\epsilon f_E+\epsilon^2g_E+\cdots\) and \(Z_e s+\epsilon f_H+\epsilon^2g_H+\cdots\), with periodic single-valued corrections; \(E\) denotes the annulus and \(H\) the filled cylinder. If the inner graph has leading displacement \(v(\theta,s)\), tangency yields the Eulerian Neumann conditions

\[
 (f_E)_r(b)=(f_H)_r(b)=Z_e w_s,\qquad (f_E)_r(a)=Z_e v_s .
\]

The functions \(f_E,f_H\) are harmonic in their respective domains, with the filled solution regular at zero. Write \(\delta f=f_E-f_H\) where both have traces. At the physical outer graph the first stress coefficient is \(q_1=Z_e\delta f_s/\mu\). After averaging over \(s\), the second coefficient at \(r=b\) is

\[
 \langle q_2\rangle_s=\frac1{2\mu}
 \left\langle b^{-2}\big[(f_E)_\theta^2-(f_H)_\theta^2\big]
                      +(f_E)_s^2-(f_H)_s^2\right\rangle_s .
 \tag{5}
\]

Indeed the second potentials enter through \(Z_e\partial_s(g_E-g_H)\), whose period average is zero. The term from evaluating the first-order stress on the displaced wall is \(Z_e w\partial_s\delta f_r\), zero since \(\delta f_r(b)=0\). The radial squares cancel by the same Neumann condition. This accounts for unknown second-order interface shapes, even with a longitudinally constant component. At pure bend order the axial one-form \(Z_e\,ds\) is exactly closed, co-closed and tangent on every \(s\)-independent bent region, including the filled torus. It has the right periods on both. Its metric strength changes equally on the two sides of the subtraction. A separately induced order-\(\kappa\) graph change gives only the periodic-potential term at this order. The factor \(\kappa x\) in (4) multiplies the zero zeroth-order stress difference; its products with \(q_1\epsilon\) are higher order.

The order-\(\epsilon\) wall force vanishes by periodicity. Equations (4)–(5) give the following explicit coefficient in \(D_\kappa=\epsilon^2{\cal F}_2+o(\epsilon^2)\):

\[
 {\cal F}_2=\int_0^{2\pi}
 \left[b\cos\theta\,\langle q_2\rangle_s+
 \frac{Z_e}{\mu}
 \left\langle\delta f_s\,\partial_\theta(w\sin\theta)\right\rangle_s\right]d\theta .
 \tag{6}
\]

Together with (3) it is necessary that \({\cal F}_2=2\pi\lambda J\).

Expand \(w,v\) in \(e^{i(m\theta-ns)}\), with conjugate pairs for real graphs. The linear Neumann problem in concentric domains preserves \((m,n)\). In an \(s\) average two nonzero longitudinal frequencies must cancel, and the \(\cos\theta\) or \(\sin\theta\) projection selects angular indices differing by one among the positive-frequency modes. Thus (6) is zero if at every positive \(n\) the combined supports of the two first-order graphs contain no pair \(m,m+1\). A single signed helicity per \(n\), common to both boundaries, is sufficient. Any longitudinally constant boundary motion has zero first-order Neumann forcing for this purely axial base field. Its cross terms with a nonzero frequency average to zero, and two such constant motions alone leave the axial vacuum field exact. There must be no independent first-order magnetic driver changing the assumed annular periods or the vacuum equation.

Consequently the centered, regular branch with this spectral property cannot bend to \(\kappa\sim\lambda\epsilon^2\) whenever \(J\ne0\). The N-220 wall itself obeys the property for its leading packet. Establishing the same property for an unknown last plasma interface needs its linear response or a separate kernel exclusion. Formula (6) is a check on precisely that missing hypothesis. The domain might also admit a displaced limiting center, additional first-order helical modes, different period currents, or a wall field with other external forcing. Neither (5) nor the zero conclusion has been proved for those cases. The stress identity (1) continues to hold for any static isotropic model satisfying its hypotheses. [Specified N-220 wall spectrum](../2026-12-09-shaped-wall/packet-certificate.md).

## A mixed-helicity countertest

Keep the outer wall circular so \(w=0\) and \(f_H=0\). Choose a legitimate inner-interface displacement producing annular outer-wall potential trace \((A_0+A_1\cos\theta)\cos(ns)\), \(n>0\). For each angular mode \(0,1\), start its radial modified-Bessel ODE at \(b\) with the desired value and derivative zero, integrate back to \(a>0\), and choose \(v_s=(f_E)_r(a)/Z_e\), assuming \(Z_e\ne0\). This has a smooth periodic primitive. Equation (5) gives

\[
 {\cal F}_2=\frac{\pi b n^2 A_0A_1}{2\mu}.
\]

Choosing the relative sign changes the direction of the force. Thus the helicity restriction matters even with the same fixed circular outer wall. This is an exact calculation of a second-order **vacuum response coefficient** to a prescribed inner deformation. Realizing that deformation as a free equilibrium interface and satisfying its pressure and stability conditions are separate questions.

## Anisotropic kinetic check

The same test-vector identity uses the full momentum flux in a stationary kinetic model. The particle part is \(\Pi=\sum_s m_s\int v\otimes v f_s\,dv\), and the electric part is \(\epsilon_0(|E|^2 I/2-E\otimes E)\). In a circular straight limit with radial \(E=E_r e_r\) define

\[
 Q=\Pi_{rr}-p_e+(T^2+Z_0^2-Z_e^2)/(2\mu)-\epsilon_0E_r^2/2 .
\]

The cylindrical radial balance is \(Q'=-(\Pi_{rr}-\Pi_{\theta\theta}+T^2/\mu-\epsilon_0 E_r^2)/r\). The axial stress minus the isotropic-background, axial-field reference is \(\Pi_{ss}+\Pi_{rr}-2p_e+T^2/\mu-Q\). Integrating first in \(r\) as above therefore gives the coefficient

\[
 J_{\rm kin}=\int_0^b r\left[
 \Pi_{ss}+\frac{\Pi_{rr}+\Pi_{\theta\theta}}2-2p_e+
 \frac{T^2}{2\mu}+\frac{\epsilon_0 E_r^2}{2}\right]dr
 -\frac{b^2}{2}Q(b).
\]

For an exterior vacuum collar with zero exterior electric field, reference axial magnetic field, and \(p_e=0\), the endpoint term vanishes and every integrand contribution is nonnegative. An ordinary thermal core then requires positive integrated horizontal wall force even if its pressure is anisotropic. The boundary term in the exact identity is generally \(e_R\cdot({\cal T}-{\cal T}_{\rm ref})n\); it reduces to the scalar \(q n_R\) in the magnetic vacuum collar. Without that collar the second-order harmonic response analysis does not apply. The [finite material-wall kinetic cylinder](kinetic-cylinder.md) retains a particle tail at the wall and carries net axial current, both outside the preceding vacuum selection test.
