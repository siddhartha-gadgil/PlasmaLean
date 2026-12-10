# The kinetic shear layer in a filled circular cylinder

Fix a positive shear \(t=\sqrt s\), the masses, charges and thermal energies of finitely many species, and finite positive permittivity. Take the cylinder radius sufficiently large compared with the thermal layer. The [separable kinetic slab](kinetic-shear-layer.md) then continues to a smooth, stationary Vlasov–Maxwell solution from the regular axis to a finite wall. The species can have different thermal gyroradii. The central axial field and both magnetic components at the wall can be matched exactly. The hot pressure and the small exterior-tail density are matched to prescribed accuracy. The proof includes the radial electric field and Poisson's equation.

The cylinder has independent rotation and translation symmetry, with its axial coordinate optionally made periodic. It gives a curved, self-consistent kinetic test of the proposed pressure and shear. Continuation to an embedded, shaped stellarator would need a replacement for the two conserved canonical momenta. Exact cylindrical kinetic equilibria from these momenta, including charged ones, have been constructed for other magnetic profiles. [Allanson, Wilson and Neukirch, §§II–III](https://doi.org/10.1063/1.4962507).

## Radial Maxwell system

Let \(a\) be the layer center, \(B_i>0\) the central field, \(L\) a magnetic-potential scale, \(d=L/B_i\), \(\varepsilon=d/a\), \(X=(r-a)/d\), \(\alpha=r/a=1+\varepsilon X\), and \(P_0=B_i^2/\mu_0\). The axis is \(X_0=-1/\varepsilon\) and the wall is \(X=K\). Use \(U=(rA_\theta/(aL)+c_0,A_z/L)\), where \(c_0\) is a freely chosen offset in the canonical population. In particular no singular gauge field is inserted on the axis. Then

\[
 B_z/B_i=\dot U_1/\alpha=b_z,\qquad
 B_\theta/B_i=-\dot U_2=b_\theta .
\]

Dots denote \(X\)-derivatives. Take \(N_s>0\) with \(\sum q_sN_s=0,\ \sum \Theta_sN_s=P_0\), and \(\sigma_s^2=m_s\Theta_s/(q_s^2L^2)<1\). Let \(M_s\) be the centered Maxwellian with density \(N_s\) and thermal energy \(\Theta_s\). Keep the slab's positive function \(g_s\), its orthonormal directions \(e_1,e_2\), amplitudes \(h,2k\), and standard normal CDF \(\Phi\). With electrostatic potential \(\varphi\), set

\[
 f_s=e^{-q_s\varphi/\Theta_s}M_s(v)\,
 g_s\!\left(U+\frac{m_s}{q_sL}(\alpha v_\theta,v_z)\right).
\]

This depends only on energy, canonical angular momentum and canonical axial momentum. In Cartesian coordinates \(r v_\theta=xv_y-yv_x\) is smooth even on the axis. Gaussian convolution yields

\[
 D_{si}^2=1+\sigma_s^2(e_i)_1^2(\alpha^2-1),\qquad
 H_s(U,\alpha)=h\Phi(-e_1\cdot U/D_{s1})+2k\Phi(e_2\cdot U/D_{s2}),\qquad
 n_s=N_s e^{-q_s\varphi/\Theta_s}H_s .
\]

Write \(p=P_0^{-1}\sum\Theta_s n_s\), \(\rho=\sum q_sn_s\), and \(p_i=\partial_{U_i}p\) at fixed \(\alpha,\varphi\). The normal momentum flux is \(P_0p\). Gaussian integration by parts gives \(j_\theta=(P_0/L)\alpha p_1,\ j_z=(P_0/L)p_2,\ j_r=0\). Ampère's and Poisson's equations become

\[
 \dot b_z=-\alpha p_1,\qquad (\alpha b_\theta)^{\displaystyle\cdot}=\alpha p_2,\qquad
 -(\alpha\dot\varphi)^{\displaystyle\cdot}
       =(d^2/\epsilon_0)\alpha\rho .
\]

At \(\alpha=1\) all \(H_s\) equal the slab profile \(p_f(U)=h\Phi(-e_1\cdot U)+2k\Phi(e_2\cdot U)\). Away from that radius, setting \(\varphi=0\) generally gives charge. The proof solves Poisson with \(\dot\varphi(X_0)=0,\ \varphi(K)=0\).

## Filled-axis construction

Fix \(0<t<2/\sqrt3\) and a finite \(K>0\). Use the slab solution \(\bar U\) with incoming velocity \((1,0)\), outgoing \((c,-t)\), \(c=\sqrt{1-3t^2/4}\), and \(h=t^2/8\). The centers of its two components can be prescribed. Write \(\bar U(X)=X(1,0)+C+O(e^{-\gamma X^2})\) as \(X\to-\infty\), likewise for the derivative after subtracting the incoming velocity. Here and below the positive Gaussian exponent may be decreased. Both directions have positive first component, in particular \((e_2)_1=t/|(1,0)+(c,-t)|>0\). These facts follow from the scalar quadratures in the [slab proof](kinetic-shear-layer.md).

Set \(b_z(X_0)=1,\ b_\theta(X_0)=0,\ c_0=C_1-1/(2\varepsilon),\ U_2(X_0)=C_2\). The force-free reference core ray and an approximation including the transition are

\[
 U^0_\varepsilon=(X+\varepsilon X^2/2+C_1,C_2),\qquad
 U^a_\varepsilon=\bar U+\tfrac12\varepsilon X^2(1,0).
\]

The large quadratic correction is essential on a filled disk. There is no uniform expansion \(U=\bar U+O(\varepsilon)\) at its center. For \(X_0\le X\le0\), the first component of the core ray is at most \(X/2+C_1\). Thus both erfc arguments throughout the deep core lie far in their hot asymptotes, uniformly for \(|U-U^a_\varepsilon|\le1\). The widths obey \(D_{si}^2\ge1-\max_s\sigma_s^2>0\). Derivatives of the CDF terms that include at least one \(U\) or width derivative are bounded in the deep core by \(C(1+|X|)^m e^{-\gamma X^2}\). The bound is also valid along the line segment between \(\bar U\) and \(U^a_\varepsilon\). On any remaining fixed window all derivatives are bounded. Constants may depend on \(t,K,L\), temperatures, centers and species.

**Electrostatics.** For continuous \(U\) in this tube, solve the scalar radial Poisson problem with the stated wall and axis data. The identities \(\rho(U,1,0)=0,\ \nabla_U\rho(U,1,0)=0\), the bound \(|\alpha-1|=\varepsilon|X|\), and the Gaussian core estimates give

\[
 \|\rho(U,\alpha,0)\|_\infty+
 \|\nabla_U\rho(U,\alpha,0)\|_\infty\le C\varepsilon.
\]

Moreover \(-\partial_\varphi\rho=\sum(q_s^2/\Theta_s)n_s\ge c_*>0\) on the tube for \(|\varphi|\le1\) in fixed voltage units. In the deep core the front is at least \(h/2\); on its finite complement use the positive minimum over the compact range of arguments. In particular \(c_*\) may be very small at a remote cold wall. Constant barriers \(\pm C'\varepsilon\) bracket zero Dirichlet data and solve the sub- and supersolution inequalities. Existence between them follows, for example, by monotone elliptic iteration on the disk after adding a positive multiple of the identity larger than the bounded reaction derivative. The maximum principle gives uniqueness, hence radiality, and comparison between two trial profiles gives

\[
 \|\varphi[U]\|_\infty\le C\varepsilon,\qquad
 \|\varphi[U]-\varphi[V]\|_\infty\le C\varepsilon\|U-V\|_\infty .
\]

For the second bound \(\nabla_U\rho=O(\varepsilon)\) also holds throughout the voltage range just obtained. Using the regular disk formulation removes the coordinate singularity at the axis.

**Magnetic response.** For a given such \(\varphi(X)\), solve the magnetic initial-value equations from the axis. Their integral form starts with \(U^0_\varepsilon\), subtracting \(\int_{X_0}^X K_i(X,Y)p_i(Y)\,dY\) in coordinate \(i\), where

\[
 K_1=\alpha(Y)\int_Y^X\alpha(Z)\,dZ,\qquad
 K_2=\alpha(Y)\int_Y^X\frac{dZ}{\alpha(Z)}.
\]

The second kernel extends by a limit at \(Y=X_0\). Both kernels are bounded by \(4(X-Y)\) for \(\varepsilon K<1\), since \(\alpha\) increases. In the planar equations the kernel is \(X-Y\) and the incoming lower limit is \(-\infty\).

Here are details of the comparison on the growing interval. On \(Y\ge-1/(2\varepsilon)\), the kernel difference from \(X-Y\) is at most \(C\varepsilon(1+|Y|+K)(X-Y)\). On the remaining deep part use the crude bound \(5(X-Y)\) against the Gaussian forces. Replacing \(\bar U\) by \(U^a_\varepsilon\) in those forces costs at most \(C\varepsilon Y^2\) times the localized Hessian bound. Replacing \(\alpha=1,\varphi=0\) by their physical values costs at most \(C\varepsilon(1+|Y|)^m e^{-\gamma Y^2}\) in the deep core and \(C\varepsilon\) on the fixed window. The omitted planar integral below \(X_0\) is exponentially small. These bounds leave a uniform \(O(\varepsilon)\) residual when \(U^a_\varepsilon\) is put into the integral equations.

As long as a solution stays in the tube, its discrepancy is therefore bounded by \(C\varepsilon+\int_{X_0}^X 4(K-Y)g(Y)|U(Y)-U^a_\varepsilon(Y)|\,dY\), where \(g\) bounds the magnetic Hessian and is Gaussian on the left. The coefficient is integrable uniformly in \(\varepsilon\). Grönwall and continuation give \(\|U[\varphi]-U^a_\varepsilon\|_\infty\le C\varepsilon\) throughout. The same argument with the localized \(\partial_\varphi p_i\) gives \(\|U[\varphi]-U[\psi]\|_\infty\le C\|\varphi-\psi\|_\infty\). The two estimates for Poisson and the magnetic initial-value problem thus make their composition a contraction from the closed unit tube into itself when \(\varepsilon\) is small enough. Its fixed point solves the coupled system. The first-integral equations for \(b_z,b_\theta\) give \(O(\varepsilon)\) magnetic-field error on every fixed window compared with the slab. The functions are smooth on the filled cylinder. In particular \(b_\theta=O(r)\), \(rA_\theta=O(r^2)\), \(A_z'(0)=\varphi'(0)=0\); radial integration of smooth functions of \(r^2,U,\varphi\) gives the usual even regularity at the origin.

The solution has \(\|\rho\|_\infty=O(\varepsilon)\); on a fixed collar \(\partial_X\varphi=O(\varepsilon)\) by the scalar equation and the sup norm estimate. A simple global current bound is

\[
 \|j\|_\infty\le
 \frac{2P_0(h+2k)}{L\sqrt{2\pi}\sqrt{1-\max\sigma_s^2}}\,
 \max_s e^{|q_s|\|\varphi\|_\infty/\Theta_s}.
\]

The pressure differs from the planar profile by \(O(P_0\varepsilon)\) on each fixed collar and from \(P_0h\) by a Gaussian tail plus \(O(P_0\varepsilon)\) inside. A small prescribed relative tolerance at a cold wall therefore requires selecting the wall cutoff first and then reducing curvature sufficiently.

## Exact magnetic endpoint values

For the filled case keep \(V=(1,0)\) fixed and vary front height \(h\) and angle \(\gamma\) of \(e_1\), with \(e_2=\partial_\gamma e_1\). In the reflecting sector \(w=V\cdot e_2>0,\ a_-=V\cdot e_1>0\), take \(2k=w^2\). The exact outgoing planar vector is

\[
 S(h,\gamma)=a_+e_1-we_2,\qquad a_+=\sqrt{a_-^2+2h}.
\]

Its Jacobian in the oriented \(e_1,e_2\) basis has determinant \((a_++a_-)/a_+>0\), since \(\partial_h S=e_1/a_+\) and \(\partial_\gamma S\cdot e_2=a_++a_-\). Choose a small parameter disk about the slab target whose boundary image stays away from \((c,-t)\). Use incoming intercepts \(C(h,\gamma)\) of the planar solutions with the chosen fixed centers. They vary continuously by the scalar quadratures; subtraction of the incoming straight line leaves uniformly Gaussian tails throughout a smaller compact disk. As \(K\) is increased the finite planar wall map converges uniformly there to \(S\). At fixed \(K\) the cylinder map \((h,\gamma)\mapsto(b_z,-b_\theta)(K)\) is continuous by the uniform contraction and is \(O(\varepsilon)\) close to the finite planar wall map. The boundary stays away from the target through the straight-line homotopy, so the nonzero planar degree supplies a parameter choice matching the prescribed wall vector exactly. The axis has \(B_z=B_i,\ B_\theta=0\) exactly throughout. Taking a smaller parameter disk, then larger \(K\), then smaller \(\varepsilon\) preserves any predeclared positive tolerance on pressure, density and the fixed-collar profile. The parameter \(h\) may shift; this proof does not independently prescribe the exact central pressure in addition to all magnetic data.

There is a shorter annulus-only version with electrostatic Dirichlet data \(\varphi(-K)=\varphi(K)=0\). Set the magnetic potential and derivative at the left endpoint to those of the parameterized slab, solve its magnetic IVP, and couple to the scalar Dirichlet problem. At zero curvature \(\partial_\varphi\nabla_U p=0\) and \(\nabla_U\rho=0\) by species neutrality. The linearization is the magnetic IVP together with an invertible Dirichlet operator \(-\partial_X^2+(d^2/\epsilon_0)p_f(\bar U)\sum q_s^2 N_s/\Theta_s\). The implicit function theorem gives the exact annular solution with \(O(\varepsilon)\) error on this fixed interval. To prescribe both magnetic components at both finite ends, vary the two components of the incoming \(V\) as well. The limiting endpoint map \((V,h,\gamma)\mapsto(V,S)\) has the same nonzero determinant, and the foregoing finite-cutoff degree argument applies. The annular two-Dirichlet solution and the regular-axis one use different electrostatic inner data.

## Physical scope

The exact cylindrical force balance uses the uncentered particle stress \(\Pi\). With \(E_r=-\partial_r\varphi\), total radial momentum conservation reads

\[
 \partial_r\left(\Pi_{rr}+\frac{B^2}{2\mu_0}-\frac{\epsilon_0E_r^2}{2}\right)
 +\frac{\Pi_{rr}-\Pi_{\theta\theta}+B_\theta^2/\mu_0-\epsilon_0 E_r^2}{r}=0 .
\]

Magnetic tension, anisotropic tangential stress and the electric field all enter. A finite-radius constant-total-pressure matching rule would miss them. The wall distribution is even in \(v_r\), so a specular material wall is an exact steady kinetic boundary condition. An absorbing wall changes the distribution. A free plasma-vacuum interface at this finite radius is impossible with the positive pressure tail. The nonzero axial current \(2\pi r B_\theta/\mu_0\) through a cross section also matters for a physical return-current design.

For an absorbing wall **with the cylindrical fields held fixed**, the slab's characteristic comparison carries over. The stationary outgoing number and kinetic-energy fluxes per unit area, which bound those of initial data below the equilibrium with zero inflow, are

\[
 v_{0s}n_s,\qquad
 v_{0s}\Theta_s\left[2n_s+\frac{\sigma_s^2}{2}
    (\alpha^2\partial_{U_1U_1}+\partial_{U_2U_2})n_s\right],
 \qquad v_{0s}=\sqrt{\Theta_s/(2\pi m_s)} .
\]

These derivatives hold \(\alpha,\varphi\) fixed and follow by the two tangential Gaussian integrations by parts. At fixed \(K\) the fluxes converge to the corresponding slab values as the data and \(\varepsilon\) approach the planar ones. Multiplying by wall area and duration gives a conditional finite-pulse bound; an electrostatic or magnetic readjustment after absorption requires an evolution theorem.

The order of quantifiers is fixed positive \(t\), thermal parameters and finite Debye scale, then a chosen accuracy and finite wall cutoff, then sufficiently small \(d/a\). The proof supplies no uniform joint estimate as \(t\to0\), as the wall is moved indefinitely into vacuum or as the Debye length becomes singular. In particular the thickness of the planar reflected part at fixed tolerance is already \(O(d/t)\); the condition required here is stronger than merely \(d<a\). Finite curvature in this result is the actual curvature of circular cross-section orbits in a straight cylinder. Bending its periodic axis into Euclidean three-space and retaining a second kinetic invariant, or otherwise solving the genuinely three-dimensional kinetic equilibrium equation, remains open. Stability, Landau collisions and finite-pulse performance require separate bounds.
