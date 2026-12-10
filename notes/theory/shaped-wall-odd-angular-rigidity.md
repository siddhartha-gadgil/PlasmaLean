# A sheared magnetic guide forces a stationary angular dipole

| Field | Value |
|---|---|
| ID | N-341 |
| Kind | Angular rigidity of stationary particle transport and a finite-interval obstruction in the original shaped guide |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-220 vacuum well and strictly twisted magnetic marks, N-231 affine invariants, N-337 isotropic affine current, N-339 conformal fields on the shaped wall and marks |
| Dependency requirement | Source-free transport with isotropic even angular part. The stationary theorem allows static electrostatic fields and an analytic sheared magnetic field. The time-dependent distribution theorem uses the fixed N-220 magnetic field, zero electric field and smoothness throughout a positive open time interval. |
| Produces | All higher odd angular harmonics vanish. In the original fixed guide and specular chamber every species must be radial and spatially and temporally constant on each energy shell, even during an arbitrarily short open interval maintaining the hypotheses. An internal stationary test uses the original twisted mark without a wall condition. |
| Status | Complete mathematical proofs of the angular and geometric reductions. Lean checks the latitude elimination, pitch integration, analytic continuation, vacuum shear norm, twist iterate growth, finite-band gyroperiod cancellation and equatorial polynomial division. |
| Lean evidence | In `PlasmaLean.Design.OddAngularRigidity`, `latitude_quadrupole` and `pitch_derivative` check the angular tests, `dense_shear_removes_residual` uses analytic shear and a continuous residual, `vacuum_shear_norm` takes the critical-point Bochner data, and `twist_exceeds_bound` takes the graph return recurrence. `period_separates_slope` and `equator_factor` verify the two coefficient eliminations for the time-dependent argument. |
| Last updated | 11 December 2026 |

In the original shaped vacuum guide with zero electric field and its specular wall, **no smooth source-free distribution can sustain a hot core and a cold edge over any open time interval while its even angular part stays isotropic**. The argument allows every odd harmonic and an evolving distribution at the outset. At fixed momentum radius the spatially varying gyrofrequency separates the evolving angular modes. Magnetic shear then forces the surviving odd spectrum to be dipolar, and the shaped boundary excludes that dipole. A stationary version permits nonconstant electrostatic potential. Analyticity of the **field** extends the angular restriction through the volume. The distributions themselves can be smooth and nonanalytic. [Shaped vacuum guide, magnetic wells and marks](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Previous dipole obstruction](shaped-wall-conformal-current.md)

## Separating gyro-angle and pitch in the exact particle equation

Take a massive species of nonzero charge \(q\) in a connected Euclidean plasma region. Assume a smooth, static \(B\), \(E=-\nabla\phi\), and a \(C^2\) stationary source-free distribution, with sufficient moment integrability when computing density or current. Write \(u=K(p)+q\phi(x)\), \(K=\sqrt{m^2c^4+c^2|p|^2}-mc^2\), \(D=\sqrt{m^2+|p|^2/c^2}\), and \(\omega=p/r\), \(r=|p|>0\). Thus \(v=p/D\), and on a shell \(u\) the radius \(r=r(x,u)\) varies with \(x\). Suppose
\[
  f(x,p)=a(x,u)+g(x,u,\omega),\qquad g(x,u,-\omega)=-g(x,u,\omega).
\]
Equivalently, \([f(x,p)+f(x,-p)]/2\) is direction-independent at fixed \(x,|p|\). This is more restrictive than isotropy of the integrated second moment. An even harmonic of degree four, for example, leaves that tensor unchanged by angular orthogonality.

Along every full particle orbit, \(u\) is conserved. Multiplying its transport operator by \(D\) in the coordinates \((x,u,\omega)\) gives
\[
 r\,\omega\cdot\nabla_x+
 \frac{qD}{r}\{E-\omega(E\cdot\omega)\}\cdot\nabla_\omega+
 q(\omega\times B)\cdot\nabla_\omega ,
\]
where spatial differentiation holds \(u,\omega\) fixed. The first two terms exchange angular parity, and magnetic rotation preserves parity. The odd part of the equation reads \(q(\omega\times B)\cdot\nabla_\omega g=-r\,\omega\cdot\nabla_x a\). At \(B\ne0\) let \(h=B/|B|\). Evaluation at the pole \(\omega=h\) yields \(h\cdot\nabla_x a=0\). Choose
\[
 b=\frac{B\times\nabla_x a}{q|B|^2}.
\]
Then \(\nabla_x a+q B\times b=0\). Subtract \(p\cdot b\) from \(g\). The remainder is annihilated by rotation about \(h\), so it is constant on each latitude of the momentum sphere:
\[
 g=p\cdot b+G(x,u,s),\qquad s=\omega\cdot h,\qquad G(x,u,-s)=-G(x,u,s).
\]
This derives the axisymmetric remainder on each sphere from the transport equation. The gyromotion has been retained exactly. [Taylor and Newton, kinetic equations and velocity coordinates](https://www-thphys.physics.ox.ac.uk/people/AlexanderSchekochihin/notes/PlasmaClassics/taylor_newton15.pdf)

The even equation for these two terms is
\[
\begin{split}
0={}&r^2\omega_i\omega_j\partial_i b_j+qD E\cdot b
  +r\,\omega\cdot(\nabla_xG)_{u,s}
  +rG_s\,\omega_i\omega_j\partial_i h_j\\
 &+\frac{qD}{r}G_s\{E\cdot h-s\,E\cdot\omega\}.
\end{split}
\]
For the first term differentiate the Cartesian quantity \(p\cdot b(x,u)\) along the orbit. This includes the spatial variation of momentum radius and accounts for precisely the displayed electric term. Fix \(-1<s<1\) and take an orthonormal transverse pair \(e_1,e_2\). Then \(\omega=s h+\sqrt{1-s^2}(e_1\cos\vartheta+e_2\sin\vartheta)\). The electric terms and the direct derivative of \(G\) have azimuthal degrees at most one. For a vector field \(v\) put
\[
  \mathcal S_h(v)=
  \left.(\Pi\,{\rm sym}\nabla v\,\Pi)\right|_{h^\perp}^{\rm TF},
  \qquad \Pi=I-hh^{\mathsf T}.
\]
The superscript subtracts half the two-dimensional trace. Extracting azimuthal degree two and cancelling the positive factor \(r(1-s^2)\) gives
\[
             r\,\mathcal S_h(b)+G_s(x,u,s)\,\mathcal S_h(h)=0.                 \tag{1}
\]
For instance, test the quadratic polynomial in \((\cos\vartheta,\sin\vartheta)\) at the four axial points on the circle and at \((3/5,4/5)\). These evaluations eliminate both trace-free components independently of every lower harmonic.

If \(\mathcal S_h(h)\ne0\), subtract (1) at two pitches. Their \(G_s\) agree. Oddness gives \(G(s)=G_s(0)s\) on the whole sphere by integration and continuity to the poles. Thus the full odd part is \(p\cdot[b+(G_s(0)/r)h]\) there. This is a pointwise restriction on the entire odd spectrum, even if no angular series was specified.

## Continuation and two field tests

Assume \(B\) is real analytic on the connected open plasma domain \(\Omega\). Write \(t=|B|^2\), \(P=t I-BB^{\mathsf T}\), \(A={\rm sym}\nabla B\). The globally analytic tensor
\[
 T=PAP-\tfrac12 {\rm tr}(PA)P
\]
equals \(|B|^5\,\mathcal S_h(h)\) where \(B\ne0\), with the transverse tensor represented by zero along \(h\). The projected derivative of the normalizing factor drops out. If \(T\) is nonzero anywhere, its nonzero set is dense by the analytic identity theorem applied to its squared norm. This argument crosses magnetic nulls without dividing there. For a fixed energy \(u\), each accessible component \(\{x:u>q\phi(x)\}\) is open. The dipole coefficient there can be computed smoothly as
\[
 b_{\rm tot}(x,u)=\frac{3}{4\pi r}\int_{S^2}\omega g(x,u,\omega)\,d\omega .
\]
For every \(\omega\) the continuous residual \(g-r\omega\cdot b_{\rm tot}\) vanishes on the dense set supplied by (1), hence throughout the component. Where \(B\) has lower regularity the same conclusion holds if shear is directly known to be nonzero densely. The assumptions allow nonsheared regions of a merely smooth field to require their own analysis.

**A vacuum well.** At a nonzero critical point of \(|B|\) in a Euclidean curl-free and divergence-free field, \(\nabla B\) is symmetric and traceless and annihilates \(B\). In coordinates with \(h=e_3\), only its traceless symmetric \(2\)-by-\(2\) transverse block survives. Each component of \(B\) is harmonic, so
\[
    \|\mathcal S_h(h)\|_{\rm F}^2
       =\frac{\|\nabla B\|_{\rm F}^2}{|B|^2}
       =\frac{\Delta |B|^2}{2|B|^2}.
\]
A nonzero Morse minimum of strength makes the right side strictly positive. The N-220 field has such a minimum in every cell. This gives both a point of nonzero shear and its magnitude without integrating a particle orbit. [Original magnetic well](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Vacuum critical-point identities](shaped-wall-orbit-momentum.md)

**A strictly twisted return map.** Let \(B\ne0\) be solenoidal near a smooth invariant torus transverse to the chosen section in an invariant graph. On vectors modulo the field direction use the Euclidean transverse metric \(g_\perp(V,W)=\langle\Pi V,\Pi W\rangle\). Along \(h\), its Lie derivative on \(h^\perp\) is twice the symmetric transverse derivative of \(h\). Its trace part is \(({\rm div}\,h)g_\perp\), since \(h\) has unit length. Solenoidality of \(|B|h\) gives \(h(\log |B|)=-{\rm div}\,h\). Consequently zero transverse shear at every point of the torus would preserve \(|B|g_\perp\) for all linearized flow maps along its field lines. It suffices that this equality hold on the torus itself. Changing the flight time by a function of the section point adds a vertical tangent multiple of \(h\) to the return derivative, which the quotient metric kills. Thus every iterate of the full Poincaré return along the compact graph would have bounded derivative in any fixed smooth section coordinates. [Baird and Eastwood on conformal foliations and horizontal metric variation](https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/4da3b9b2-37ec-4c76-845f-16e17a3fc119/content) · [Conformal foliations and shear-free ray congruences](https://arxiv.org/abs/dg-ga/9603005)

Here are the hypotheses on the return that contradict this boundedness. Write its section coordinates as \((\theta,I)\), with invariant flux form \(\rho(\theta,I)d\theta\,dI,\ \rho>0\). Write the graph \(I=I_0(\theta)\). Assume the angle on the graph has a smooth orientation-preserving circle conjugacy \(\theta=H(\alpha)\), \(H'>0\), to rotation by \(\nu\), and the radial derivative of the angular lift \(\partial_I\theta'\) has a strict fixed sign on the graph. Define
\[
    J=H'(\alpha)\int_{I_0(H(\alpha))}^I \rho(H(\alpha),s)\,ds.
\]
The section area is now \(d\alpha\,dJ\), and on \(J=0\) the map is \((\alpha,0)\mapsto(\alpha+\nu,0)\). Its derivative on the graph is therefore
\[
 \begin{pmatrix}1&A(\alpha)\\0&1\end{pmatrix},\qquad
 A(\alpha)=\frac{\partial_I\theta'}{H'(\alpha+\nu)H'(\alpha)\rho(H(\alpha),I_0(H(\alpha)))} .
\]
The upper-right entry of the \(n\)-th iterate is \(\sum_{j=0}^{n-1}A(\alpha+j\nu)\), of absolute value at least \(n\min |A|\). This rules out an invariant transverse metric on the graph. Hence the magnetic shear is nonzero somewhere **on each** such magnetic torus. This test works for a current-carrying field and so requires no vacuum identity. The N-220 full toroidal return has the strict twist and smooth KAM conjugacies in both marked collars. Rotation numbers alone do not imply the derivative hypothesis. [Full-turn twist and magnetic flux coordinates](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## Consequences for the actual wall and magnetic marks

At fixed \(u\), the resulting angular dipole obeys N-339's conformal Killing equation on each accessible component. If that component reaches an open patch of the original specular analytic wall, the comparison of reflected momenta makes the conformal field tangent there. The wall computation forces it to vanish identically. The odd stationary equation now gives \(\nabla_x a|_u=0\), so \(f\) is a function of energy alone on that component. In particular every shell above \(\max_{\bar\Omega}q\phi\) has this property in the filled chamber. Lower shells cut off from the wall by electrostatic turning surfaces retain the separate component qualification. [Wall Fourier obstruction and trapped-shell distinction](shaped-wall-conformal-current.md)

In a pointwise neutral chamber with an equipotential connected conducting boundary and electrostatic Gauss law, the Dirichlet problem gives constant \(\phi\). Each positive kinetic energy then reaches the full spatial domain in the shell sense used here. Every species distribution is spatially uniform and radial, and the particle current vanishes. Its density and pressure cannot realize the required hot core and cold edge. This conclusion applies to analytic magnetic fields with the stated nonzero shear. It does not assume that individual particle trajectories physically reach the wall at that energy.

There is also an internal test at \(E=0\). If the field agrees with the original magnetic guide in a full neighborhood of an entire original marked torus, the stationary dipole equation implies \(\nabla_x a=-q B\times b_{\rm tot}\). The local flow of \(b_{\rm tot}\) preserves the closed magnetic flux form \(\iota_B dV\), hence the field lines. The original irrational graph is locally unique at its winding by strict full-turn twist. Its small-time images must coincide with it, making \(b_{\rm tot}\) tangent to the original embedded mark. N-339 excludes such a nonzero conformal field. Vanishing on the collar determines the conformal polynomial throughout a connected shell on which the dipole reduction holds. In particular the original vacuum guide throughout the chamber excludes stationary energy gradients in this class without using material reflection. [Marked-torus tangency proof](shaped-wall-conformal-current.md)

## An evolving distribution on any open time interval in the fixed guide

Now fix \(E=0\) and the original \(B=B_{\rm N220}(x)\) throughout the chamber and throughout an open interval of positive duration. Assume the collisionless distributions are smooth and maintain isotropic even angular part at every interior time. Fix a species, radius \(r>0\) and time \(t_0\) in the interval. Here \(D\) depends only on \(r\). Let \(\tau=t-t_0\). The gyrofrequency \(\Omega(x)=q|B(x)|/D\) is nonzero. Use a smooth orthonormal frame about \(h=B/|B|\) locally in space. For each degree \(j\) and azimuthal order \(m\), write \(Y_j^m(x,\omega)\) for the spherical harmonic in this moving frame. Choose the azimuthal sign convention in which pure gyro-rotation transports its coefficient by \(e^{im\Omega\tau}\).

The odd equation contains \(D\partial_t g+q(\omega\times B)\cdot\nabla_\omega g\) and \(r\,\omega\cdot\nabla_x a\). The latter has degree one. Therefore every odd degree \(j\ge3\) evolves at fixed \(x\) by pure rotation, and its coefficient is \(c_{jm}(x)e^{im\Omega(x)\tau}\). Each \(c_{jm}\) is the spherical projection at \(t_0\). The even equation is \(D\partial_t a+r\,\omega\cdot\nabla_x g=0\). [Spherical harmonics, azimuthal phases and orthogonality](https://dlmf.nist.gov/14.30)

**Project before separating frequencies.** Fix any even degree \(L\ge4\) and project this last equation onto its entire angular subspace by \(\mathcal P_L\). Multiplication by a Cartesian component of \(\omega\) carries degree \(j\) into \(j-1,j+1\). Indeed, for a harmonic homogeneous polynomial \(H_j\) in three dimensions, \(x_iH_j-|x|^2\partial_i H_j/(2j+1)\) is harmonic of degree \(j+1\). Spatial differentiation of the local angular frame preserves angular degree, since it differentiates rotations. Thus only \(j=L-1\) and \(j=L+1\) enter the projected equation. Both satisfy \(j\ge3\). There is a finite identity at the chosen spatial point with coefficients in the degree \(L\) space,
\[
 \sum_{m=-L-1}^{L+1} (A_m+\tau C_m)e^{im\Omega\tau}=0 .
\]
Here \(A_m\) contains all derivatives of the initial coefficients and the moving frame. The time-linear coefficient is
\[
 C_m=im\,\mathcal P_L\left[(\omega\cdot\nabla\Omega)
             \sum_{j\in\{L-1,L+1\}}c_{jm}Y_j^m\right],
\]
with a zero coefficient for a nonexistent \(m\). We divided the equation by \(r>0\). The factor \(\tau\) comes only from differentiating the spatial gyrofrequency in \(e^{im\Omega\tau}\). The projection can equivalently be obtained by pairing with one test harmonic and moving angular multiplication onto that test. This derivation requires no convergence or analyticity of an infinite time series.

The finite exponential polynomial is real analytic in \(\tau\). Vanishing on any open interval therefore makes this **coefficient identity** valid on the real line. Subtract its value at \(\tau\) from its value at \(\tau+2\pi/|\Omega|\). Fourier orthogonality over one period gives \(C_m=0\) for every \(m\). The distribution itself is required only during the given pulse interval.

For \(m\ne0\) let \(g_m^{\rm hi}(\omega)\) be the \(m\)-th azimuthal projection of the odd part at \(t_0\) after removal of degree one. This is a smooth angular function obtained directly by averaging rotations with the character \(e^{-im\vartheta}\). At the chosen point the preceding finite tests for all \(L\ge4\) say \((\omega\cdot\nabla\Omega)g_m^{\rm hi}\) has zero projection on every such even degree. The product is even, so completeness of the spherical harmonics makes it a sum of degrees zero and two. Equivalently it is the restriction of a homogeneous quadratic polynomial in \(\omega\), using \(|\omega|^2=1\) for the constant.

Where \(\nabla\Omega\ne0\), this quadratic vanishes on the great circle \(\omega\cdot\nabla\Omega=0\). Rotate coordinates so that this is the equator \(z=0\). The coefficients of \(x^2,xy,y^2\) vanish, leaving \(z\) times a linear form. After division away from the equator and extension by continuity, \(g_m^{\rm hi}\) itself is linear on the sphere. Its degree-one projection was removed, hence \(g_m^{\rm hi}=0\). This holds for every \(m\ne0\). The surviving high odd modes are axisymmetric about \(h\) and the \(m=0\) evolution leaves them stationary. This argument holds on the open set \(\nabla|B|\ne0\), allowing spatial differentiation there.

On that open set write \(g=p\cdot b(x,t)+G(x,t,\omega\cdot h)\) at the fixed radius. Taking azimuthal degree two of the even equation gives (1) once more, since \(D\partial_t a\) has degree zero. At points of nonzero transverse shear this eliminates every remaining odd degree above one. The original analytic guide has nonconstant strength by its Morse minimum, so \(\nabla|B|\ne0\) densely. The shear test gives a second dense open set, and their intersection is dense. Continuity now gives a global angular dipole at every interior time and every positive radius. **No particle boundary condition was used to obtain this angular conclusion.**

Finally the even degree-two equation for \(p\cdot b_{\rm tot}(x,r,t)\) makes \(b_{\rm tot}\) conformal Killing at fixed time and radius. Specular reflection on the original N-220 wall forces it to vanish by N-339. With \(g=0\) throughout the interval, the even and odd transport equations separately give \(\partial_t a=0\) and \(\nabla_x a=0\). The density, trace temperature and pressure are uniform in space and time for each species. This excludes a hot core with a cooler occupied edge for this finite-pulse class. Allowing an inductive field, a time-varying magnetic guide, kinetic sources or even angular harmonics changes the coefficient equations. In particular the conclusion places no minimum pulse length or numerical transport bound on such alternatives. [Finite-interval conformal-wall calculation](shaped-wall-conformal-current.md)

The transverse shear hypothesis has content. In a uniform magnetic field \(B=B_0 e_z\) on a filled circular cylinder periodic in \(z\), the three quantities \(p_z,|p|^2,K\) are conserved and unchanged by radial specular reflection. A radial thermal law can be multiplied by
\[
 1+\epsilon\,\frac{p_z(5p_z^2-3|p|^2)}{(p_*^2+|p|^2)^{3/2}},
 \qquad p_*>0,\quad |\epsilon|<\tfrac12 .
\]
The odd angular perturbation is a pure degree-three Legendre harmonic and is bounded in magnitude by \(2|\epsilon|\). It contributes zero density, current and full raw stress, so neutral species and the uniform guide remain self-consistent. It survives at every radius despite having isotropic even part. [Lean statements and hypotheses](../../PlasmaLean/Design/OddAngularRigidity.lean)
