# A compact kinetic pedestal for the magnetic endpoints of the tilted sheet

At every point of a sufficiently small accepted N-238 tilted sheet, its two tangent magnetic traces and its positive pressure jump are the exact end data of a smooth, stationary, neutral, collisionless Vlasov–Maxwell slab. The hot and vacuum states are attained at finite normal distance. Each species may have its own prescribed temperature and compact isotropic hot spectrum. One tangential canonical momentum and the particle energy suffice on this branch. The normal pressure decreases monotonically, and at fixed temperatures the required slab width stays bounded as the pressure action decreases. These are local endpoint and thickness results. They do not produce a stationary smooth toroidal equilibrium from a family of tangent planes. [Tilted magnetic branch](tilted-sheet.md) · [Earlier Maxwellian slab and tails](kinetic-shear-layer.md) · [Asymmetric kinetic equilibria, Allanson et al.](https://doi.org/10.1002/2017GL074168)

## Endpoints and the direction of the scalar potential

Use SI units. Let \(n\) be the constant slab normal, \(x\) its coordinate, and \(B_\pm\perp n\) the inner and outer magnetic fields. Assume

\[
 |B_+|^2-|B_-|^2=2\mu_0p_h>0,\qquad d=|B_+-B_-|,\qquad
 a_-=\frac{\mu_0p_h-d^2/2}{d}>0.
\]

Set \(U_\pm=-n\times B_\pm\), \(e=(U_+-U_-)/d\), \(a_+=a_-+d\), and \(U_0=U_--a_-e\). Then \(U_0\perp e\), \(U_\pm=U_0+a_\pm e\), and \(a_+^2-a_-^2=2\mu_0p_h\). Seek tangential vector potential \(A(x)=U_0x+a(x)e\), so \(B=n\times A'\). The electric field will vanish. The tilt is unrestricted in sign. The condition \(a_->0\) is equivalent to \(B_-\cdot(B_+-B_-)>0\).

For the tilted action ray on any fixed sufficiently small marked N-220 torus, \(d\le C B_0t\) uniformly over the torus and \(\mu_0p_h\ge c B_0^2t\) for sufficiently small accepted \(t>0\). Here \(c,C>0\) and \(B_0\) is the reference field strength. Thus \(d^2/(2\mu_0p_h)=O(t)\) and \(a_-\ge c'B_0>0\). This is why a single monotone scalar front works even though the two fields are not parallel. For general near-parallel pairs the ratio \(d^2/p_h\) need not be small; a two-momentum construction below covers that case.

## Exact neutrality with independent compact hot spectra

For each charged species \(s\), choose a smooth nonnegative compactly supported radial momentum density \(M_s(\pi)=n_s^h F_s(E_s(\pi))\), normalized to \(n_s^h\). One may use either \(E_s=|\pi|^2/(2m_s)\) or \(E_s=(m_s^2c^4+c^2|\pi|^2)^{1/2}\), with \(v_s=\nabla_\pi E_s\). Choose the hot data consistently:

\[
 \sum_s q_s n_s^h=0,\qquad
 \Theta_s=\frac{1}{3 n_s^h}\int \pi\cdot v_s\,M_s\,d\pi>0,\qquad
 \sum_s n_s^h\Theta_s=p_h .
\]

For a scaled radial bump, \(\Theta_s\) varies continuously and strictly from zero to infinity with its momentum scale because \(|\pi|\,|v_s(\pi)|\) does so. Thus the temperatures may be fixed independently, with the overall density scale set by \(p_h\). They are temperatures defined by the hot isotropic pressure moment. The interior of the layer can have anisotropic moments.

Let \(K_s\) be the symmetric probability density of \(\pi\cdot e/q_s\) under \(M_s/n_s^h\), supported on \([-R_s,R_s]\) with \(R_s=\pi_{s,\max}/|q_s|\) in tesla-metres. It is independent of the orientation of \(e\). Take a smooth nonincreasing \(g\) equal to one on \((-\infty,-L_g]\), zero on \([L_g,\infty)\), with \(L_g>0\). For each species set \(g_s=g*\mathop{*}_{r\ne s}K_r\) and take

\[
 f_s(x,\pi)=M_s(\pi)\,
          g_s\!\left(a(x)+\pi\cdot e/q_s\right),\qquad
 L=L_g+\sum_sR_s .
\]

These functions are nonnegative and bounded by their respective prescribed hot spectra. The energy and \(e\cdot(\pi+q_s A)=\pi\cdot e+q_s a\) are exact constants of the stationary Lorentz motion. Direct integration gives \(n_s(x)=n_s^h(g*K_1*\cdots*K_S)(a(x))\) for every species. This yields exact neutral charge at every \(x\), irrespective of the disparate momentum widths and temperatures.

Define the normal momentum flux \(P(a)=\sum_s\int\pi_n v_{n,s} f_s\,d\pi\). It is smooth, nonincreasing, and in \([0,p_h]\), since \(\pi_n v_{n,s}\ge0\). Its value is exactly \(p_h\) for \(a\le-L\) and zero for \(a\ge L\). In fact the *entire distributions* there equal \(M_s\) and zero, respectively. Reflection in either momentum component perpendicular to \(e\) gives zero current in those directions. In the \(e\) direction, for each species, integration by parts gives

\[
 \partial_a\int\pi_n v_{n,s} M_s g_s\,d\pi
 =-q_s\int\pi_n\partial_{\pi_e}(v_{n,s}M_s)g_s\,d\pi
 =-q_s\int\pi_n\partial_{\pi_n}(v_{e,s}M_s)g_s\,d\pi
 =q_s\int v_{e,s}M_sg_s\,d\pi .
\]

The middle equality follows from symmetry of the Hessian of \(E_s\) and the fact that \(M_s\) depends only on energy. The last step uses independence of \(g_s\) from \(\pi_n\). Compact support removes momentum-boundary terms, including in the relativistic case. Ampère's law is therefore exactly \(a''=-\mu_0P'(a)\), with \(j=P'(a)e\). This is the pressure-potential method for tangential kinetic equilibria. The use of the *other species'* marginal kernels gives finite plateaus and independent species moments without inverting a smoothing operator. [Mottez, tangential kinetic equilibria](https://doi.org/10.1063/1.1625373)

## Thickness, location and smooth dependence

The increasing global solution is the inverse of

\[
 x(a)=\int_0^a\frac{dz}{\sqrt{a_-^2+2\mu_0(p_h-P(z))}} .
\]

It has derivative \(a_-\) on the hot side and \(a_+\) on the vacuum side. The transition is contained in an interval of width \(W=x(L)-x(-L)\) satisfying

\[
 \frac{2L}{a_+}\le W\le\frac{2L}{a_-},\qquad
 \sup |j|\le p_h\|g'\|_\infty,\qquad
 \int_\mathbb R j\,dx=\frac{n\times(B_+-B_-)}{\mu_0}.
\]

Thus a finite current density carries the entire prescribed surface-current integral. At fixed temperatures the velocity supports and \(L\) are fixed, so the N-238 ordered small-action limit has \(W=O(L/B_0)\) and \(\sup|j|=O(p_h)\). In planar scalar ideal MHD the same magnetic field and \(p(x)=P(a(x))\) satisfy \(\nabla p=j\times B\) and \(B\cdot\nabla p=0\). For the kinetic solution, the divergence of the actual stress uses only its normal column; its sole nonzero entry in that column is \(P\). This does not assert isotropy of the remaining kinetic components.

The field interpolates along a straight segment, \(B(x)=B_-+\lambda(x)(B_+-B_-)\) with \(\lambda=(a'-a_-)/d\). Its derivative is smooth, nonnegative, compactly supported and integrates to one. Let \(\bar x=\int x\lambda'(x)\,dx\) in the initial gauge and replace profiles by their values at \(x+\bar x\). Then

\[
 \int_{\mathbb R}\big(\lambda(x)-\mathbf1_{x>0}\big)\,dx=0,\qquad
 \int_{\mathbb R} x\,j(x)\,dx=0.
\]

The first identity follows by integration by parts and the new zero barycenter. Consequently one gauge constant makes \(A\) coincide on *both* plateaus with the continuous piecewise-affine sharp vector potential \(U_-x\) or \(U_+x\). The center is in the original transition interval, so the two plateaus begin within \(W\) on either side of the centered origin. The formulas for \(e,a_\pm,U_0\), the quadrature and its strictly monotone inverse are smooth in \((n,B_-,B_+)\) with \(d>0,\ a_->0\) and pressure fixed by the jump. The barycenter is a smooth compact integral (equivalently integrate \(x(a)\partial_a\lambda\,da\) on the fixed interval \([-L,L]\)). Fix hot composition and spectral shapes when varying the boundary data, scaling all densities by the imposed \(p_h\). These arguments give smooth parameter dependence in each finite derivative norm on compact parameter sets within that regime. They do not bound conditioning at \(d=0\).

## Every acute endpoint pair, including a stronger shear

For \(U_-\cdot U_+>0\), \(p_h>0\) and nonparallel endpoints, take \(e_1\parallel U_-+U_+\) and choose \(e_2\perp e_1\) with \(U_-\cdot e_2=w>0\). Then \(U_+\cdot e_2=-w\) and \(a_\pm=U_\pm\cdot e_1>0\), with \(a_+^2-a_-^2=2\mu_0p_h\). Choose the previous scalar cutoff symmetric, \(g(-z)=1-g(z)\), strictly decreasing near zero, and spectra positive near zero. Put \(F_-(z)=P(z)/p_h,\ F_+=1-F_-\). The same marginals and normal-moment weights apply on either of the two axes by radial symmetry. With \(A=A_1e_1+A_2e_2\) take

\[
 f_s=M_s\left[g_s(A_1+\pi_1/q_s)+
 \frac{w^2}{\mu_0p_h}\{1-g_s(A_2+\pi_2/q_s)\}\right].
\]

This is nonnegative, neutral, and exactly stationary once the magnetic equation is solved. Its normal pressure is
\(p_hF_-(A_1)+(w^2/\mu_0)F_+(A_2)\). The two one-dimensional energies separate. The first is the increasing transition above with component speeds \(a_\pm\). The second obeys
\[
 (A_2')^2=w^2[1-2F_+(A_2)],\qquad A_2(0)=A_2'(0)=0 .
\]
Since \(F_+(0)=1/2,\ F_+'(0)>0\), the Newton solution turns smoothly there with strictly negative acceleration. It reaches \(A_2=-L\) in finite time on both sides, and outside that interval has constant velocities \(+w,-w\). The second contribution vanishes exactly on both plateaus. The smooth construction covers arbitrary acute endpoint pairs with the prescribed strength jump; collinear co-directed fields are covered by the scalar front. For compact moment kernels fixed in shape the reflected interval is of order \(L/w\), and the pressure can locally exceed its hot value by \(w^2/(2\mu_0)\). Thus this second construction is unnecessary on the actual small-action tilted branch. Independent centering of the two separated component profiles also matches both vector-potential intercepts. [Earlier separable reflection mechanism](kinetic-shear-layer.md)

## What transfers to a finite pulse or a curved pedestal

In the planar model, a finite specular slab containing the whole transition retains the exact steady state for arbitrary time, since every \(f_s\) is even in normal momentum. A wall placed inside the exterior vacuum plateau receives identically zero particle flux in this collisionless model, even with an absorbing, zero-inflow condition there. The inner wall or incoming hot reservoir must supply boundary data consistent with the steady state. No collisions, reactions or time-dependent electric fields are included.

There is a necessary independent carrier budget. In a one-dimensional pulse of duration \(T\), let \(d_0\) bound the proposed layer width and \(j_0\) the ordinary current density. The jump of the *time-averaged* tangent fields obeys

\[
 \frac{|\Delta\overline B|}{\mu_0}
 \le d_0 j_0+
 \frac{\epsilon_0}{T}\int_{\rm layer}
          |E_t(T,x)-E_t(0,x)|\,dx .
\]

This is integrated Ampère–Maxwell, with \(j_0\) bounded in turn by species charge-density and speed moments. The exact stationary solution has no displacement term. A curved tube generally has tangential-derivative and metric terms; using this planar estimate on it without their bounds would omit physical currents. [Finite-pulse and curvature qualifications](kinetic-interface.md)

At each point of the compact tilted torus the same prescription produces smooth local data, and the field fraction can be centered on that surface. Direct placement on its normal lines does not enforce \(\operatorname{div}B=0\), the tangential derivatives in \(\operatorname{curl}B=\mu_0j\), or canonical-momentum conservation along a particle trajectory. One can see the kinetic error before solving Maxwell. Extend the orthonormal frames parallel along each straight normal and assign the frozen planar fields and distributions there in a tubular neighborhood. The stationary Vlasov residual at fixed lab momentum is precisely \(v_\parallel\cdot\nabla_{\Sigma_x} f_s\), where now \(\parallel\) denotes tangent to the parallel surface at distance \(x\); the normal streaming and magnetic term already cancel fibrewise. For *prescribed* fields and characteristics remaining in this construction, the departure from the launch distribution is bounded in supremum norm by \(T v_{\max,s}\sup|\nabla_{\Sigma_x}f_s|\). This bound requires control over the full particle flight or compatible boundary data. The magnetic terms and the force from changes in self-consistent fields require their own estimates. The radial cylinder continuation uses a separate axial momentum and angular momentum that a shaped Euclidean torus lacks. An actual toroidal realization would have to fit the finite pedestal between its protected core and external hardware and prove pulse control or solve the curved equilibrium; stability of a free ideal **sheet** does not transfer by endpoint matching alone. [Finite-curvature cylinder and Poisson correction](kinetic-cylinder.md) · [Physical symmetry of the shaped wall](wall-symmetries.md)
