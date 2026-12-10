# An exact smooth double layer and its resonant wall response

The nominal two-sheet cylinder admits a smooth finite-width equilibrium with exactly the same three pressure plateaux, guide fields and opposing integrated axial currents. Spreading the sheets changes their response to the prescribed wall. For the sign of the middle field that resonates with the N-220 helicities, a smooth, differentiable, **centered** continuation is already obstructed at first order, even with a freely responding vacuum exterior. The obstruction comes from a regular singular equation in the outer pressure ramp. It is compatible with passing the local ideal interchange test.

## Exact pressure and current at finite width

Write \(s\) for the periodic axial coordinate, \(r\) in units of wall radius, and \(A\) for the common core and exterior axial guide. Throughout this calculation \(B_\theta=K/r\) is the target middle plateau in the chosen units. Use the nominal \(a\simeq0.96010659,\ b=0.999,\ K^2/A^2\simeq0.38893410\) and \(A=5\) T in dimensional field units; equivalently normalize \(A=1\) and restore the factor \(A^2/\mu_0\) in pressure. The physical toroidal/axial current units also contain the chosen length scale. [Reference pressure and root](finite-neutral-winding.md)

Use \(u=r^{-2}\), \(u_a=a^{-2}\), \(u_b=b^{-2}\). Choose two disjoint ramps centered at \(u_a,u_b\), of small positive half-widths \(h_a,h_b\), both away from the wall and axis. For example \(h_a=h_b=10^{-4}\) works. Let \(S\) be a smooth increasing step from zero to one on \((-1,1)\), analytic and strictly increasing in its interior, with flat endpoints and \(S(-t)=1-S(t)\). One choice is \(S(t)=e^{-1/(1+t)}/(e^{-1/(1+t)}+e^{-1/(1-t)})\) inside the interval, extended by its limiting constants. Across the inner ramp take \(\vartheta=(\pi/2)S((u_a-u)/h_a)\), across the outer ramp \(\vartheta=(\pi/2)S((u-u_b)/h_b)\). Join to the constants \(0,\pi/2,0\). Set
\[
 w=\sin^2\vartheta,\qquad
 B_\theta=K\sin\vartheta/r,\qquad B_s=A\cos\vartheta,\qquad
 \mu_0 p'=\tfrac12(A^2-K^2/r^2) w',\qquad p(1)=0.                    \tag{1}
\]
At \(r=0\) use the smooth constant core field. The axisymmetric field is solenoidal and smooth, with strictly positive magnitude everywhere. Substitution into
\[
 \mu_0 p'+(B_s^2+B_\theta^2)'/2=-B_\theta^2/r
\]
verifies static ideal force balance throughout. On each increasing step \(dw\), and on each decreasing step \(-dw\), the unit mass is even in the centered \(u\) coordinate because \(\sin^2(\pi/2-\vartheta)=1-\sin^2\vartheta\). Its first \(u\)-moment is therefore **exactly** \(u_a\) or \(u_b\). Integration of (1) gives
\[
 2\mu_0 p_s=A^2-K^2/b^2,\qquad
 2\mu_0 p_c=K^2(a^{-2}-b^{-2}),\qquad p_{\rm ext}=0 .
\]
The physical core pressure is \(320435.3268\) Pa and the middle pressure is about \(6.07\) MPa. Since \(A^2>K^2/r^2\) on both chosen ramps, \(p\) increases on the inner ramp and decreases on the outer one without overshooting these plateaux. The axial current is \(j_s=K(\sin\vartheta)'/(\mu_0r)\). The integrated ramp currents are \(+2\pi K/\mu_0,-2\pi K/\mu_0\) in the normalized length convention; the axial-current density is smooth and the total current vanishes exactly. There is also the azimuthal current \(j_\theta=-(A\cos\vartheta)'/\mu_0\). The unperturbed vacuum exterior is exactly the uniform guide; its linear response to a wall change is free.

The transverse-dilation identity in the periodic cylinder is \(2\mu_0\int_0^1p\,r\,dr=\int_0^1(A^2-B_s^2)r\,dr\). It follows by integrating the derivative of \(r^2[\mu_0p+|B|^2/2]\). A smooth equilibrium sequence on a **bent** Euclidean torus approaching this straight seed would face the separate horizontal-stress test. In that limit the excess pressure term \(2\mu_0\bar p\) and the vertical mean square from the poloidal field, \(K^2\int_0^1 w(r)\,dr/r\), are both positive. The straight axial \(B_s\) and the physical laboratory vertical component in that test are different components. A shaped branch needs the required exterior wall work when the reference guide's vertical field tends to zero. Smooth cylindrical force balance alone cannot supply that work. [Full-device stress identity](wall-stress-virial.md)

## The local interchange test

Where both magnetic components are nonzero, write \(q=rB_s/B_\theta\) up to a constant. The cylindrical Suydam necessary condition is
\[
 {\cal S}=p'+rB_s^2(q'/q)^2/(8\mu_0)\ \ge0 .
\]
It is strict in the inner ramp because \(p'>0\). On the outer ramp put \(y=-r\vartheta'/(\sin\vartheta\cos\vartheta)>0\), \(D=K^2/(r^2 A^2)>0\). Then
\[
 \frac{8\mu_0 r{\cal S}}{A^2\cos^2\vartheta}
 =(2+y)^2-8(1-D)\sin^2\vartheta\,y>(y-2)^2 .
\]
Thus the nominal adverse outer gradient does not by itself violate Suydam. This necessary test gives neither all-mode ideal stability nor a smooth response to external forcing. The rigid helical-translation trial of the full free column also loses its usual term linear in axial wavenumber, since the exterior poloidal field vanishes. [Distributed-pinch energy principle](https://doi.org/10.1016/0003-4916(60)90023-3) · [Rigid-translation calculation](distributed-current-kink.md)

## Failure of smooth forced response at a resonant outer ramp

Suppose \(A>0,K>0\). Each N-220 incident harmonic \(e^{i(m\theta+ks)}\) with \(m=j>0,k=-n<0\) has a simple resonant radius \(r_*\) in the **interior** of the outer ramp. Indeed \(q=r^2 A\cot\vartheta/K\) increases strictly from zero to infinity there, so \(F=mB_\theta/r+kB_s\) crosses zero once and \(F'(r_*)\ne0\). Also \(p'(r_*)<0\).

On a subinterval where \(F\ne0\) set \(\xi=b_r/(iF)\), with \(b\) the Eulerian first-order magnetic perturbation. This use of Newcomb's radial equation does not require that the proposed family was constructed as an ideal displacement. Differentiating \(B\cdot\nabla p=0\) gives \(iF p_1+p'b_r=0\). Thus for a smooth pressure perturbation, \(\xi=-p_1/p'\) is bounded near this resonance. To check the radial equation directly, put \(h=m/r,\ D_0=h^2+k^2,\ P=\mu_0p_1+B\cdot b\). The tangential linearized forces give
\[
 b_\theta=hP/F-(B_\theta'+B_\theta/r)\xi,\qquad
 b_s=kP/F-B_s'\xi .
\]
Divergence gives \(P=F[(2hB_\theta-F)\xi/r-F\xi']/D_0\). Substitution in the radial force \(P'=iF b_r-2B_\theta b_\theta/r\) yields \((f\xi')'-g\xi=0\) with
\[
 f=\frac{rF^2}{D_0},\qquad
 g=\frac{2k^2\mu_0p'}{D_0}
   +\frac{D_0r^2-1}{D_0r^2}rF^2
   +\frac{2k^2}{rD_0^2}(kB_s-hB_\theta)F .
\]
These are the standard marginal cylindrical coefficients. At the resonant radius \(x=r-r_*\), \(f=f_2 x^2+O(x^3),\ f_2=r_*F'(r_*)^2/D_0(r_*)>0\), and \(g_*=2k^2\mu_0p'(r_*)/D_0(r_*)<0\). The strict Suydam inequality gives \(g_*/f_2>-1/4\), since \(F'(r_*)=kB_s q'/q\) there. Thus the two roots
\[
 \nu_\pm=-\tfrac12\ \pm\sqrt{\tfrac14+g_*/f_2}
\]
are **both strictly negative** and their difference lies strictly between zero and one. The ramp is analytic near \(r_*\), so the regular-singular ordinary differential equation has two independent local solutions with these leading powers. No nonzero combination is bounded on the outer side. Therefore \(\xi=0\) from \(r_*\) through the outer end of the layer by ordinary uniqueness wherever \(F\ne0\). The displayed pressure and tangential formulas then give \(b=0\) there. Singular finite-energy displacements are a different response class; Suydam positivity does not force the smaller indicial exponent to be nonnegative. [Dewar et al., equations (1)–(4) and singular-surface discussion](https://arxiv.org/abs/0810.2392) · [Ideal response to resonant boundary perturbations](https://doi.org/10.1063/1.4931094)

For the **centered** straight reference the exterior is a concentric current-free annulus. Smooth matching gives zero magnetic Cauchy data for that same harmonic on its inner edge; the harmonic vacuum ODE then gives zero field all the way to the wall. Yet linear tangency at the moved conducting wall requires \(b_r(1)=A\partial_s h_{\rm wall}\), nonzero for each nonzero incident N-220 coefficient. Already one such mode excludes a differentiable smooth static continuation with this centered seed, outer wall drive and sign of \(K\). The conclusion is independent of the disposition of possible resonances on the inner ramp.

The obstruction has specific alternatives. Taking \(K<0\) with \(A>0\) makes the **centered first-order** N-220 incident \(m>0,k<0\) nonresonant on both ramps. Whether that response and its nonlinear continuation are smooth requires further analysis; products can excite other helicities. Flattening \(p'\) on resonant surfaces or allowing induced current sheets changes the local connection equation or admissible regularity. At a noncentral reference inside the original circular wall the plasma-centered modes still obey the local obstruction, but the outer boundary mixes angular orders. The centered Fourier contradiction alone does not decide the nominal eccentric case. These qualifications separate the exact smooth radial seed and its verified resonance failure from any shaped constant-pressure sheet equilibrium or smooth shaped reactor.

## A conditional second-order obstruction with the reversed current

Take the same smooth centered seed with \(A>0\), \(K<0\). Write the wall radius as \(1+\epsilon h+\epsilon^2 k_{\rm wall}+o(\epsilon^2)\). Label an oriented complex mode by \((m,n)\) for \(\exp(i(m\theta-ns))\), so a real cosine supplies **both** \((m,n)\) and \((-m,-n)\). The first wall coefficient has support in
\[
\mathcal P=\{(1,n):n=1,3,\ldots,25\}\ \cup\ \{(2,n):n=2,4,\ldots,26\}
\]
and its conjugate. The second coefficient contains the real cosine \(\cos(-\theta-25s)\). Its amplitude in \(k_{\rm wall}\) lies in the exact enclosure
\[
 2^{-48}[1453586884407360617940189189195546,\ 1453586884407360617940189189195547].
\]
To reproduce this row, run `python3 -B computations/wall_fourier.py --wall` from `notes/reasoning/2026-12-09-shaped-wall` and read `k` at angular index `-1`, axial index `25`. The output encloses the real cosine amplitude, so the complex Fourier coefficient is half this interval. [Exact wall coefficient calculation](../2026-12-09-shaped-wall/computations/wall_fourier.py) · [Packet and remainder bounds](../2026-12-09-shaped-wall/packet-certificate.md)

Assume a twice-differentiable, spatially smooth family of static scalar-pressure equilibria in a common physical chart on the outer ramp and vacuum exterior, with smooth transmission, a current-free vacuum exterior and the prescribed wall. Equivalently for this test it suffices that the fields have a second-order expansion there, with the spatial derivatives required to expand force balance and wall tangency and with bounded second-order pressure near the resonance. Assume further that on this outer interval the first-order Eulerian fields contain only modes in \(\mathcal P\cup(-\mathcal P)\), possibly also axisymmetric, longitudinally constant profile changes and rigid transverse translations \((\pm1,0)\). This is a condition on the *response*, stronger than the given support of the first-order wall. It holds if the first-order response is selected by these sectors and all other homogeneous sectors vanish there. The argument does not prove first-order uniqueness.

There is no quadratic forcing in the \((-1,25)\) sector. A sum of two signed first-packet modes with angular index \(-1\) must be \((1,n_o)-(2,n_e)\), so its axial index is at most \(25-2=23\). Adding a permitted zero-frequency mode to a packet mode with axial index 25 gives angular index \(0,1\) or \(2\). Derivatives preserve these labels in cylindrical components. Thus all bilinear first-order terms in force balance, divergence and wall tangency have zero projection on \((-1,25)\). The same selection applies to the geometric boundary terms from evaluating the field at the moved wall. When a circular bend with \(\kappa=O(\epsilon^2)\) is included, its second-order metric perturbation acting on the axisymmetric seed is independent of \(s\) and gives no source in this sector. This uses the physical cylindrical chart at zero bend, or its standard bend with no additional longitudinal forcing. Consequently the second-order field in this sector obeys the *homogeneous* linearized equilibrium equation above, while its outer wall condition is forced by \(b_{2,r}(1)=A\,\partial_s k_{\rm wall}\) in that sector. Its magnitude is nonzero since \(A>0\) and \(n=25\).

For this mode the axial wavenumber in Newcomb's equation is \(k=-25\) and \(m=-1\). On the outer ramp,
\[
 F=|K|\sin\vartheta/r^2-25A\cos\vartheta
   =(|K|\sin\vartheta/r^2)(1-25\widetilde q),\qquad
 \widetilde q=r^2A\cot\vartheta/|K|.
\]
The positive pitch variable \(\widetilde q\) increases from zero to infinity with positive derivative inside this ramp. The radius \(\widetilde q=1/25\) is therefore a simple resonance with \(p'<0\). The strict Suydam estimate above is unchanged under \(K\mapsto-K\). The two indicial powers are strictly negative, while bounded second-order pressure forces bounded radial displacement by \(p_2=-p'\xi_2\) in this homogeneous sector. The only possibility is zero field from the resonance outward, and smooth matching then gives zero in the vacuum annulus up to the wall. This contradicts the prescribed second-order wall condition.

Thus current reversal postpones the centered packet-sector obstruction by one order under these hypotheses. The next argument removes the restriction on longitudinally constant first-order modes for this seed. Additional undriven modes with nonzero axial index could still supply quadratic sources. Inhomogeneous regular-singular equations can have bounded particular solutions. Eccentric reference states, nonsmooth or non-differentiable responses, current sheets, and different pressure profiles require their own tests.

### Longitudinally constant first-order response

Consider a smooth homogeneous first-order perturbation with axial wavenumber zero and angular order \(m\ne0\). Put \(T=B_\theta\), \(Z=B_s\) and take the seed's connected interval \((r_L,r_R)\) where \(T\ne0\), including both ramps and the middle plateau. Both endpoints are positive and \(T,T'\) vanish there. The radial displacement \(\xi=r b_r/(imT)\) need not be bounded at these endpoints. Newcomb's coefficients nevertheless give the exact equation
\[
 (rT^2\xi')'=(m^2-1)T^2\xi/r .
\]
Set \(v=rT^2\xi'\). Then \(im v=rT(b_r+r b_r')-r^2T'b_r\). Bounded \(b_r,b_r'\) imply \(v\to0\) at each endpoint. Also \(|v'|\le C|T|\) since \(|\xi|\le C/|T|\). Near the endpoint \(e\) of either ramp, \(r|T|=|K|\sin\vartheta\) increases as one moves away from \(e\). Thus \(\sup_{s\text{ between }r\text{ and }e}|T(s)|\le (r_R/r_L)|T(r)|\), and integration from \(e\) yields
\[
 |v(r)|\le C |r-e|\,|T(r)|,\qquad |\overline{\xi(r)}v(r)|\le C|r-e|.
\]
Integrate the equation on truncated subintervals after multiplying by \(\bar\xi\), take the real part, and let the endpoints approach \(r_L,r_R\). The boundary products tend to zero. The two nonnegative integrals of \(rT^2|\xi'|^2\) and \((m^2-1)T^2|\xi|^2/r\) therefore vanish. For \(|m|\ge2\), the radial displacement and then the entire perturbation \((b,p_1)\) vanish on the layer. In particular, the putative sector \((-2,0)\) cannot combine with \((1,25)\) on the outer ramp. For \(|m|=1\), \(\xi=c\) is constant across both ramps. The reconstruction formulas give
\[
 (b_r,b_\theta,b_s)=(imTc/r,-T'c,-Z'c),\qquad p_1=-p'c .
\]
Together with its real conjugate this is a rigid transverse translation of the radial profiles. It can be superposed with the forced harmonics at first order without reaching \((-1,25)\) at second order.

All these layer responses have zero magnetic trace on the adjacent vacuum because the profiles are flat there. For \(m\ne0\), an axial-independent curl-free vacuum perturbation has \(b_s=0\), and its transverse scalar potential satisfies the radial harmonic ODE. Zero field at the inner vacuum edge supplies zero Cauchy data, so the perturbation vanishes through the exterior. In the pure axial *plasma* core, the same linearized static equations instead allow axial-independent solenoidal transverse perturbations and permit \(\mu_0p_1=-A b_s\) for \(m\ne0\). For example, smooth fields of these kinds can be supported strictly inside that core. They give zero local quadratic source on the outer interval used above. The axisymmetric \((0,0)\) sector can contain profile changes and already satisfies the frequency selection rule. Consequently the outstanding assumption for this centered seed concerns extra first-order modes with **nonzero** longitudinal frequency.

For \(K<0\) and \(n>0\), every \(m<0\) mode has a unique simple outer-ramp resonance at \(\widetilde q=|m|/n\). Both indicial exponents are negative on both sides. Ordinary uniqueness on each remaining part of that ramp gives zero smooth first-order response there and through the exterior. Conjugation covers the opposite ordered pair of signs. The unresonant handedness still matters. For example an undriven \((1,27)\) mode, if admitted by the full homogeneous boundary problem, could combine with the conjugate of the driven \((2,2)\) mode to reach \((-1,25)\).
