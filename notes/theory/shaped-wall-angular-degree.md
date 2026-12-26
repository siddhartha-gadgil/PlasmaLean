# Angular degree required by the wall-power cap

| Field | Value |
|---|---|
| ID | N-367 |
| Kind | Sharp angular moment extremum, quantitative degree exclusion and grazing transport on the torus |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-345 kinetic inertia and material bounds, N-356 trace-weighted angular budget, N-354 grazing transport |
| Produces | A trace-weighted angular marginal of degree at most 1,313,269 fails the operating cap. A degree bound on each energy shell of at most 1,412,945 also fails. A smooth uniformly finite-degree grazing trace on the toroidal material is stationary on any open collisionless operating interval. |
| Requires | Nonnegative physical angular densities, gross specular power and mixture/inertia premises of N-356; the degree test needs no spatial regularity. The grazing dynamics result separately requires a static wall, classical specular grazing traces and source-free transport there. |
| Status | Analytic bound and sharp finite-degree variational characterization. Angular moment feasibility alone does not establish existence of a qualifying kinetic solution. |
| Lean evidence | PlasmaLean.Design.AngularWallDegree checks the finite-factor peak, moment integrals, total-variation tail inequalities, normalized speed and inertia budget, the two large degree thresholds and the skew-adjoint descent used at grazing. The factorization, positivity representation and geometric Fourier reduction are described below. |
| Last updated | 11 December 2026 |

On the original shaped vessel, even a positive expansion using a million spherical-harmonic degrees cannot represent the wall angular concentration required at the operating point. With the N-356 material assumptions, mean pressure \(\bar p\ge429000\ {\rm Pa}\) and one-way gross power \(\bar Q\le600\ {\rm W/m^2}\), two distinct tests apply.

- The aggregate pressure-weighted distribution of \(u=|\omega\cdot n|\), with actual wall, time, species and energy weights, cannot be a polynomial arising from angular degree \(L\le1{,}313{,}269\).
- If each momentum shell and species uses an angular density of degree at most \(L\), even \(L\le1{,}412{,}945\) is excluded. Fast particles must pay their own gross incidence: if \(90\%\) of the trace has \(K/P\ge0.99c\), that energetic component alone requires a shell degree greater than \(4.49\times10^{11}\).

These bounds permit arbitrary azimuthal dependence around either the wall normal or the magnetic guide. They apply to a single readout or the joint wall-time probability when only the gate mean is capped. No stationary kinetic equation is needed for either numerical conclusion. [N-356 angular budget](shaped-wall-angular-budget.md)

## The normalized angular marginal

Sample the direction sphere with probability proportional to \(\chi f\,d^3\mathbf p\), \(\chi=\mathbf p\cdot v\), and sample the wall, time, energy and species with their actual contributions to \(3\bar p\). A probability density on a sphere of spherical-harmonic degree at most \(L\) is the restriction of a polynomial in the three velocity direction components of degree at most \(L\). After averaging over the normal azimuth, only the zonal harmonics \(P_j(\omega\cdot n)\) survive in the local wall frame. Folding the two signs of the normal component leaves an even nonnegative polynomial \(A(u)\) of degree at most \(d=2\lfloor L/2\rfloor\), normalized by \(\int_0^1 A(u)\,du=1\). A positive mixture of shell marginals of the same maximum degree has this form too. Azimuthal averaging, rotation of the local frame, and weighting by the actual radial trace preserve the bound. Conversely every such \(A\) is a spatially local angular law on the sphere, by assigning density \(A(|\omega\cdot n|)\) relative to uniform solid-angle probability. Tests against \(u\) alone therefore lose no optimality when reduced to this scalar polynomial problem.

Define \(T(\theta)=\cos^2\theta\,A(\sin\theta)\). It is a nonnegative trigonometric polynomial of period \(\pi\), degree at most \(d/2+1\) in the variable \(2\theta\). Fejér–Riesz gives \(T=|\sum_{k=0}^{d/2+1}c_k e^{2ik\theta}|^2\). The period mean is \(\sum|c_k|^2\), and Cauchy–Schwarz bounds the peak by \((d/2+2)\) times the mean. Also
\[
 \frac1\pi\int_{-\pi/2}^{\pi/2}T(\theta)\,d\theta
   =\frac2\pi\int_0^1\sqrt{1-u^2}\,A(u)\,du\le\frac2\pi .
\]
Thus \(A(u)\le (L+4)/[\pi(1-u^2)]\). On \(0\le u\le b<1\), set \(C=(L+4)/[\pi(1-b^2)]\) or use any larger constant. If \(Cb\ge1\), then \(\Pr(u>x)\ge1-Cx\) for \(0\le x\le1/C\). Integrating that tail gives, for every \(a>0\),
\[
                  \mathbb E[u^a]\ge\frac{1}{(a+1)C^a}.                    \tag{1}
\]
For an exclusion of all \(L\le L_0\), the single \(C\) calculated from \(L_0\) applies even to degrees for which their individual \(Cb<1\). [Fejér–Riesz factorization](https://encyclopediaofmath.org/wiki/Fej%C3%A9r-Riesz_theorem)

## Pressure, energy shells and approximate degree

At the operating cap N-356 gives \(J=\mathbb E[u^{2/3}]<0.00010732\). Use \(b=0.001\). With \(L_0=1{,}313{,}269\), the rational upper bound \(C_*=(L_0+4)/(3.1415926\cdot0.999999)\) satisfies \(\big((5/3)0.00010732\big)^3 C_*^2<1\). Equation (1) contradicts that inequality. The \(2/3\) moment is available even when speed and direction are strongly correlated. [Derivation of the fractional angular moment](shaped-wall-angular-budget.md)

For the shell version let \(m\) be a common lower bound on the conditional mean of \(u\) on each energy shell. The wall law and mass shell give \(\mathbb E[Vu]\le4\bar Q/(3\bar p)\), where \(V=|v|\), and \(\mathbb E[V^{-2}]\le\bar M/(3\bar p)\), with the kinetic inertia bound \(\bar M\le0.197+6.07\times10^{-7}\bar p\). Zero-speed particles have zero trace weight. The shell lower bound gives \(\mathbb E[Vu]\ge m\mathbb E[V]\); Jensen gives \(\mathbb E[V]^2\mathbb E[V^{-2}]\ge1\). Therefore
\[
 m^2\le \left(\frac{4\bar Q}{3\bar p}\right)^2\frac{\bar M}{3\bar p}
 \le \left(\frac{2400}{3\cdot429000}\right)^2
       \frac{0.197+6.07\times10^{-7}\cdot429000}{3\cdot429000}.
\]
At \(L_0=1{,}412{,}945\), (1) gives \(m\ge1/(2C_*)\), whose square is strictly larger than this right side. The arithmetic uses exact rational comparisons with \(\pi>3.1415926\); it does not rely on solving a million-dimensional matrix problem. [Wall inertia and material assumptions](shaped-wall-kinetic-wall-impulse.md)

More generally a cohort of pressure fraction \(w\), comprising whole shells or a positive additive subdistribution with its own conditional angular degree, and \(K/P\ge s\) consumes \(\bar Q\ge(3\bar p/2)w s/(2C)\). This follows directly from \(\bar Q=(3\bar p/2)\mathbb E[(K/P)u]\). The numerical fast-cohort example uses \(w=0.9,\ s=0.99c,\ b=0.001\); it needs no electron occupation assumption. A cohort chosen by a pitch cut has to justify a new degree bound after that cut. An arbitrary complementary tail costs nonnegative power.

There are two useful partial versions for the aggregate moment.

- If a pressure fraction \(w\) is a positive degree-\(L\) subcomponent, \(J\ge w/[(5/3)C^{2/3}]\). At \(L=100,\ b=0.1\), for instance, the low-degree fraction is below \(0.19\%\).
- If the actual normalized marginal has total variation distance \(\delta\) from a positive degree-\(L\) probability, its tail is at least \(1-\delta-Cx\) up to \(x=(1-\delta)/C\), when this is within the certified belt. Therefore \(\mathbb E[u^a]\ge(1-\delta)^{a+1}/[(a+1)C^a]\). For signed truncated approximations one must first have a positive probability approximant or a directly verified tail error. With \(a=2/3\), the bound is \((1-\delta)^5\le(5J/3)^3C^2\).

## The sharp finite-degree problem

Let \(n=\lfloor L/2\rfloor\) and \(y=u^2\). The best possible constant in an angular moment bound is the minimum of the normalized moment over nonnegative degree-\(n\) polynomials on \([0,1]\), with base weight \(dy/(2\sqrt y)\). Markov–Lukács gives the following blocks of squared polynomials. A block \((k,\alpha,\beta)\) means \(y^\alpha(1-y)^\beta p_k(y)^2\) with \(\deg p_k\le k\). For \(n=2j\), use \((j,0,0)\) and \((j-1,1,1)\), omitting a negative degree. For \(n=2j+1\), use \((j,1,0)\) and \((j,0,1)\). Every nonnegative polynomial has this representation as a sum, and every single block is admissible. [Szegő, *Orthogonal Polynomials*, Theorem 1.21.1](https://people.math.osu.edu/nevai.1/SZEGO/szego%3Dszego1975%3Dops%3DOCR.pdf) · [Interval positivity and polynomial optimization](https://mathweb.ucsd.edu/~njw/Teaching/Sp19_245C/LectureNotes_245C02.pdf)

In each block form matrices \(M_a\), indexed by \(i,j'=0,\ldots,k\), with
\[
 (M_a)_{ij'}=\tfrac12\int_0^1 y^{i+j'+\alpha+(a-1)/2}(1-y)^\beta\,dy .
\]
The exact minimum of \(\mathbb E[u^a]\) is the smallest among the blocks' least generalized eigenvalues of \(M_a c=\lambda M_0 c\). The denominators are positive definite; the quotient of a sum is a positive weighted average of the individual block quotients. A minimizing eigenvector squared with its block weight attains the optimum. Each entry is rational for rational \(a\), since \(\beta\) is 0 or 1. Replacing the numerator by the integral over \(0\le y\le b^2\) and taking the largest eigenvalue gives the exact belt-mass optimum by the same argument. At \(L=0\) the minimum is \(1/(a+1)\). At \(L=2\) it is \(3/[(a+1)(a+3)]\), attained by \(A(u)=3(1-u^2)/2\). These are sharp angular results; speed, occupation and transport can impose further constraints.

The exponent of \(L\) in (1) is optimal. For integer \(N\ge2\), normalize the nonnegative angular profile
\[
 B_N(u)=\left[\frac{\sin(N\arcsin u)}{Nu}\right]^4 .
\]
At \(u=0\) use its continuous value. The Chebyshev formula for \(\sin(N\theta)/\sin\theta\) and parity show this is an even polynomial in \(u\) of degree at most \(4(N-1)\). It obeys \(B_N\le\min(1,(Nu)^{-4})\) and \(B_N\ge (2/\pi)^4\) on \([0,1/(2N)]\), using the sine chord bound. Thus for \(0<a<3\) its normalized moment is at most \((\pi^4/8)[(a+1)^{-1}+(3-a)^{-1}]N^{-a}\). Very high finite degrees can meet an angular moment test. A small addition of a uniform density gives strictly positive approximants with the same order if its weight is \(O(N^{-a})\).

## A finite-time rigidity test on the toroidal unit tangent bundle

At fixed momentum magnitude \(P>0\) consider the actual grazing trace \(h(\tau,x,\theta)\), where \(\theta\) parametrizes the unit tangent direction at \(x\) and \(V\) is the fixed species speed. Assume smoothness through grazing, a static material with specular traces, \(E=0\), tangent \(B\), and vanishing source at the grazing phase points on an open time interval. Specular symmetry sets the normal momentum derivative to zero there. The magnetic force is normal at tangent velocity. The curvature term arising on differentiating a tangent momentum along a surface geodesic is also normal and has zero contribution. Consequently
\[
                        (\partial_\tau+V X)h=0,
\]
where \(X\) is the intrinsic geodesic vector field of the fixed wall. The full velocity distribution and its azimuthal derivative may be nonzero and non-axisymmetric. [Grazing kinetic reduction](shaped-wall-grazing-gyrotropy.md)

Suppose \(h\) has a common finite angular degree \(L\) throughout the interval, as holds for a restriction of full-sphere harmonics of degree at most \(L\). Uniformize the oriented wall torus by a flat lattice torus with global isothermal coordinate \(z=x_1+ix_2\) on its cover and periodic conformal factor \(e^{2\lambda}\). Write \(h=\sum_{|j|\le L} a_j(\tau,z)e^{ij\theta}\), where \(\theta\) is measured in the conformal orthonormal frame. The part of \(X\) raising the degree is
\[
  X_+(a_j e^{ij\theta})=e^{(j-1)\lambda}
       \partial_z(e^{-j\lambda}a_j)e^{i(j+1)\theta}.
\]
The \(L+1\) equation gives \(a_L=c_L(\tau)e^{L\lambda}\), since a periodic antiholomorphic function is constant. When \(L\ge1\), the next coefficient gives
\[
 \partial_z(e^{-(L-1)\lambda}a_{L-1})
       =-V^{-1} c'_L(\tau)e^{2\lambda}.
\]
Its cell integral vanishes on the left by periodicity. The wall area is positive, hence \(c'_L=0\). Reality handles degree \(-L\). At \(L=0\) the angle-independent solution has both zero spatial gradient and zero time derivative. [Isothermal geodesic Fourier operators](https://users.jyu.fi/~salomi/pub/surveychina16.pdf) · [Uniformization and global torus coordinates](https://doi.org/10.1017/etds.2024.48)

It follows that a time derivative drops the maximum grazing degree by at least one and solves the same static transport equation. Induction gives \(\partial_\tau^{L+1}h=0\). At any time, put \(v_j=\partial_\tau^j h=(-VX)^jh\) in real \(L^2\) of the unit tangent bundle. Skew-adjointness under Liouville measure gives \(\|v_{j+1}\|^2=-\langle v_j,v_{j+2}\rangle\). Descending from \(v_{L+1}=0\) shows \(\partial_\tau h=0\), hence \(Xh=0\). Every such grazing trace is therefore a polynomial first integral of the actual wall's geodesic flow. If the grazing trace is independent of azimuth at one wall point, the top formula \(a_L=c_Le^{L\lambda}\) kills that coefficient everywhere; repeating at lower degree gives a constant trace on the entire unit tangent bundle. For arbitrary nonconstant grazing data the existence of an additional polynomial first integral on this specific metric requires its own test. The integral theorem concerns tangent momenta, whereas the power bounds above apply across the full material angular distribution. [Polynomial geodesic first integrals on tori](https://doi.org/10.3934/dcds.2011.29.81)
