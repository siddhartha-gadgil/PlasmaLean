# Exact scalar force balance between hot and cold relativistic thermal spectra

| Field | Value |
|---|---|
| ID | N-343 |
| Kind | Positive stationary Vlasov–Maxwell construction and a distinction between scalar and isotropic stress |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-323 thermal momentum integrals, N-328 hot and cold loadings, N-330 magnetic endpoints, N-332 planar canonical momenta, N-336 trace-pressure discrepancy, N-337 ideal slab potential energy |
| Dependency requirement | A planar slab, collinear tangential asymptotic fields, collisionless relativistic D/T/e species, no reactions, and elastic specular walls on finite truncations |
| Produces | An ordinary volume current with exact material-frame trace pressure in static scalar force balance, genuine neutral Jüttner hot and cold endpoints, and arbitrarily small uniform transverse stress anisotropy at increasing layer width |
| Status | Manuscript phase-space construction, species neutralization and Maxwell quadrature. Lean checks the logistic derivatives, positivity sign, the exact Gaussian correction integrals, integration-by-parts transfer, translation identity and stress cancellation. |
| Last updated | 11 December 2026 |

A collisionless plasma with the actual D, T and electron masses can connect the N-328 hot and cold spectra while satisfying **static scalar force balance at the measured pressure throughout the layer**. The field rises from 5 T to the N-330 exterior *strength*. Its direction stays fixed. A bounded correction in momentum parallel to the magnetic field shifts one tangential pressure component by precisely the amount required to cancel the excess in the other. This produces a smooth anisotropic equilibrium with \(p_{\rm tr}=P_{xx}\) at every position. Its anisotropy can be made uniformly as small as desired by widening the layer. The N-330 endpoints have a nonzero relative angle, so this collinear solution does not realize that pair. [Required endpoint directions](shaped-wall-uniform-tilted-collar.md) · [Why the previous planar profile fails the scalar test](shaped-wall-thermal-scalar-stress.md)

## Momentum invariants and a positive correction

Use the material frame, a planar normal \(x\), tangential coordinates \(y,z\), scalar potential zero, vector potential \(A(x)e_y\), and \(B=A'(x)e_z\). For species \(s\) write \(q_s=\pm e\), \(\mathcal E_s=(m_s^2c^4+c^2|p|^2)^{1/2}\), \(D_s=\mathcal E_s/c^2\), \(v=p/D_s\). Along a Lorentz characteristic, \(|p|^2\), \(k=A+p_y/q_s\) and \(p_z\) are constants. They remain unchanged on reflection at a plane \(x=\mathrm{const}\). For any nonnegative distribution depending only on these invariants, the stationary Vlasov equation holds for every smooth \(A\). Use \(P_{ij,s}=\int p_i p_j f_s/D_s\,dp\) and \(p_{\rm tr}=\sum_s\operatorname{tr}P_s/3\). [Canonical-momentum pressure method](https://arxiv.org/abs/physics/0401145)

Let \(G_\sigma\) denote the normalized three-dimensional isotropic Gaussian of momentum variance \(\sigma^2\) per component. Introduce the bounded even function
\[
 L(z)=1-\sqrt2\,e^{-z^2/2}.
\]
For a standard one-dimensional normal \(Z\), \(E\,L(Z)=0\) and \(E[Z^2L(Z)]=1/2\). Multiplication of the standard density by \(e^{-z^2/2}\) yields \(1/\sqrt2\) times the normalized density with variance \(1/2\), proving both formulas. Also \(|L|\le1\).

Choose \(\ell_0>0,\ S\ge2\), with \(\ell_0\) in T m. For each Gaussian and species set
\[
 \ell_{\sigma s}=\ell_0+S\sigma/|q_s|,\qquad
 g(k)=(1+e^{k/\ell_{\sigma s}})^{-1},\qquad
 F_{\sigma s}(k,z)=g(k)-\frac{2\sigma^2}{q_s^2}g''(k)L(z).
\]
For \(\lambda=1/\ell_{\sigma s}\), \(g'=-\lambda g(1-g)\),
\(g''=\lambda^2g(1-g)(1-2g)\), and
\(g'''=-\lambda^3g(1-g)[1-6g(1-g)]\). Since \(0<g<1\), we have \(|g''|\le\lambda^2g\) and \(|g'''|\le\lambda^2(-g')\). The correction strength \(2\sigma^2\lambda^2|L|/q_s^2\le2/S^2\le1/2\). Hence \(F_{\sigma s}\ge g/2>0\) and \(\partial_k F_{\sigma s}\le g'/2<0\). Its limits as \(k\to-\infty,+\infty\) are 1 and 0. In particular \(0<F_{\sigma s}<1\) at every finite argument. The Gaussian component \(D_sG_\sigma(p)F_{\sigma s}(k,p_z/\sigma)\) is a positive stationary invariant distribution. The factor \(D_s\) is essential to the stress calculation at relativistic momentum.

## Exact cancellation in the physical pressure

For one Gaussian component write \(E_\sigma\) for expectation in \(p_y\sim N(0,\sigma^2)\) with \(k=A+p_y/q_s\). Both \(P_{xx}\) and \(P_{yy}\) lose the term proportional to \(L\) when integrating over \(p_z\). Reflection symmetries kill all off-diagonal stresses. The actual \(z\)-pressure differs because it weights that same function by \(p_z^2\). Gaussian integration by parts twice in \(p_y\) gives
\[
\begin{aligned}
 P_{xx}&=\sigma^2 E_\sigma g(k),\\
 P_{yy}-P_{xx}
   &=E_\sigma[(p_y^2-\sigma^2)g(k)]
     =(\sigma^4/q_s^2)E_\sigma g''(k),\\
 P_{zz}-P_{xx}
   &=-(2\sigma^2/q_s^2)(\sigma^2/2) E_\sigma g''(k).
\end{aligned}
\]
The derivative transfer follows by differentiating the one-dimensional Gaussian density twice and using its decay to remove both boundary terms. All three formulas are laboratory-frame kinetic momentum fluxes. They show \(p_{\rm tr}=P_{xx}\) for this component. The current likewise follows by integrating once:
\[
j_y=q_s E_\sigma[p_y g(k)]=\sigma^2 E_\sigma g'(k)=\partial_A P_{xx}<0.
\]
Both other current components vanish. The same identities hold after positive integration over \(\sigma\) or translation of the entire distribution in its canonical argument. No relation between actual number density and normal pressure at a finite \(A\) was used.

Since \(|g''|\le1/(4\ell_{\sigma s}^2)\), each diagonal excess has magnitude at most \(\sigma^2/(4S^2)\). Here \(\sigma^2\) is this component's asymptotic \(P_{xx}\) at the hot end. Gaussian mixing, canonical translation and species summation below therefore give the uniform total bound
\[
 \left\|P-p_{\rm tr} I\right\|_{\mathrm{op}}\le p_h/(4S^2).
\]
For example \(S=35\) gives less than \(99\) Pa at the nominal pressure jump. Increasing \(S\) increases the physical length scale of the front. It leaves its asymptotic pressure and magnetic strengths fixed. For every finite \(S\) the pressure defects need not vanish separately.

## Recover the exact massive thermal spectra

Choose the normalized hot Jüttner law \(M_{h,s}(p)=c_s^0 e^{-\beta_h(\mathcal E_s-m_sc^2)}\), where \(c_s^0\) fixes its physical density \(n_s^h\). There is a positive measure \(\lambda_s\) on Gaussian variances such that, pointwise in \(p\),
\[
 M_{h,s}(p)/D_s(p)=\int_0^\infty G_\sigma(p)\,d\lambda_s(\sigma).
\]
Indeed \(M_{h,s}/D_s\) is a positive constant times \(e^{-\beta_h\sqrt a}/\sqrt a\) with \(a=m_s^2c^4+c^2|p|^2\). For \(a,b>0\),
\[
\int_0^\infty u^{-1/2}e^{-au-b/u}\,du
=\sqrt{\pi/a}\,e^{-2\sqrt{ab}}.
\]
Put \(u=s^2\) and \(z=\sqrt a\,s-\sqrt b/s\). This maps \(s>0\) increasingly onto \(\mathbb R\), with \(2\,ds/dz=[1+z/\sqrt{z^2+4\sqrt{ab}}]/\sqrt a\). The odd integrand integrates to zero after multiplication by \(e^{-z^2}\). Now take \(b=\beta_h^2/4\), \(\sigma^2=1/(2uc^2)\), and absorb the Gaussian normalization into the positive weight. In these variables the weight is proportional to
\(u^{-1/2}(2\pi\sigma^2)^{3/2}\exp[-u m_s^2 c^4-\beta_h^2/(4u)]du\).
The two exponential factors control every positive and negative power of \(\sigma\). This gives dominated differentiation at every finite order in \(A,p\), together with convergence of all polynomial moments. In particular the construction retains the full relativistic thermal tails.

Replace every \(D_sG_\sigma\) in the hot mixture by \(D_sG_\sigma F_{\sigma s}\). Denote the resulting species distribution by \(f_s^0(A,p)\). For all \(p\), \(0<f_s^0<M_{h,s}\), and its limits in weighted moments are \(M_{h,s}\) and zero. The scalar trace and current identities already hold for each species. The density responses of different masses can still differ. Correct this by translating *whole equilibria*, as follows.

Let \(c_s(A)=(n_s^h)^{-1}\int f_s^0(A,p)\,dp\). Its derivative is strictly negative, and its limits are 1 and 0. Thus \(K_s(du)=-c_s'(u)\,du\) is a positive probability law and \(c_s(A)=\Pr(U_s>A)\) for \(U_s\sim K_s\). Independently sample one \(U_j\) per species. Define the actual hot distribution by
\[
 f_{h,s}(A,p)=\mathbb E_{j\ne s}\!\left[f_s^0\left(A-\sum_{j\ne s}U_j,p\right)\right].
\]
For each fixed translation the distribution still depends on precisely the three particle invariants. Positivity, stationarity, all componentwise pressure identities, the derivative for \(j_y\), and domination by \(M_{h,s}\) survive the average. The physical hot density of every species is now **exactly** \(n_s^h \Pr(U_D+U_T+U_e>A)\). The scalars \(U_j\) only smooth the canonical cutoff. The true plasma contains ordinary individual particles and its Maxwell charge is computed from their actual distributions. Since the chosen endpoint stocks satisfy \(n_D^h+n_T^h=n_e^h\), net hot charge vanishes at every \(A\). Add the actual neutral spatially uniform cold Jüttner laws \(M_{c,s}\) of N-328. They supply \(p_c\) with zero current. [Thermal stock and gross incidence](shaped-wall-pedestal-edge-temperature.md)

## One common stationary field

Write \(P(A)\) for the total measured \(P_{xx}=p_{\rm tr}\) after neutralization. It decreases smoothly from \(p_c+p_h\) to \(p_c\) and \(P'(A)=j_y(A)<0\). The stationary charge equation holds with \(E=0\). Ampère's normal-coordinate equation is \(A''=-\mu_0j_y\). For any imposed incoming strength \(b_->0\), solve it on the whole line by quadrature,
\[
 A'(x)=\sqrt{b_-^2+2\mu_0[p_h+p_c-P(A(x))]},\qquad A(0)=0.
\]
The right side lies between \(b_-\) and \(b_+=\sqrt{b_-^2+2\mu_0p_h}\). Its reciprocal has positive lower and upper bounds and integrating it from zero to \(A\) gives a smooth strictly increasing bijection onto \(\mathbb R\). Consequently \(B\) reaches the two prescribed asymptotic strengths, \(j_y<0\) at every finite \(x\), and \(P+|B|^2/(2\mu_0)\) is exactly constant. In particular \(\nabla p_{\rm tr}=j\times B\) on the very same Maxwell solution. Its kinetic tensor also satisfies the static momentum equation.

For the N-328 parameters take \(n_s^0=(5\times10^{19},5\times10^{19},10^{20})\ {\rm m}^{-3}\) in D,T,e order, \(\eta=10^{-10}\), \(\Theta_c=0.001\) keV, \(\Theta_h=15+(15-0.0005)\eta\) keV, \(n_s^h=15n_s^0/\Theta_h,\ n_{c,s}=\eta n_s^h\). At the hot endpoint the measured species pressure temperature is \((\Theta_h+\eta\Theta_c)/(1+\eta)>15\) keV and the density is \((1+\eta)n_s^h>n_s^0\). This uses the Jüttner equilibrium identity \(\int p_x v_x M_s=n_s\Theta_s\), obtained directly by integration by parts in \(p_x\). The pressure jump is \(p_h=480652.9902\) Pa. Starting with \(b_-=5\) T gives \(b_+<5.12\) T and matches the ideal total strength jump of N-330. A tangent rotation can choose the common direction. The stable N-330 pair also has a nonzero change of direction, which this construction cannot fit. [Stable magnetic traces](shaped-wall-reflected-thermal-pedestal.md)

At finite cuts, weighted-moment convergence supplies both inner density and temperature floors on an entire sufficiently far hot half-slab. On the cold side each pressure temperature tends to 0.001 keV. Gross one-way kinetic incidence \(\sum_s\int_{v_x>0} v_x K_s f_s\,dp\) tends to the N-328 cold value below 0.0012 W/m². Indeed the bound by the physical Jüttner laws controls the unbounded energy observable. Choose one outer cut where all temperatures are below 0.020 keV and incidence is below 1 W/m². Both ends of the finite slab are compatible with elastic specular reflection. With the insulated zero-source material law of N-328, the static wall can stay at 300 K. These finite cuts sample the asymptotes with strict tolerances; the exact field-strength formulas concern the limits at infinity.

With fixed rigid end planes, periodic tangential directions, and adiabatic scalar-fluid perturbations of index \(\gamma>1\), N-337's ideal potential-energy minimum also applies to this finite slab. Its proof uses tangency of \(B(x)\), positivity of \(P\), constant total pressure, unit total-volume change and periodic integration of tangential derivatives. The screened kinetic distribution defines a distinct dynamical stability problem. No fusion source or electrical output is present in this equilibrium. The original tilted shaped-wall candidate and its reacting history have separate field and force-balance tests. [Ideal-fluid energy theorem](shaped-wall-affine-thermal-current.md) · [Curved thermal pulse](shaped-wall-evolving-thermal-pedestal.md) · [Lean calculations](../../PlasmaLean/Design/TraceThermalEquilibrium.lean)
