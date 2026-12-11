# How accurately must the cold material's angular distribution be resolved?

| Field | Value |
| --- | --- |
| ID | N-450 |
| Kind | Positive polynomial approximation, kinetic moment inequalities and material curvature sensitivity |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-290 electron occupation and inertia, N-356 angular budget, N-367 positive polynomial degree, N-404 nominal pressure, N-443 material curvature, N-447 improved angular spectra, N-448 angular dynamics |
| Requires | A specular neutral D/e trace, the actual pressure, the specified effective inertia bound and gross one-way kinetic power for the degree tests. The susceptibility estimate uses an even twice differentiable pressure marginal and the regular zonal boundary compatibility at a curved point. |
| Produces | At nominal pressure and measured density no angular degree through 79,730,000 fits the heat-weighted polar marginal under the 600 W/m² cap. Degree one million has total variation error above 0.88. A quantitative angular smoothness test specifies how accurately a measurement of the centered curvature defect is decisive. |
| Status | Lean checks the moment and heat inequalities, degree decisions, total variation price and curvature error estimates. Angular reduction, measure identification and the integral split below are manuscript derivations. |
| Last updated | 11 December 2026 |

A high scalar pressure and low gross incident heat force structure in the material-frame **energy-transport** distribution, even when the angular dependence at each individual speed is unknown. At the tested neutral D/e density, a nonnegative angular polynomial of degree one million misses this normalized distribution by more than **0.88 in total variation**. The boundary force test uses a different weighting and is sensitive even to very small changes near grazing. These two facts set different requirements for a proposed trial function. [Earlier stress-weighted degree estimate](shaped-wall-angular-degree.md) · [Explicit curvature repair](shaped-wall-grazing-notch.md) · [Lean checks](../../PlasmaLean/Design/MaterialAngularResolution.lean)

## Which angular measurement the heat cap constrains

Let \(u=|\omega\cdot n|\in[0,1]\) in the material frame and let \(V=|v_s|\), \(K_s\) and \(\gamma_s m_s\) be speed, kinetic energy and relativistic mass. Fold both velocity signs and integrate over tangent azimuth, momentum magnitude and species, with positive weight \(K_s V f_s\,d^3p\). Write \(W\) for its total, and \(P\) for its normalized probability law on \(u\). Specularity identifies the measured one-way power exactly as \(Q=W\,\mathbb E_P[u]/2\). If the readout is a normalized wall-area or window average, use the same averaging measure before normalizing \(W\) and \(P\), in each material point's own normal frame. Spatially fluctuating spectra are allowed.

Use the inertial measure \(d\eta=\sum_s\gamma_s m_s f_s\,d^3p\) with the same area-time weights and total \(M\). The raw scalar pressure gives \(3p=\int V^2d\eta\). Relativistic kinematics gives \(K_s\ge\gamma_s m_s V^2/2\). Two applications of Cauchy–Schwarz, first to \(V^{1/2},V^{3/2}\) and then to \(1,V\), yield
\[
            (3p)^3\le M\left(\int V^3d\eta\right)^2\le 4 M W^2 .
\]
The nominal harmonic guide has \(480652\le p<955137\) Pa if it bears the tracked scalar pressure. At equal D/e counts \(n\le6\times10^{22}\ {\rm m^{-3}}\), the identity \(\gamma_s m_s=m_s+K_s/c^2\) and \(K_s\le 3w_s\) give \(M\le n(m_D+m_e)+3p/c^2<0.000202\ {\rm kg/m^3}\). Hence \(W>6.091\times10^{10}\ {\rm W/m^2}\). Under the looser bound \(M\le0.52\ {\rm kg/m^3}\) one still obtains \(W>1.2\times10^9\ {\rm W/m^2}\). The latter inertia constraint follows also from the neutral D/e occupation bound at this upper pressure, as detailed in N-448. \(W\) sums transport capacity in all directions. Only the \(u\)-weighted incoming half is gross wall power. [Relativistic material moments](shaped-wall-fermion-wall-pressure.md) · [Occupation and pressure bound](shaped-wall-angular-curvature-rigidity.md)

Let \(A\) be the folded angular density of a candidate for \(P\), normalized by \(\int_0^1 A=1\). A degree bound \(L\) on an unfolded spherical polynomial gives an even polynomial of degree at most \(L\) after azimuthal averaging and reflection. For any nonnegative even polynomial \(A\) of this degree the N-367 bound is
\[
 A(u)\le \frac{L+4}{\pi (1-u^2)} .
\]
There is also a direct sampling proof. The nonnegative trigonometric polynomial \(G(\theta)=\cos^2\theta\,A(\sin\theta)\) is \(\pi\)-periodic of degree at most \(m=\lfloor L/2\rfloor+1\) in \(2\theta\). On any shifted \(m+1\) equally spaced points of one period its mean equals the integral mean, since the geometric sums of all nonconstant Fourier modes vanish. Each sample is bounded by their sum. The integral mean is \((2/\pi)\int_0^1\sqrt{1-u^2}A(u)du\le2/\pi\). This proves the bound without choosing a complex spectral factor. The analysis places a degree bound on the aggregate \(K_s V\)-weighted marginal. Conditional distributions over speeds, azimuths and species may have different, even unbounded, degrees.

For a trial upper degree \(L_0\) set \(C=(L_0+4)/(3.1415926\cdot0.999999)\), a valid density cap on \(0\le u\le0.001\). Suppose the total variation distance between \(P\) and \(A\,du\) is \(\delta\), with \(q=1-\delta\). The measured tail is at least \(q-Cz\) at \(0\le z\le q/C\), provided \(1/C\le0.001\), as for all three trial upper degrees below. Its integral gives \(\mathbb E_P[u]\ge q^2/(2C)\). Thus
\[
                      W (1-\delta)^2\le 4 C Q .
\]

| Measured inertia or approximation | Necessary result at \(Q\le600\ {\rm W/m^2}\) |
| --- | --- |
| \(M\le0.000202\ {\rm kg/m^3}\), exact polynomial law | Every degree through **79,730,000** fails. |
| \(M\le0.52\ {\rm kg/m^3}\), exact polynomial law | Every degree through **1,570,000** fails. |
| \(M\le0.000202\ {\rm kg/m^3}\), degree at most one million | Total variation error **exceeds 0.88**. |

These are estimates on the velocity-angle distribution of particles reaching the material. They impose no degree requirement on the magnetic wall shape, on the radial energy dependence, or on a compact nonpolynomial representation such as a grazing belt. The transported slab comparison uses such narrow angular sets; its low degree in *time* for approximate data is compatible with this result. [Positive finite-time pressure transport](shaped-wall-ballistic-pressure-inflow.md) · [Physical power versus radial transport](../reasoning/2026-12-10-finite-thermal-transport/README.md)

## Resolving a curvature repair near grazing

Now let \(F(\mu)\), \(-1\le\mu\le1\), be the *scalar-pressure-weighted* zonal density at a fixed curved point, using the unfolded measure so \(\int_{-1}^1 F\,d\mu=p\). For smooth wall-homogeneous zonal data the N-443 classical reflection condition contains
\[
 {\cal J}(F)=\int_{-1}^1(1+\mu^{-2})[F(\mu)-F(0)]\,d\mu .
\]
In that setting the normal pressure gradient is \(-(\operatorname{tr}_t\nabla N){\cal J}(F)/2\). Correcting the large initial defect requires \({\cal J}(F+D)=0\) for an angular perturbation \(D\). Suppose \(D\) is even and twice differentiable and \(\|D\|_\infty\le\epsilon,\ \|D''\|_\infty\le K\). Since \(D'(0)=0\), the difference \(|D(u)-D(0)|\) is bounded by both \(2\epsilon\) and \(Ku^2/2\). For any \(0<b\le1\), the regular half integral is at most \(2\epsilon\), the singular integral on \([0,b]\) is at most \(Kb/2\), and its remainder is at most \(2\epsilon(1/b-1)\). Doubling gives
\[
                 |{\cal J}(D)| \le Kb+4\epsilon/b,\qquad
                 |{\cal J}(D)|^2\le16\epsilon K .
\]
For the second bound choose \(b=2\sqrt{\epsilon/K}\) when this is at most one. Otherwise Taylor's bound alone gives \(|{\cal J}(D)|\le4K/3\le4\sqrt{\epsilon K}\). The zero cases follow directly.

The centered analytic N-443 launch has \(|{\cal J}(F)|>2\times10^{33}\) Pa. A repair with measured uniform error \(\epsilon\) must therefore have \(\epsilon K>2.5\times10^{65}\ {\rm Pa^2}\). Both quantities here use the **angular density** per dimensionless unit of normal cosine, including the actual pressure weights. A uniform error bound on total pressure or gross heat alone cannot be substituted. The small smooth N-447 notch increases the second angular derivative as its width shrinks and so is consistent with this estimate. It can remove the initial curvature response even when count, scalar pressure and heat are close to the original measurements. The later angular evolution is a separate test. [Centered launch obstruction](shaped-wall-inflow-pressure-layer.md) · [Notched material profile](shaped-wall-grazing-notch.md) · [Time-dependent scattering test](shaped-wall-angular-curvature-rigidity.md)
