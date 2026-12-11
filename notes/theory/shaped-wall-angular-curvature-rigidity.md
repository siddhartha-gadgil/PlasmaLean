# Can angular diffusion preserve the pressure condition at a curved material?

| Field | Value |
| --- | --- |
| ID | N-448 |
| Kind | Finite-time spectral obstruction and kinetic moment bound at the specular wall |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 shaped harmonic guide, N-285 material readouts, N-290 spin-limited density and incidence, N-404 burn pressure, N-422 curvature identity, N-443 normal compatibility, N-444 Lorentz operator, N-447 corrected launch |
| Requires | A regular stationary specular material patch with nonzero mean curvature, zero electric field and a pressure-bearing D/e gas on the harmonic guide. The spectral test assumes even traces zonal about the normal and the stated evolution of their nonconstant angular modes. The final spatial supply test allows arbitrary even traces with specular reflection and the stated common collision clock. |
| Produces | Under a common positive optical clock, a freely diffusing curvature-compatible pressure trace is isotropic on every open operating interval. For shell clock spread strictly below 10/3, its normal stress equals its raw pressure. Either conclusion excludes the local 600 W/m² material cap. For arbitrary shell clocks the full pressure ramp requires at least 159190 Pa of surviving anisotropic supply under the spin-only material bound. |
| Status | Lean checks explicit Legendre integrals, all-mode coefficient nonvanishing from the recurrence, finite-spectrum rigidity, decay-band separation, resonance, inertia and heat bounds, the integrated source estimates and a native finite-pulse rejection with inadequate supply. The infinite spectral uniqueness, PDE reduction and kinetic interpretations are manuscript proofs. |
| Last updated | 11 December 2026 |

The grazing correction that preserves pressure at ignition has a finite-time obstruction. At a curved material, **unforced angular diffusion cannot preserve both this pressure compatibility and low incident power** on any open interval for the common-clock class. The conclusion also covers a range of unequal deflection frequencies. On the nominal D/e count range the resulting gross charged incidence exceeds **5.8 GW/m²** even though isotropy of the individual species was never required. A true shaped solution can supply changing angular moments through spatial transport, for which there is a separate measured lower bound below. [Curved material compatibility](shaped-wall-inflow-pressure-layer.md) · [Corrected ignition](shaped-wall-grazing-notch.md) · [Angular scattering and transport](shaped-wall-angular-diffusion-edge.md) · [Lean results](../../PlasmaLean/Design/AngularCurvatureRigidity.lean)

## The observable imposed by the real wall

At a fixed regular patch let \(N\) be its inward normal, \(u=\hat p\cdot N\), \(r=|p|\) and \(V_s(r)=|v_s|\). Write \(f_s(t,r,u)\) for a specular, azimuthally independent material trace. For the scalar pressure per unit \(u\) define
\[
 A(t,u)=\frac{2\pi}{3}\sum_s\int r^3V_s(r) f_s(t,r,u)\,dr,\qquad
 h=\int_{-1}^1 A\,du,\qquad P_{nn}=3\int_{-1}^1 u^2 A\,du .
\]
At a stationary material the time derivative of a classical specular trace is also specular. The reflected kinetic equation with a reflection-even collision term gives
\[
 \partial_N p=-\frac{\operatorname{tr}_{T}\nabla N}{2}\,J(A),\qquad
 J(F)=\int_{-1}^{1}(1-u^2)\frac{F'(u)}{u}\,du .
\]
Even \(C^2\) profiles give the removable value at zero. The curvature factor comes from the tangential rotation of the local normal. Magnetic acceleration is odd in tangential azimuth in this scalar moment. Tangential changes in the zonal amplitudes leave no contribution to this azimuthal average. Thus C4 on the curl-free guide requires \(J(A)=0\) at each point of nonzero mean curvature. In particular the weighted sum may vanish even when some momentum shells contribute opposite signs. The identity and its reflection regularity concern the gas side of the actual curved material. [Derivation with half-range normalization](shaped-wall-pressure-matched-edge.md) · [Required normal derivative](shaped-wall-inflow-pressure-layer.md)

The Lorentz angular collision generator on the full sphere is \((\nu/2)\Delta_{S^2}\), with zonal part \((\nu/2)\partial_u[(1-u^2)\partial_u]\). It preserves radius. Assume on the observed interval that the nonconstant even trace modes evolve by this generator with a common \(\nu=b(t)\ge0\). A species- or radius-dependent isotropic source is allowed. A scalar gain or loss multiplying all nonconstant amplitudes by the same nonzero function of time can be divided out of the curvature equation. Spatial streaming can enter this class if its measured nonconstant contribution has that form. A physical trace that is supplied with a time-dependent angular distribution from the gas can have additional nonconstant source terms. The Lorentz collision law by itself prescribes no boundary evolution in isolation. [Pitch scattering at fixed energy](shaped-wall-angular-diffusion-edge.md) · [Energy-conserving angular scattering](https://doi.org/10.1016/j.jcp.2021.110767)

## Every even nonconstant mode changes the curvature reading

Use the Legendre polynomials \(P_\ell\), normalized by \(P_\ell(1)=1\). Their angular decay rates in optical time \(\tau=\int b\,dt\) are \(\lambda_\ell=\ell(\ell+1)/2\). The first two even nonconstant modes have full-range readings \(J(P_2)=4,\ J(P_4)=-16/3\). For every \(k\ge1\), put \(I_k=\int_0^1P_{2k-1}(u)/u\,du\). The identity \((1-u^2)P_n'=n(P_{n-1}-uP_n)\) and \(\int_0^1P_{2k}=0\) give \(J(P_{2k})=4k I_k\). The three-term recurrence gives \(I_1=1\) and \((2k+1)I_{k+1}=-2kI_k\). Hence
\[
 J(P_{2k})=4k(-1)^{k-1}\frac{(2k-2)!!}{(2k-1)!!}\ne0 .
\]
This normalization includes both hemispheres. The value for the half-range convention of N-422 is half as large. [Legendre recurrence and derivatives, NIST DLMF §14.10](https://dlmf.nist.gov/14.10) · [Orthogonality, NIST DLMF §18.3](https://dlmf.nist.gov/18.3)

Choose a reference time in or at the beginning of an interval of this evolution. Write \(a_{2k}\) for the Legendre coefficients of its aggregate pressure. For positive elapsed optical time the curvature equation after division by the common nonzero amplitude factor becomes
\[
 \sum_{k\ge1} J(P_{2k})\,a_{2k}\,x^{k(2k+1)}=0,\qquad x=e^{-\tau}.
\]
Finite initial angular pressure as a measure suffices for polynomial growth of the Legendre coefficients since \(\|P_\ell\|_\infty\le1\). The displayed series and its differentiated heat expansions converge on compact subsets of \(|x|<1\), with any fixed polynomial factors in the index absorbed by the heat decay. If \(\tau\) varies over any open interval of values during the observation, the identity theorem forces every coefficient to vanish. The exponents are distinct, so \(a_{2k}=0\) for all \(k\ge1\). Regularity gives pressure-angle isotropy and \(P_{nn}=h\) on the tested portion. Shellwise isotropy follows only if the compatibility measurement is itself shellwise. This use of real analytic continuation of a power series requires no data after shutdown. A finite set of initial harmonics already reduces to a polynomial with infinitely many roots. A zero optical clock over the whole test would allow a stationary anisotropic correction. [Finite spectral theorem](../../PlasmaLean/Design/AngularCurvatureRigidity.lean)

### Unequal relaxation frequencies and the first resonance

Suppose \(\nu_s(t,r)=b(t)\beta_s(r)\), with \(0<\beta_{\min}\le\beta_s(r)\le\beta_{\max}\) on all shells supporting nonconstant pressure modes. The same common scalar amplitude convention applies. Push the signed \(\ell\)-th pressure mode measure in \(s,r\), multiplied by \(J(P_\ell)\), onto the frequency \(\lambda=\lambda_\ell\beta_s(r)\). The curvature equation is the Laplace transform of the sum of these signed measures. For every positive \(\tau_0\), multiplying by \(e^{-\tau_0\lambda}\) makes the total variation finite, by the modal bound and \(\beta_{\min}>0\). The Laplace transform is analytic in \(\Re\tau>0\) and vanishes identically there when it vanishes on an open interval. For completeness, push this weighted finite signed measure onto \([0,1]\) by \(z=e^{-\lambda}\). Every power moment, including the constant, vanishes by evaluating the transform at \(\tau_0+n\). Polynomial approximation on \([0,1]\) forces the measure to be zero. The inverse map on \((0,1]\) recovers zero total frequency measure.

If \(3\beta_{\max}<10\beta_{\min}\), the quadrupole frequencies \([3\beta_{\min},3\beta_{\max}]\) are disjoint from **all** degrees \(\ell\ge4\). Their signed measure vanishes separately. The aggregate quadrupole then vanishes at every observed time, including the time-dependent exponential weights. Since \(3u^2=1+2P_2(u)\), this alone yields \(P_{nn}=h\). Higher harmonics can overlap in frequency and need not vanish. This version allows a continuum of shell frequencies over a strict spread smaller than \(10/3\). Measured frequency profiles varying in spectral shape with time require a different test.

The threshold is an actual spectral resonance. Give two disjoint shells small angular perturbations \(4\epsilon P_2\) and \(3\epsilon P_4\) in pressure units. Set their clocks to \(10b/3\) and \(b\); both modes decay as \(e^{-10\tau}\). Their curvature readings cancel for every time, while the aggregate quadrupole remains nonzero. Smooth radial bumps realize these pressure contributions if the clocks are constant on their respective supports. Add sufficiently large isotropic baselines on both to maintain positivity. The example invalidates the spectral inference at equality. It supplies no low-heat working vessel.

## Physical price at a stationary specular material

Let \(M=\sum_s\int\gamma_s m_s f_s\,d^3p\) be total charged inertia per volume and \(Q\) the one-way gross charged kinetic power. With specularity \(Q=\tfrac12\sum_s\int K_s |v_n|f_s\). Since \(K_s\ge\gamma_s m_s v_n^2/2\), the N-290 moment inequality on the positive inertia measure gives, for every trial speed \(v\ge0\),
\[
 3vP_{nn}-v^3M\le8Q .
\]
It follows directly by integrating \((|v_n|-v)^2(2|v_n|+v)\ge0\). This bound works for even angular traces with arbitrary higher harmonics. [Kinetic moment proof](shaped-wall-fermion-wall-pressure.md)

Use the nominal \(480652\le h\le955137\) Pa and local neutrality of the D/e mixture. Rest mass plus kinetic energy gives \(M\le3.345\times10^{-27} n_e+3h/c^2\) in SI units since \(K_s\le p_{\rm mom}\cdot v_s\). If \(n_e\le6\times10^{22}\ {\rm m^{-3}}\), then \(M<0.000202\ {\rm kg/m^3}\). For \(P_{nn}=h\) the trial speed \(49000\ {\rm m/s}\) gives **\(Q>5.8\ {\rm GW/m^2}\)**. Conversely a measured cap of 600 W/m² implies \(P_{nn}<11\) Pa by the trial \(230\ {\rm m/s}\).

Without that count measurement the spin cap \(g=2/h_{\rm P}^3\) and \(p_e\le h\) still give \(n_e<1.55\times10^{26}\ {\rm m^{-3}}\). Apply the N-290 radial occupancy dual with trial radius \(m_e v_*\), \(v_*=165000\ {\rm m/s}\), for which \(\gamma_*<1.000001\). The upper bound is \(3\gamma_*h/(m_e v_*^2)+(8\pi/15)g(m_ev_*)^3\). Thus \(M<0.52\ {\rm kg/m^3}\). For \(P_{nn}=h\) the trial \(960\ {\rm m/s}\) gives **\(Q>115\ {\rm MW/m^2}\)**, while the 600 W/m² cap gives \(P_{nn}<145\) Pa by the trial \(17\ {\rm m/s}\). Neither thermometer is needed in this density-free estimate. These are local measurements. Applying a device area-average limit requires the corresponding area of qualifying trace or the integrated moment estimate for the area-averaged pressure, inertia and flux. In particular, a bound holding at a single point alone does not set the whole-wall mean. [Pulse pressure](shaped-wall-full-buffer-tracking.md) · [Density and flux derivation](shaped-wall-fermion-wall-pressure.md)

For a material-area mean the size of the qualifying patch is measurable. If the density-free assumptions cover an area fraction at least \(5.22\times10^{-6}\), the total mean already exceeds 600 W/m², since other patches have nonnegative heat. If the spectral and gas assumptions hold everywhere on the analytic N-220 material, curvature supplies the needed test almost everywhere. Its mean curvature is analytic on the connected closed surface and cannot vanish identically: at a maximum of squared distance from any fixed interior point, \(\Delta_{\partial\Omega}|x-o|^2=4+2(x-o)\cdot\Delta_{\partial\Omega}x\le0\), whereas an identically minimal surface would give 4. The zero set of a nonzero analytic function on a connected analytic surface has zero area. Thus the pointwise curved-wall obstruction passes directly to the actual whole-material mean in that class. [Geometry of the original wall](../reasoning/2026-12-09-shaped-wall/README.md) · [Mityagin, zero sets of real analytic functions](https://arxiv.org/abs/1512.07276)

## The supply required when spatial transport is retained

There is a direct test even when the angular frequencies change arbitrarily with species, radius **and time**, including zero frequency and the resonant examples above. It uses only the quadrupole. Let \(h_\xi,P_\xi\) be scalar pressure and normal stress in an infinitesimal shell, with \(\xi=(s,r)\) and \(D_\xi=h_\xi-P_\xi\). At a regular specular trace the azimuthally averaged collision contribution is \(-3\nu_\xi D_\xi\). Permit arbitrary isotropic gains and a nonnegative scalar loss \(\alpha_\xi\) in each shell. Define the actual remaining quadrupole source \(S_\xi\) by \(D_\xi'+(3\nu_\xi+\alpha_\xi)D_\xi=S_\xi\). Isotropic gains disappear. Electric or spatial forcing and any nonisotropic collisional gain must enter this equation. No zonal trace or geometric compatibility is needed here, only the shell moment balance and specularity for its heat application.

Put \(z_\xi(t,b)=\exp[-\int_t^b(3\nu_\xi+\alpha_\xi)]\le1\). Since \(P_\xi(a)\ge0\), the shellwise integrating factor and integration over all shells give
\[
 \int_a^b\!\!\int z_\xi(t,b)\,S_\xi(t)\,d\xi\,dt
 \ \ge\ h(b)-P_{nn}(b)-h(a)\mathop{\rm ess\,sup}_{\xi} z_\xi(a,b).
\]
Integrable shell moments and source, or the corresponding measured weak identity, suffice. The maximum need be taken only over initially occupied shells. With the 600 W/m² cap, **even zero exposure** thus requires at least \(159335-145=159190\) Pa of surviving signed anisotropic supply over the nominal ramp under the spin-only density bound. This excludes the entire unforced quadrupole class on the full pulse, irrespective of frequency spread. With measured density the requirement rises to 159324 Pa. In a nondecreasing pressure interval starting at \(h(a)\ge480652\) Pa, an exposure \(\int_a^b\nu_\xi\ge8\times10^{-6}\) on every occupied shell already forces \(P_{nn}>11\) Pa without supply, since \(e^{-0.000024}\le(1+0.000024)^{-1}\). At the specified uniform 19700/s clock the exposure accumulates in about 0.41 ns. This alternative is conditional on the actual angular collision rate. The curvature test adds a rejection on every open interval with positive optical variation even where the pressure rise and clock accumulation fall below these thresholds.

For the same gas define \(D=h-P_{nn}\) at the observation point. Freeze the Euclidean normal \(N\) when taking spatial derivatives. In a fuel-free, zero-electric-field gas with common Lorentz frequency \(b(t)\) at that point, multiplication of the kinetic equations by \(w_s(1-3u^2)\), \(w_s=rV_s/3\), gives
\[
 D'+3bD=S,\quad
 S=-\nabla_x\cdot\sum_s\int w_s(1-3u^2)v_s f_s\,d^3p
       +\text{other anisotropic source moments}.
\]
The magnetic pairing is proportional to \(u(\hat p\times B)\cdot N\) and vanishes on the specular trace. The isotropic part of any additional source makes zero contribution. This identity also applies to nonzonal specular traces when their gas-side moment balance is regular. A general shell-varying Lorentz clock retains its weights inside the integral. Differentiating with the moving spatial normal of a parallel surface adds geometry terms. An independent measurement of the frozen-normal divergence avoids that convention change.

Integrate from 0 to 1.5 s. The nominal pressure rises by more than 159335 Pa; for example \(h(0)=480652.9902\) Pa and the N-404 terminal lower bound is \((2/3)n_0 e_{\rm keV}(90+19.35\cdot1.5+0.4\cdot1.5^2)\). With the measured count ceiling, \(0\le P_{nn}<11\) Pa under the peak heat cap, hence
\[
 \int_0^{1.5}S(t)\,dt\ \ge\ 159335-11+
 3(480652-11)\int_0^{1.5}b(t)\,dt\quad{\rm Pa}.
\]
At one inverse second throughout, the required anisotropic source exceeds **2.32 MPa** in this integrated pressure-moment measurement. Under the spin-only density bound replace both appearances of 11 by 145. For a spatially uniform clock one can also use material-area means: the trial-speed inequalities are linear in pressure, inertia and power, and integrating them gives the same bounds for the mean normal stress from the mean heat cap and the corresponding mean inertia ceiling. A spatially varying clock requires the actual mean of \(bD\). The calculation charges the spatial source of directional pressure even if the gas has already found a way to replenish total scalar pressure. A candidate with ongoing spatial supply or non-Lorentz collisions can be tested using its actual source in this equation. [Independent scalar pressure supply](shaped-wall-spatial-electron-shielding.md) · [Angular energy-flux measurement](shaped-wall-angular-diffusion-edge.md)
