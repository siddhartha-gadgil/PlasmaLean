# A minimum burn time for the narrow D–T shells

Reaching 3% burn takes **more than 9.12 s** for the maintained-temperature preparation and **more than 8.48 s** anywhere in the larger narrow-shell family, at initial D and T densities of \(5\times10^{19}\ {\rm m^{-3}}\) each. These are lower bounds for the smooth microscopic Bosch–Hale cutoff model. They apply while reaction loss preserves the two isotropic speed supports. Allowing a uniform 5% increase of the microscopic cross section over the adopted upper model gives respective lower bounds of **8.68 s** and **8.07 s**. The 5% is an explicit sensitivity test.

For the shaped-wall proof's separation \(L>5cT\), any horizon \(T\) long enough to deliver that burn consequently prevents intact neutrons from delivering the credited 11.4 MeV of expected heat per deep birth. This conclusion survives the 5% rate allowance and arbitrary normalized CM emission angles. It also holds if the horizon is set at the actual first passage rather than 16 s. [Three-percent burn and speed supports](reacting-core-pulse.md) · [N-245 distance and collection hypotheses](../../theory/shaped-wall-neutron-decay.md)

## The microscopic upper bound

Let \(v,w\) be D and T lab speeds, let \(z\) be the cosine of their relative direction, and let \(g=|\boldsymbol v-\boldsymbol w|\). For independent isotropic distributions, \(z\) is uniform on \([-1,1]\). Since \(g^2=v^2+w^2-2vwz\), and the Møller relative flux \(v_{\rm M}=\sqrt{g^2-|\boldsymbol v\times\boldsymbol w|^2/c^2}\) is at most \(g\),
\[
\frac12\int_{-1}^1 v_{\rm M}\sigma(E_{\rm cm})\,dz
\le \frac{1}{2v_0w_0}\int_0^{v_1+w_1} g^2\,\widehat\sigma(g)\,dg .
\]
Here \(v_0,w_0\) and \(v_1,w_1\) are lower and upper speed limits, and \(\widehat\sigma\) majorizes the microscopic cross section for each admissible pair with the given \(g\). Extending the physical integration interval at its two ends preserves the upper bound.

The energy in the fit is the **CM kinetic energy** \(E_{\rm cm}=\sqrt{s}-(m_D+m_T)c^2\), with \(\sqrt{s}\) in energy units. To bound it, set \(U=1210000/c\), \(\boldsymbol u=\boldsymbol v/c\), \(\boldsymbol w'=\boldsymbol w/c\) and \(\mu=m_Dm_T/(m_D+m_T)\). The identity
\[
2(\gamma_{\rm rel}-1)=\gamma_D\gamma_T
\left\{g^2/c^2+
 [\sqrt{1-|\boldsymbol u|^2}-\sqrt{1-|\boldsymbol w'|^2}]^2\right\}
\]
and the Lipschitz constant \(U/\sqrt{1-U^2}\) on this velocity ball imply
\[
E_{\rm cm}\le\mu c^2(\gamma_{\rm rel}-1)
\le \frac{\mu g^2}{2(1-U^2)^2}
< 1.0001\,\frac{(2.005\times10^{-27}\ {\rm kg})g^2}{2}
\]
for \(g>0\). At \(g=0\) both sides vanish. The first inequality follows by rationalizing the invariant square root, and the mass input uses the previously declared CODATA intervals. The upper endpoint is below 31 keV in both boxes. [Relative-energy derivation](broad-thermal-burn.md) · [CODATA nuclear masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

Use the Bosch–Hale **microscopic** D–T fit in millibarns, \(\sigma_{\rm BH}(E)=S(E)e^{-34.3827/\sqrt E}/E\), \(E\) in keV. Declare the channel \(\sigma=\chi\sigma_{\rm BH}\), \(0\le\chi\le1\), where the smooth cutoff is supported in \(5<E<35\) keV and equals one on all of \([10,31]\) keV. For example multiply a smooth step rising from zero to one between 6 and 10 keV by a smooth step falling from one to zero between 31 and 34 keV. This single law agrees with the microscopic fit over every one of the four lower-bound windows. The fit's tabulated domain is \(0.5\)–\(550\) keV. A cutoff that vanishes below 0.5 keV suffices here. The checker evaluates a positive upper envelope down to \(g=0\) to simplify the integral, which also bounds a zero physical channel there. Applying the bound to an uncut measured cross section requires an upper law on the entire occupied interval, including the low end. The four empirical **lower** cross-section floors alone allow arbitrarily large rates. [Bosch and Hale, *Nuclear Fusion* 32 (1992)](https://doi.org/10.1088/0029-5515/32/4/I07) · [Bosch, cross-section parameters and validity range, Table 3](https://pure.mpg.de/rest/items/item_2131598/component/file_2131597/content#page=33)

To bound \(S\) on \((0,E_h]\), split it as
\[
\frac{69270}{Q(E)}
+\frac{745400000+2050000E+52002E^2}{D(E)},\qquad
D(E)=Q(E)/E=1/E+63.8-0.995E+0.00006981E^2+0.0001728E^3.
\]
On \((0,31]\), \(Q\ge1\), both numerator coefficients above the constant are positive, and \(D>0\) is decreasing because \(2(0.00006981)31+3(0.0001728)31^2<0.995\). Bound the first term by 69270 and evaluate the entire remaining quotient at \(E_h\). The factor \(e^{-34.3827/\sqrt E}/E\) is increasing on the same range. Use 1024 equal \(g\)-intervals. On each one, calculate this cross-section ceiling from its upper \(g\) endpoint and integrate \(g^2\) exactly. For the denominator exponential, a rational lower endpoint of the argument and the nonnegative Taylor terms through degree 55 suffice. Rounding each resulting cross section upward yields the following exact rational comparisons. The script uses integer square roots and no floating-point branches in its certificates. [Reproducible rational checker](computations/narrow_burn_clock.py)

| Fuel preparation | D and T speed bounds, \(10^6\ {\rm m/s}\) | Uniform angular rate upper bound, \({\rm m^3/s}\) | Lower time to 3% | Lower time with rates 5% higher |
|---|---|---:|---:|---:|
| Maintained-temperature shells | 1.202–1.204 and 0.983–0.984 | \(6.780\times10^{-23}\) | 9.12 s | 8.68 s |
| Entire narrow-shell family | 1.19–1.21 and 0.97–0.99 | \(7.292\times10^{-23}\) | 8.48 s | 8.07 s |

The homogeneous time-dependent distributions remain isotropic. Every surviving pair of radial speeds satisfies the same angular upper bound \(K\); integrating against their instantaneous radial number measures gives \(R(t)\le K n(t)^2\). With equal fuel densities, \(n'=-R\) and \(n(0)=n_0\), one has \((1/n)'\le K\). Hence the first time \(n(t)=0.97n_0\) obeys \(t\ge3/(97 n_0K)\). The charged reaction source conserves positivity at every finite time needed for this reciprocal identity. Neither thermal replenishment nor a fixed rate over time is assumed. The earlier lower-rate result independently ensures that this first passage occurs before 16 s for that same cutoff fit. Thus the maintained-temperature first-passage time is strictly between 9.12 and 16 s.

## Neutron energy and flight on the actual shells

The same checker bounds the direct two-body neutron momentum. Use \(c=1\), rest energies in MeV and \(W=\sqrt{s}\). The elementary CM expression
\[
p_*^2=\frac{[W^2-(m_\alpha+m_n)^2][W^2-(m_\alpha-m_n)^2]}{4W^2}
\]
with \(m_D+m_T\le W<m_D+m_T+0.031\) gives \(p_*<163.112\) MeV and neutron CM energy \(E_n^*<953.62\) MeV. The incoming lab energy-weighted velocity bounds imply \(\beta_{\rm CM}<0.003597\) throughout the wider box. A neutron emitted parallel to the boost maximizes its lab energy and momentum magnitude. Thus \(p_{n,{\rm lab}}\le\gamma_{\rm CM}(p_*+\beta_{\rm CM}E_n^*)<166.544\) MeV, and \(K_n<14.65\) MeV in **every** direction. With the declared lifetime allowance \(\tau_n\le900\) s and the neutron mass lower bound, \(\ell_n/c=\tau_np_{n,\rm lab}/m_n<160\) s. [CODATA nuclear masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48) · [PDG neutron mean life](https://pdg.lbl.gov/2025/AtomicNuclearProperties/neutron.html)

With the N-245 proof's \(L>5cT\), even perfect capture of every surviving neutron gives less than \(14.65\exp[-T/(32\ {\rm s})]\) MeV of expected intact kinetic energy per deep birth. Equating this to 11.4 MeV gives a design-horizon threshold \(32\log(14.65/11.4)\simeq 8.02646\ {\rm s}\). Every entry in the final two columns of the table exceeds this threshold. The strict comparison at 8.07 s is independently checked with the positive exponential series through degree five. If the CM emission has zero conditional dipole for every incoming pair, the previous 14.199 MeV **mean** birth-energy upper bound gives a threshold \(32\log(14.199/11.4)\simeq 7.02586\ {\rm s}\).

This rejects the specified 11.4 MeV intact-neutron heat credit with the same fivefold clearance rule for **any admissible design horizon long enough to reach the three-percent event gate**. It does not alone reject every positive neutron-only net cycle: for example, 14.65 MeV times the directionwise survival bound at 9.12 s is about 11.02 MeV, above 10 MeV. A stricter net rejection needs the actual cost ledger, edge-event budget and usually more geometric attenuation. Internal collectors, credit for decay daughters, a shorter-distance confinement construction, or collisions that change the occupied fuel speeds call for fresh bounds.
