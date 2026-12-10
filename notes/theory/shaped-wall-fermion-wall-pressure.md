# Electron occupation limits the reduction of wall incidence by cooling

| Field | Value |
|---|---|
| ID | N-290 |
| Kind | Wall-local variational bound on gross charged kinetic power |
| Addresses | G-2, G-8, Q-39 |
| Depends on | N-279 for the cold-edge pressure and the original Jüttner incidence; N-289 for a different interval-of-isotropy test |
| Dependency requirement | Positive semiclassical electron density with spin occupation at most \(2/h^3\) in physical momentum, a stationary wall with a specular particle trace, and the stated wall-frame kinetic stresses. The pressure-partition result additionally needs local charge neutrality and a bound on ion mass per unit charge number. |
| Status | The manuscript derives the sharp electron variational problem and the mass-density bound. Lean checks the occupation dual, radial quadratures, relativistic correction, pressure–power moment inequality and numerical implications. |
| Last updated | 10 December 2026 |

**Changing both edge temperature and density cannot reduce the original pressure-matched D/e wall to a 10 MW/m² gross-power cap in the stated semiclassical model.** At electron normal pressure \(240326.4951\) Pa, the sharp electron-only floor is between **8.7346 and 8.735 GW/m²**, allowing arbitrary anisotropic spectra. A different bound survives an arbitrary pressure split between species. A locally neutral D/T/e/fully stripped He mixture with total normal stress at least 430 kPa and total scalar kinetic stress at most 481 kPa must receive **over 100 MW/m²**. For D/e alone the latter floor is **over 123 MW/m²**. Each excludes both 10 MW/m² and 600 W/m² as gross incidence allowances. A perfectly specular surface can return the incident energy with zero net heat deposition. [N-279 reference state](shaped-wall-isobaric-causal-burn.md) · [Lean checks](../../PlasmaLean/Design/FermionWallPressure.lean)

## The wall measurements and the occupation model

Take the normal pointing from plasma into material; \(p_n>0\) denotes an incoming particle. Use SI kinetic momentum \(\boldsymbol p=\gamma m\boldsymbol v\), energy excluding rest \(K=(\gamma-1)mc^2\), and a positive density \(f_s(\boldsymbol p)\) relative to \(d^3p\), at one wall point in its rest frame. Specularity means equal densities for opposite normal momenta at fixed tangential momentum. Define

\[
 P_{nn,s}=\int p_nv_n f_s\,d^3p,\quad
 p_{\rm sc}=\tfrac13\sum_s\int\boldsymbol p\cdot\boldsymbol v\, f_s\,d^3p,\quad
 I_s=\int_{p_n>0}K v_n f_s\,d^3p .
\]

Thus the incident hemisphere accounts for exactly half \(P_{nn,s}\). The measured wall pressure in these results is the **particle** normal stress. Magnetic or electrostatic traction, a mechanical wall load supported by other constituents, and a comoving pressure that omits a wall-frame drift stress do not supply these inputs. The results are instantaneous, and require neither field-line transport nor time-persistent isotropy. N-289 instead uses a kinetic equation on an interval to relate a hot species to its wall spectrum. [N-289 conducting-wall transport](shaped-wall-charged-edge-incidence.md)

Use the unpolarized semiclassical electron occupancy model \(0\le f_e\le g=2/h^3\), accounting for two spin states per phase-space cell of volume \(h^3\) in \(d^3x\,d^3p\). The cap also suffices if the occupation is lower through spin polarization. No analogous bound is imposed on deuterons, which are bosons, or on any other ion. In particular, the measured N-279 cold Jüttner endpoint satisfies this continuum cap with room. Its maximum \(f_e(0)/g\) is below \(2.49\times10^{-9}\), using \(n_e=1.5\times10^{22}\,\mathrm m^{-3}\), \(k_BT=100\) eV and \(\int e^{-K/(k_BT)}d^3p\ge(2\pi m_e k_BT)^{3/2}\). Its actual incident power of 817–818 GW/m² is much larger than the lower bounds here. [Original incidence calculation](shaped-wall-isobaric-causal-burn.md) · [Fermionic semiclassical phase-space limits, Fournais, Lewin and Solovej](https://arxiv.org/abs/1510.01124) · [CODATA 2022 SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## The sharp lower power at a fixed electron normal pressure

Write \(P=P_{nn,e}\). For every \(0<u<c\), minimizing the linear functional \(I_e-uP/2\) fills the incident states where \(K<u p_n\) to their maximum occupation, leaving the remaining states empty. This follows directly by integrating the two signs of the integrand \((K-u p_n)v_n f_e\). Consequently

\[
 I_e\ \ge\ \tfrac12 uP-D(u),\qquad
 D(u)=g\int_{p_n>0}(up_n-K)_+v_n\,d^3p .
\]

The lower envelope at fixed \(P>0\) is exactly \(\sup_{0<u<c}\{uP/2-D(u)\}\). Indeed the reflected filled region obeys the wall condition and attains equality for its own \(P(u)=2D'(u)\). The sublevel regions grow strictly and continuously from the empty region as \(u\) increases. Their momentum capacity becomes unbounded as \(u\uparrow c\): the limiting region in \(z=p_n\) has tangential radius squared \(2m_ec z\), and for large \(z\) its incident longitudinal pressure integral diverges. Monotone convergence and continuity at each \(u<c\) therefore give a filled distribution for every \(P>0\). A smooth approximation can approach the infimum at the same required pressure. No thermodynamic equilibrium or Maxwellian hypothesis was used.

The relativistic integral has a useful exact reduction. At \(z=p_n>0\) put \(K_0(z)=\sqrt{m_e^2c^4+c^2z^2}-m_ec^2\). In tangential polar coordinates \(v_n\,d^2p_\perp=2\pi z\,dK\). Hence
\[
 D(u)=\pi g\int_0^\infty z\,[uz-K_0(z)]_+^2\,dz.
\]
Substitute \(\zeta=K_0/(cz)\), so \(z=2m_ec\zeta/(1-\zeta^2)\), and then \(\zeta=(u/c)s\). This gives
\[
 D(u)=16\pi g m_e^4u^6\int_0^1 s^3(1-s)^2
          \frac{1+(us/c)^2}{[1-(us/c)^2]^5}\,ds .
\]
The polynomial integrates to \(1/60\). The relativistic multiplier is between 1 and 1.000001 throughout the two tabulated trials, which have \(u/c<0.0003\). In the nonrelativistic limit the sublevel is a ball of radius \(m_eu\) centered at \(m_eu\,n\). The associated pressure and minimum power are
\[
 P=\frac{16\pi}{5}g m_e^4 u^5,\qquad I_{\min,\rm nr}=\frac5{12}Pu .
\]
This nonrelativistic minimum is an **upper** bound on the exact relativistic minimum, since the relativistic \(D(u)\) is larger for every common trial speed. The table uses the exact relativistic dual with an outward-rounded correction for the lower endpoints. Its upper endpoints use the preceding nonrelativistic formula.

| Electron normal stress \(P\) | Speed used in lower test | Sharp electron-only minimum, GW/m² |
|---:|---:|---:|
| 215,000 Pa | 85,307 m/s | \(7.6420<I_{\min}<7.643\) |
| 240,326.4951 Pa | 87,228 m/s | \(8.7346<I_{\min}<8.735\) |

For larger measured \(P\), the lower bound from the corresponding trial still applies. The second row follows in N-279 from equality of D/e partial pressures in its neutral common-temperature Jüttner preparation. It also applies whenever that electron normal stress is measured directly. An electron scalar trace of the same magnitude, with directions strongly tangential to the wall, is insufficient.

## Total stress suffices without prescribing the electron pressure share

Let \(n_e=\int f_e\,d^3p\). For a trial momentum \(b>0\), write \(y(p)=|\boldsymbol p|\,|\boldsymbol v|\) and \(y_b=b^2/(m_e\gamma_b)\), where \(\gamma_b=\sqrt{1+(b/(m_ec))^2}\). Since \(y(p)\) increases with momentum modulus, the occupation bound gives
\[
 n_e y_b \le 3p_{\rm sc}+g\int_{|\boldsymbol p|<b}(y_b-y(p))\,d^3p .
\]
Here \(3p_{\rm sc}\) can replace the electron trace because every charged species contributes nonnegatively. Inside the ball, \(y(p)\ge |\boldsymbol p|^2/(m_e\gamma_b)\). The radial integral \(\int_0^b r^2(b^2-r^2)\,dr=2b^5/15\) yields
\[
 n_e\le \frac{3m_e\gamma_b\,p_{\rm sc}}{b^2}+\frac{8\pi}{15}g b^3 .
\]
At \(b/m_e=165000\) m/s, \(\gamma_b<1.000001\). Using \(p_{\rm sc}\le481000\) Pa gives \(n_e<9.75\times10^{25}\,\mathrm m^{-3}\). This uses a finite scalar stress ceiling, including tangential particle stress; no measured temperature or prescribed electron pressure fraction appears. The limiting filled centered ball minimizes the electron scalar stress at fixed number, which explains the useful scale of \(b\).

For all species together use the positive inertial-mass measure \(d\mu=\gamma_s m_s f_s\,d^3p\) summed over species and set \(w=|v_n|\). Then
\[
 P_{nn}=\int w^2\,d\mu,\qquad
 \int w^3\,d\mu\le4I,\qquad I=\sum_s I_s .
\]
Indeed \(K=\gamma m|\boldsymbol v|^2\,\gamma/(\gamma+1)\ge\gamma m|\boldsymbol v|^2/2\). Specularity supplies the other factor of two on passing from \(\int K|v_n|f\) to \(I\). The total mass of the measure satisfies
\[
 M=\rho+U/c^2\le\rho+3p_{\rm sc}/c^2 ,
\]
using \(K\le\boldsymbol p\cdot\boldsymbol v\). For every trial speed \(a\ge0\), \((w-a)^2(2w+a)\ge0\) integrates to \(3aP_{nn}-a^3M\le8I\). Choosing \(a=\sqrt{P_{nn}/M}\) for \(M>0\) gives
\[
 \boxed{\displaystyle 16 I^2M\ge P_{nn}^3.}
\]
This moment estimate can be approached by slow, normally directed monoenergetic counterstreams with specified rest-mass density. The combined mixture bounds below use additional inequalities and need not be sharp.

At a locally neutral wall \(n_e=\sum_i Z_i n_i\), so \(\rho\le(m_e+\max_i m_i/Z_i)n_e\). For D, T and \(\mathrm{He}^{2+}\) the coefficient is below \(5.011\times10^{-27}\) kg (tritium gives the largest ion value); for D/e alone it is below \(3.345\times10^{-27}\) kg. The original helium ion has charge number two. The resulting \(M\) ceilings are 0.489 and 0.327 kg/m³, respectively. At \(P_{nn}\ge430000\) Pa, the linear trial speeds 940 and 1150 m/s give \(I>100\) and \(I>123\) MW/m², respectively. These conclusions are wall-local and apply also to uneven partial temperatures. A heavy weakly charged impurity requires its actual \(m_i/Z_i\). An electric sheath that breaks local neutrality requires an independent density or charge-imbalance bound. [CODATA 2022 particle masses](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## Counterexample and quantum scope

If the scalar-stress ceiling and the lower electron normal pressure are both removed, local neutrality plus a total normal stress alone allows arbitrarily small gross incidence. Choose equal D and e densities \(Nn_*\) with \(N\to\infty\). In fixed momentum units, occupy an electron region of normal half-width \(N^{-2}\) and tangential squared radius proportional to \(N^3\) at a fixed positive fraction of \(g\). The region is specular and its volume is proportional to \(N\). Since \(K|v_n|\le c^2|p_n|\), the electron incidence is \(O(N^{-1})\). Its normal stress also vanishes, while its tangential scalar stress becomes unbounded. Give the deuterons equal opposite normal beams of speed \(O(N^{-1/2})\), adjusted to carry the remaining prescribed normal stress. Their incidence is \(O(N^{-1/2})\). Narrow positive ordinary beam distributions give the same limit. At the original bounded scalar stress the arbitrarily large neutral density is precisely what the occupation estimate excludes.

In a magnetic field the continuum counting rule is a **semiclassical model**. A finite-\(\hbar\) gas in a uniform field has discrete Landau levels, spin splitting and guiding-center degeneracy; near a material surface its boundary states and kinetic normal stress must also be specified. At 5 T the electron cyclotron spacing is about \(0.000579\) eV, compared with \(0.0774\) eV for the density-test momentum above or 100 eV for the original electron temperature. This scale comparison is not an error bound for a quantum wall. General Wigner functions can have either sign, and a one-particle operator occupation bound does not identify its pointwise wall moments with the positive semiclassical integrals used here. An absorbing quantum boundary additionally needs a prescribed incident-flux observable. [Landau, *Diamagnetismus der Metalle*](https://doi.org/10.1007/BF01397213) · [Semiclassical fermionic phase-space measures](https://arxiv.org/abs/1510.01124) · [Prior quantum-launch model](shaped-wall-quantum-launch.md)

These lower bounds concern ongoing one-way kinetic energy reaching the material. To infer net deposition, multiply by an independently established energy-weighted deposition fraction on that same trace. To infer total wall wattage, integrate over the area on which the stress hypotheses hold. Neither a gross local cap nor a deposited-power cap can be replaced by an unrelated whole-device average.
