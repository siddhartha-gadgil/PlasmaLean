# How many cold electrons can the wall accommodate?

| Field | Value |
|---|---|
| ID | N-392 |
| Kind | Sharp velocity-space rearrangement, finite-pulse exclusion and constructive counterexample |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 tangent vacuum guide, N-285 operating readouts, N-290 semiclassical occupation, N-297 core energy defect, N-350 original cold population, N-386 late core pressure |
| Requires | Positive physical wall-frame trace, electron spin occupation ceiling, common averaging measure for particle counts, pressure and gross incident power. The numerical pressure exclusion uses D/T/e thermometry, charge balance and the late pressure of the protected reacting core on the filled harmonic field. |
| Produces | A count price independent of scattering and wall density, an ash or electron gyrophase requirement late in the pulse, and a family of smooth finite distributions meeting the wall readouts at more than twice the launch pressure. |
| Status | The phase-volume calculation, physical trace identification and positive distribution construction are manuscript arguments. Lean checks the sharp layer-cake bound, relativistic cutoff, SI lower estimate and the operating margins. |
| Last updated | 11 December 2026 |

At a late operating time the original protected core exceeds 636,000 Pa. Can one compress the cold outer gas enough to carry that pressure? In a locally neutral wall trace consisting of electrons, D, T and fully stripped helium, a gyrotropic electron population requires more than **79,900 Pa of helium pressure** at the wall. If helium supplies at most 10,000 Pa, **more than 11% of the electrons by count must lie outside every gyrotropic subpopulation**. The helium, D and T may have arbitrary angular laws in both conclusions. A different electron preparation really can evade the count bound. A smooth positive trace with higher density realizes every prescribed total scalar pressure from 480,653 to 1,400,000 Pa below the same temperature and gross-incidence ceilings. These are tests at a readout of the same pulse. Realizing those snapshots along a reacting orbit is still a separate requirement. [Late pressure and thermometry](shaped-wall-synchronized-buffer.md) · [Material trace and spin occupation model](shaped-wall-fermion-wall-pressure.md)

## The sharp density price of a gyrotropic component

At a regular wall point take the local magnetic unit vector \(b\) tangent to the material normal \(n\). Use SI kinetic momentum radius \(r\), pitch angle \(\theta\) relative to \(b\), and gyrophase \(\phi\). A *gyrotropic subpopulation* is a nonnegative density \(F(r,\theta)\le f_e(r,\theta,\phi)\), independent of \(\phi\). The spin ceiling \(g=2/h^3\) applies to \(f_e\) and hence to \(F\). The integral is a count of electrons in actual particle coordinates at the material. An averaged guiding-centre distribution requires a separate comparison to that trace. Weak wall traces suffice when the measured pressure includes their raw moments. [Hazeltine on the gyroangle reduction](https://library.psfc.mit.edu/catalog/reports/2000/08ja/08ja017/08ja017_full.pdf) · [Brizard on the guiding-centre collision operator](https://arxiv.org/abs/physics/0405052)

For nonrelativistic kinematics the one-way gross energy incidence of \(F\) is the integral against \(F\,d^3p\) of the cost
\[
 C(r,\theta)=\frac{r^3\sin\theta}{2\pi m_e^2}.
\]
Indeed the gyrophase mean of the positive part of \(\cos\phi\) is \(1/\pi\). Its sublevel set has phase volume linear in the trial cost \(u\):
\[
 |\{C<u\}|=\frac{2\pi}{3}\int_0^\pi
       \frac{2\pi m_e^2 u}{\sin\theta}\sin\theta\,d\theta
       =\frac43\pi^3m_e^2u .
\]
The two exactly parallel directions have zero volume. Write \(A=(4/3)\pi^3m_e^2 g\). A component of count \(k\) has at least \(k-Au\) particles at cost greater than \(u\). Integrating from zero through \(k/A\) gives the sharp one-way bound \(k^2/(2A)\). Filling the entire sublevel \(C<k/A\) at the cap attains equality in the nonrelativistic phase-volume problem. The extremizer has finite second moment since its angular integral near either pole is bounded by a constant times \(\int_0^\delta\theta^{-2/3}d\theta\). The isotropic filled sphere of the same count has power \(Q_{\rm ball}(k)=3k^2/(64\pi g m_e^2)\). Gyrotropy alone allows a reduction down to \(8/\pi^2\) times that value. Preferential pitch and arbitrary momentum dependence are included. If the measure also averages over wall area or time with total weight one, the same phase-volume capacity applies on the product space, including spatially varying field directions. [Layer-cake and filling principle, Lieb and Loss, §1.14](https://fs.namln.org/Lieb%2C%20Loss%2C%20Analysis.pdf#page=47)

For a relativistic particle of Lorentz factor \(\gamma\), the multiplier on the displayed cost is \(2/[\gamma(\gamma+1)]\). On \(K\le10\) keV one has \(\gamma\le52/51\) and this multiplier exceeds 0.97. Above 10 keV the raw stress per particle \(r|v|=K(1+1/\gamma)\) exceeds 19,800 eV by monotonicity in \(K\). The measured electron ceiling \(\overline{p_e}\le100\,{\rm eV}\,\bar n_e\) therefore puts fewer than \(0.0152\bar n_e\) electrons in that tail when \(\bar n_e>0\). Rest mass and Planck's constant give \(Q_{\rm ball}(1.505\times10^{22})>592\ {\rm W\,m^{-2}}\). Applying the capacity inequality to any low-energy gyrotropic component of mean count \(k\) gives, in SI units,
\[
 600\ge \bar Q_e\ge0.97\frac{8}{\pi^2}592
      \left(\frac{k}{1.505\times10^{22}}\right)^2,\qquad
 k<1.709\times10^{22}\ {\rm m^{-3}}.
\]
The input ceiling is on total gross charged incidence, which bounds its electron part by positivity. This estimate does not require an imposed density, a collision frequency, a moment of the wall curvature, or isotropy of any species. [SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

At a qualifying readout let \(p_m=p_e+p_D+p_T\). Measured D/T/e thermometry and charge neutrality give \(\bar p_m\le 2(100\,{\rm eV})\bar n_e\). Under complete electron gyrotropy, \(0.9848\,\bar n_e\le k\). Combining the two estimates gives \(\bar p_m<556077\) Pa. If \(\bar p_m+\bar p_\alpha\ge636000\) Pa, the first ash conclusion follows. Under the alternative \(\bar p_\alpha\le10000\) Pa, \(\bar n_e\ge626000/[2(100\,{\rm eV})]\). Any gyrotropic subpopulation has at most \(k+0.0152\,\bar n_e\) electrons, which leaves more than \(0.11\,\bar n_e\) outside it. This definition measures a **positive componentwise decomposition**. It does not identify a total-variation distance from gyroaveraging. When the pressure requirement is supplied by C4 for a constant-pressure bulk, it must also identify a gas-side pressure trace or justify a separate boundary bridge. A wall-time average can use the same calculation if its *own* mean pressure meets the displayed floor. The late-time floor alone is insufficient for a fully time-averaged readout. [Distinction between scalar and normal pressure](shaped-wall-angular-budget.md)

## A test when the diagnostics average the entire gate

For the protected 15 keV core at its original unit scattering rate, the **mean pressure over 1.5 s exceeds 559,750 Pa**. In particular a completely gyrotropic electron trace and mean thermometry at 100 eV require helium to carry **more than 3,670 Pa on average**, even when all the wall measurements use the entire gate. This conclusion permits density and collision rates at the wall to vary independently of those in the core.

To see why the comparison reaches this threshold, write \(U_0,\ U,\ b,\ D\) as the launch energy, current energy, burned fraction and mass-shell defect in keV per original fuel pair. The initial half trace is exactly 90 keV, hence \(D(0)=U_0-90\ge0\). If \(b(t)\le0.02\), every matched electron draw before \(t\) has defect at most 3.47 keV and every ion draw at most 0.005 keV. The integrating factor keeps weight \(e^{-t}\) on the *original* distribution. Dropping negative fuel sinks and including unrefreshed alpha births gives
\[
 D(t)\le D(0)+(2\cdot3.47+2.02\cdot0.005)(1-e^{-t})+6.1 b(t).
\]
Also \(U(t)\ge U_0+3020b(t)\) and \(b(t)\ge0.08745(1-e^{-t/10})\) on this branch. Integrating the successive elementary bounds for \(e^{-x}\) gives
\(x-x^2/2\le1-e^{-x}\le x-x^2/2+x^3/6\) for \(x\ge0\). Substitution and \(0\le t\le1.5\) yield
\[
 U(t)-D(t)\ \ge\ 90+19.35t+0.4t^2 .
\]
For \(b>0.02\) the independent higher-burn cases give \(U-D\ge120.5\) keV, which exceeds this polynomial throughout the gate. The uniform clock has \(\overline{t}=\overline{t^2}=0.75\) in seconds and seconds squared respectively. Multiplication by \((2/3)n_0 e_{\rm keV}\) converts the half-trace bound to the stated mean core pressure. Apply the wall count bound on the same normalized space-time measure. This argument needs the equality of the scalar pressures on the connected harmonic guide at almost all operating times, together with the stated pressure trace identification. [Core defect and birth energy estimates](shaped-wall-reactive-field-slew.md) · [Burn comparison](shaped-wall-coupled-collisional-burn.md)

## A different finite wall population

The restricted angular cost motivates changing the dense low-energy population itself. Put \(n=4.4\times10^{22}\ {\rm m^{-3}}\) and \(\tilde g=0.98g\). Write \(\mu=|\hat p\cdot n_W|\) with \(n_W\) the local material normal. Fill at density \(\tilde g\) a ball of radius \(r_0\), then the angular belts \(\mu<(r_0/r)^3\) out to \(r=r_0 e^L\), with \(L=6\). This law is even, specular and carries zero electron current. Its count and a nonrelativistic upper bound on its actual relativistic power are
\[
 n=\tfrac{4\pi}{3}\tilde g r_0^3(1+3L),\qquad
 Q\le\tfrac{\pi}{12m_e^2}\tilde g r_0^6(1+6L)
 =Q_{\rm ball}(n)\,\frac{1+6L}{0.98(1+3L)^2}<530\ {\rm W\,m^{-2}} .
\]
The direction integral of the incident cosine is \(\pi(r_0/r)^6\) on each belt. The powers in the count and power integrate to \(dr/r\), so each logarithmic interval contributes the same count and the same power. Here \(Q_{\rm ball}(n)<5064\) W/m² and \(r_0^2e^{12}/(2m_e)<11\) eV. Raw scalar pressure per cold electron is at most \(2(11)/3\) eV. Give each of D and T a radial filled ball of count \(n/2\) below the spin ceiling chosen for the electron example. Their combined gross power is below 1 W/m² by the same density-squared, inverse-mass-squared formula. They too have raw pressure per particle below 8 eV. [Cold-ball radial quadratures](shaped-wall-gyrotropic-isobaric-slab.md)

Fix a desired total pressure \(P\in[480653,1400000]\) Pa. For each of the three species mix its full-count cold law with its own full-count smooth high-momentum shell supported on \(|\hat p\cdot n_W|<10^{-14}\), disjoint from the cold support. Make the radial radius large and the angular law even in the normal and tangent components. At fixed full count the peak of a dilated shell decreases as its momentum radius cubed in the denominator, and its mean raw pressure per particle increases without bound. There is a mixing weight in \((0,1)\) giving exactly \(P/(2n)\) as the raw pressure per particle of each species. Indeed the target exceeds 34 eV and is strictly below 100 eV. The construction uses the counts \(n,n/2,n/2\) and carries no helium. Local neutrality and zero net particle current follow directly. All three shell contributions together obey \(Q_{\rm shell}\le(3/2)c\,10^{-14}P\), since \(K\le r|v|\), \(v\le c\), and half the energy of an even trace is incoming. Total gross power is below 538 W/m² for the ideal fills. Positive symmetric mollification with a count retuning preserves the strict occupation margin and can reserve less than 1 W/m² for all smoothing errors. Retune the three mixing fractions after smoothing to preserve \(P\) exactly. Gross power then stays below **539 W/m²**. The construction is smooth across the shaped wall using its smooth unit normal. The output is a set of physical wall spectra with a common scalar pressure, uniform counts and a quantitative power reserve. Neighbouring times under Vlasov–Maxwell or a collision law, as well as supply of the larger wall inventory, are additional requirements. [Wall evolution and the original angular law](shaped-wall-weak-angular-pulse.md) · [Lean declarations](../../PlasmaLean/Design/GyrophaseDensity.lean)
