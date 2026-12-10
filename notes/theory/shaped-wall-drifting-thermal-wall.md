# Gross wall power of tangentially drifting thermal populations

| Field | Value |
|---|---|
| ID | N-358 |
| Kind | Covariant wall-moment obstruction for populations with different drift velocities |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 frozen harmonic guide, N-285 and N-288 operating readouts, N-290 electron occupation and kinetic incidence, N-292 and N-293 pressure bounds, N-345 arbitrary-angular normal-stress bound |
| Dependency requirement | Local vanishing particle charge four-current, common electron rest frame with an isotropic electronic spectrum respecting the semiclassical spin cap, and the stated ion mass-to-charge ratios. The proper-pressure test uses ion components individually isotropic in tangential rest frames. The raw-temperature test allows arbitrary ion angular distributions. |
| Produces | Proper thermal pressure of 429 kPa forces gross incidence above 104 MW/m². At a 600 W/m² cap the mean proper pressure is below 18.47 Pa. A 429 kPa raw trace with the 100 eV raw edge-thermometer hypotheses below forces gross incidence above 1800 W/m². Uncapped raw ion populations need over 172 kPa of excess mean pressure to evade the latter test at 600 W/m². |
| Status | Local and common-measure analytic consequences of the specified kinetic and readout laws. Independent of device size, wall curvature, grazing differentiability and pulse duration. |
| Lean evidence | `PlasmaLean.Design.DriftingThermalWall` proves the Lorentz reverse inequality and charge contraction, one-way number and stress invariance, odd-flux cancellation and boosted gross energy. `proper_incidence`, `proper_pressure_cap`, `raw_wall_incidence` and `ash_surplus` give the readouts. The last two use the physical distribution or its proper-frame mean. |
| Last updated | 11 December 2026 |

Tangential thermal flows do not reduce the gross kinetic energy striking a material wall. For each population its normal stress is its proper pressure and its incident power in the wall frame is at least its incident power in its own rest frame. On a guide with zero particle charge four-current, the proper electron density also bounds the total proper positive charge density if the electrons share one rest frame. These facts give a thermal wall-power exclusion even for different relativistic ion drifts, at a single instant. [Frozen-field pressure and incidence](shaped-wall-harmonic-pulse-wall-exclusion.md)

## Tangential boosts and half-space moments

Fix one material event, its tangent plane and its rest frame. For a charged component write \(m>0\), \(E=\sqrt{m^2c^4+c^2|p|^2}\), \(K=E-mc^2\), and \(v=c^2p/E\). A superscript \(*\) denotes its individual rest frame. Suppose the boost velocity \(u\) is tangent to the wall and the proper distribution \(f^*(p^*)\) is radial, nonnegative and has finite moments. Maxwell–Jüttner spectra are included, and separate components may have different temperatures. Use the scalar semiclassical distribution, so \(f(p)=f^*(p^*)\), with invariant momentum measure \(d^3p/E\). [Relativistic kinetic measure, current and stress, §II](https://link.aps.org/accepted/10.1103/PhysRevC.91.064903)

Write \(\Gamma=(1-|u|^2/c^2)^{-1/2}\). A tangent boost has \(p_n=p_n^*\), \(E=\Gamma(E^*+u\cdot p^*)\) and \(d^3p=(E/E^*)d^3p^*\). It preserves both the incident half-space \(p_n>0\) and its number crossing measure \(d\nu=v_nf\,d^3p=c^2p_n^* f^*d^3p^*/E^*\). Thus \(N=\int d\nu=N^*\) for the one-way number flux. The two-sided normal momentum flux \(P_{nn}=\int p_n v_n f\,d^3p\) is also invariant, giving exactly \(P_{nn}=p^*\) by proper isotropy. The reflected normal trace is even in every one of these frames.

Writing \(Q^*=\int K^*d\nu\) gives the exact lab kinetic incidence
\[
 Q=\Gamma Q^*+(\Gamma-1)mc^2 N^*\ \ge Q^*.
\]
Indeed \(\int u\cdot p^*\,d\nu=0\) by reversing its tangential component in the incident half-space. The second term counts the crossing particles' directed kinetic energy. These statements require the gas-side momentum spectrum and the actual one-way incident energy. A zero net heat flux for specular reflection can coexist with large gross incidence.

## Proper density and proper pressure

Use the signature \(+---\), dimensionless unit future four-velocities \(U=(\Gamma,\Gamma u/c)\), and a **single** electron rest frame for the complete electron distribution. Allow finitely many positive ion components with independent tangential velocities, proper densities \(n_i^*\) and charges \(Z_i e\). At the material gas trace suppose the particle four-current vanishes,
\[
 n_e^* U_e=\sum_i Z_i n_i^* U_i .
\]
The original \(E=0\), frozen curl-free \(H\) supplies local zero charge and current from Maxwell's laws when no separately impressed volume charge or current cancels a particle contribution. Mere integrated toroidal current cancellation is insufficient. Contracting the equality with \(U_e\) gives
\[
 n_e^*=\sum_i Z_i n_i^*\,U_e\cdot U_i\ \ge\sum_i Z_i n_i^* .
\]
Here \(U_e\cdot U_i=\Gamma_{{\rm rel},i}\ge1\); in the electron rest frame this is the ion time component. The virtual mixture formed by placing all of these radial spectra on a common momentum space can have unequal positive and negative proper charge. The inequality just proved is the direction needed for the mass bound.

Let \(p_*=\sum_s p_s^*\), \(M_*=\sum_s\int \gamma_s^*m_s f_s^*\,d^3p^*\), and \(Q_*=\sum_s Q_s^*\). For D/T/e/fully stripped helium, or the same upper ion mass per positive charge, the virtual mixture satisfies
\[
 M_* \le 5.011\,10^{-27} n_e^*+3p_*/c^2.
\]
The rest masses obey this bound by the proper charge inequality, and the nonrest energies satisfy \(K\le p\cdot v\) on the relativistic mass shell. The total electron spectrum in its rest frame obeys the spin occupation ceiling \(2/h^3\). The virtual scalar and normal stresses equal \(p_*\); direct half-space symmetry gives the kinetic support inequality \(3a p_*-a^3M_*\le8Q_*\) for every \(a\ge0\). The virtual spectra are only a device for evaluating moments. Summing the physical boosted fluxes gives \(Q_{\rm lab}\ge Q_*\). [Semiclassical material bound](shaped-wall-harmonic-pulse-wall-exclusion.md)

For \(p_*\ge429000\) Pa, N-292 now gives
\[
 Q_{\rm lab}>104000000\,p_*/429000\ {\rm W\,m^{-2}} .
\]
The result also applies to any common probability average, including a whole wall or a spacetime gate: average the proper radial momentum distributions, whose electron sum stays below the common cap, and use the linear virtual inequalities before applying the pressure test. All component integrals and relevant averages are assumed finite. A core floor supplies this wall input when scalar C4 uses the **same proper thermal pressure** as its readout throughout the connected frozen-field plasma and to the material. Multiple streams do not by themselves imply this particular fluid closure.

The N-293 electron momentum trial of 21550 m/s gives \(M_*\le0.000436925+0.0000355371p_*\) in SI units. Testing support at \(a=130\) m/s gives \(\langle p_*\rangle<18.47\) Pa at \(\langle Q_{\rm lab}\rangle\le600\) W/m². Here and below angle brackets denote a common normalized aperture or gate average. If C4 instead uses the raw laboratory scalar kinetic trace \(p=\operatorname{tr}\Pi/3\) and \(\langle p\rangle\ge429000\) Pa, then \(\langle p_*\rangle<0.00004306\langle p\rangle\). More than \(99.995694\%\) of that raw stress must then be tangential directed motion. With weaker angular assumptions N-345 gives \(\langle P_{nn}\rangle<0.000323\langle p\rangle\). [Targeted inertia trials](shaped-wall-wall-pressure-field-budget.md) · [Averaged arbitrary-angular normal stress](shaped-wall-kinetic-wall-impulse.md)

## A raw 100 eV edge bound also excludes the lab-pressure interpretation

In this section only the full electron population must be isotropic in one tangential rest frame. Allow arbitrary ion distributions with nonnegative relativistic kinetic stress and lab number densities \(n_i\). Write \(n=\sum_i Z_i n_i=\Gamma_e n_e^*\), \(\Theta=100\,{\rm eV}=1.602176634\,10^{-17}\ {\rm J}\), \(p_I=\sum_i p_i\) and \(p=p_{e,\rm lab}+p_I\). The thermometer here is the **raw** lab scalar stress divided by lab number density. A temperature computed after subtracting species flow has a different meaning. The D/T/e edge readouts identify the named species only; a separate ash bound or the excess calculation below accounts for additional ions. [N-285 edge measurement](shaped-wall-protected-pulse-performance.md)

Local current cancellation gives \(n u_e=\sum_i Z_i n_i\bar v_i\). Jensen's inequality for each distribution and for the charge-weighted sum implies
\[
 n|u_e|^2\le \sum_i Z_i n_i|\bar v_i|^2
 \le 3\max_i(Z_i/m_i)\,p_I .
\]
Indeed \(m_i|v|^2\le p_{\rm mom}\cdot v\). For the listed mixture \(m_e\max_i(Z_i/m_i)<0.00028\). The perfect-fluid tensor of a radially distributed electron population gives
\[
 p_{e,\rm lab}=p_e^*+\tfrac13(\mathcal E_e^*+p_e^*)(\Gamma_e^2-1),
 \qquad n_e^*m_ec^2\le\mathcal E_e^*\le n_e^*m_ec^2+3p_e^* .
\]
Thus \(p\le[1+\tfrac43(\Gamma_e^2-1)]p_e^*+[1+0.00028\Gamma_e]p_I\). A pointwise raw electron edge bound \(p_{e,\rm lab}\le\Theta n\) gives \(\Gamma_e-1/\Gamma_e\le3\Theta/(m_ec^2)\), hence \(\Gamma_e<1.001\). Alternatively, if every ion species has \(p_i\le\Theta n_i\) pointwise, then \(|\bar v_i|^2\le3\Theta/m_i\); the charge-weighted mean yields \(|u_e|<1.21\,10^5\) m/s and the same gamma bound without an electron thermometer. At a point with zero electron density, local neutrality also removes the positive ions.

With either pointwise gamma bound, average the previous tensor inequality first. If the ion population satisfies \(\langle p_I\rangle\le\Theta\langle n\rangle+\Delta\) for some \(\Delta\ge0\), it gives
\[
 \langle p\rangle\le1.004\,[\,\langle p_e^*\rangle+
                      \Theta\langle n_e^*\rangle+\Delta\,]. \tag{1}
\]
Pointwise raw 100 eV caps on every positive species suffice with \(\Delta=0\). With a separate uniform electron boost bound, ratios of common-measure ion pressure means and number means suffice as well, since \(Z_i\ge1\). Ratios of means for all thermometers alone do not give the uniform boost bound in this argument.

For a radial electron spectrum the one-way energy cost per momentum state, averaged over the sphere, is \(A(P)=K(P)|v(P)|/4\), \(P=|p_{\rm mom}|\). It increases with \(P\). Average the proper radial distributions first, obtaining \(0\le\bar f^*\le g=2/h^3\) with \(\int\bar f^*=\langle n_e^*\rangle\). If that density is at least \(4\pi gR^3/3\), the contribution to mean proper electron flux is at least the cost of the filled ball of radius \(R\): the integrand \(\bigl(A(P)-A(R)\bigr)(\bar f^*-g\,1_{P\le R})\) is everywhere nonnegative, and the remaining total number difference is nonnegative. For \(R=m_e v_0\) and \(\gamma(P)\le1.000001\) on this small trial ball,
\[
 Q_{\rm ball}\ge\frac{\pi g\,m_e^4 v_0^6}{6(1.000001)(2.000001)} .
\]
This follows by integrating \(K|v|=P^3/[m_e^2\gamma(\gamma+1)]\). The complete physical spectrum is unrestricted in momentum. The two outward-rounded trial calculations used below are

| \(v_0\), m/s | Upper bound for filled-ball number, m⁻³ | Lower bound for its one-way power, W/m² |
|---:|---:|---:|
| 10650 | \(2.64\,10^{22}\) | 1800 |
| 9000 | \(1.59\,10^{22}\) | 600 |

Assume \(\langle p\rangle\ge429000\) Pa and \(\Delta=0\). The N-345 support estimate, using \(p_e^*\le P_{nn}\), gives
\[
 54\langle p_e^*\rangle-18^3[0.197+6.07\,10^{-7}\langle p\rangle]
 \le8\langle Q_{\rm lab}\rangle.
\]
If \(\langle Q_{\rm lab}\rangle\le1800\), this and (1) imply \(\langle n_e^*\rangle>2.64\,10^{22}\ {\rm m^{-3}}\). The first trial then gives \(\langle Q_{\rm lab}\rangle\ge\langle Q_e^*\rangle>1800\), a contradiction. **The resulting lower bound exceeds 1800 W/m²** for any common averaging measure under these raw thermometer laws. Ions in this proof can be highly anisotropic.

At the nominal 600 W/m² cap, the second trial instead requires \(\langle n_e^*\rangle<1.59\,10^{22}\ {\rm m^{-3}}\), while N-345 gives \(\langle p_e^*\rangle<0.000323\langle p\rangle\). Equation (1) forces \(\Delta>172000\) Pa. For raw D/T bounds and a separately bounded electron boost, one may take \(\Delta=\sum_{i\ {\rm uncapped}}\langle(p_i-\Theta n_i)_+\rangle\). Thus any absent raw ash-temperature bound has a quantitative cost. If ash is absent or all additional ion excesses are controlled, the preceding exclusion applies with the relevant excess allowance. These statements use local charge/current matching and gas-side kinetic measurements on the same aperture.

## Why one electronic rest frame matters

Two equal, opposite tangential electron beams of Lorentz factor \(\Gamma\) can neutralize stationary positive ions of density \(n_D\) with proper densities \(n_D/(2\Gamma)\) each. Their total proper density is smaller than \(n_D\); their total number four-current has an Eckart rest frame but their summed spectrum in it is generally anisotropic. Superimposing separately unboosted electron spectra also need not preserve the single electronic occupation ceiling.

There is a local counterexample to a positive gross-incidence floor from proper pressure alone for unrestricted multiple electron rest frames. Place bosonic D at rest with density \(n_D\) and prescribed proper pressure \(P>0\), using a smooth cool radial spectrum with speeds of order \(\sqrt{P/(m_D n_D)}\). Its gross power is \(O(P\sqrt{P/(m_D n_D)})\), which can be made arbitrarily small. At fixed \(n_D\), take the two electron proper populations above with smooth radial spectra of momentum width \(O((n_D/\Gamma)^{1/3})\). Give each at most half of the allowed occupation so the summed lab distribution respects Pauli even if their supports overlap. Then \(N_e^*=O((n_D/\Gamma)^{4/3})\) for each beam, and the boost formula makes their summed lab incidence \(O_{n_D}(\Gamma^{-1/3})\). Their proper pressures tend to zero; a small retuning of the D proper pressure keeps the total exactly \(P\). Smooth compact radial profiles realize all these scalings. This local sequence has diverging densities or directed energy in its successive limits. It makes no assertion of a global confined kinetic history or satisfaction of a raw energy or temperature budget. [Independent wall-trace restrictions](shaped-wall-grazing-gyrotropy.md)
