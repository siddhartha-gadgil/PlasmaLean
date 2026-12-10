# Averaged edge thermometry bounds wall power even with unbounded electron drift

| Field | Value |
|---|---|
| ID | N-361 |
| Kind | Finite-gate thermal wall obstruction and a counterexample when only mean pressure is specified |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 original frozen guide, N-285 operating gate, N-288 common pressure floor, N-290 electron occupation, N-345 arbitrary-angular wall support and N-358 relativistic wall flux |
| Requires | Local zero charge and total particle current, specular gas trace, one tangential isotropic electron rest frame per event, semiclassical electron occupation, and the D/T/fully stripped helium mass-to-charge bounds. All temperature, density and power means use the same normalized readout. |
| Produces | Mean gross kinetic power above 920 W/m² when the raw pressure stays at or above 429 kPa and the electron and positive-ion 100 eV budgets hold in the mean. A 600 W/m² readout forces a mean ion-budget excess above 50 kPa under the pressure floor, or a mean floor deficit above 75 kPa under the full temperature budgets and mean pressure floor. |
| Status | Analytic kinetic-moment obstruction. No pointwise temperature, ion angular model, uniform electron boost, radiation coefficient, or long-time limit is required. |
| Lean evidence | `PlasmaLean.Design.ThermalWallMixtures` proves the fast inventory and slow pressure bounds, signed filled-ball support and its subaperture integral. `mean_incidence`, `gate_defects` and `total_gate_defect` combine the physical mean constraints. |
| Last updated | 11 December 2026 |

The original frozen harmonic guide fails the 600 W/m² charged-incidence cap even when its 100 eV edge temperature ceilings are ratios of mean pressure to mean density over the **whole wall and the complete finite gate**. The result applies if the electrons are isotropic in a single, locally drifting rest frame at each wall event. That frame can change across the wall and through time; its speed has no imposed upper bound below \(c\). Positive ions can have arbitrary angular spectra. The bound follows from charged-particle power alone, so it applies to the N-285 zero-radiation model. [Operating readouts](shaped-wall-protected-pulse-performance.md) · [Wall-frame flux of drifting electrons](shaped-wall-drifting-thermal-wall.md)

## Readouts on one probability measure

Let \(\langle\cdot\rangle\) denote a common probability measure on wall points, times or both. At a gas-side wall event let \(p_e,p_I\) be the raw electronic and total positive-ion scalar pressures, each one third of the material-frame kinetic stress trace. Put \(p=p_e+p_I\), \(P=\Pi_{nn}\), \(Q=\) gross incident charged kinetic power, \(n=\sum_i Z_i n_i=n_{e,\rm lab}\) and \(\Theta=1.602176634\,10^{-17}\ {\rm J}=100\ {\rm eV}\). Assume finite moments and
\[
 \langle p_e\rangle\le\Theta\langle n\rangle,\qquad
 \langle p_I\rangle\le\Theta\langle n\rangle+\Delta,\qquad \Delta\ge0.
\]
Separate bounds on each ion's ratio of mean raw pressure to mean lab density suffice with \(\Delta=0\), since \(Z_i\ge1\). If only D/T/e have temperature monitors, any additional ion pressure must be included; for example the sum of mean positive excesses \(\langle(p_i-\Theta n_i)_+\rangle\) over uncapped species is a valid \(\Delta\). These hypotheses concern actual raw moments, including flow. An average of pointwise temperatures with unrelated weighting, or a temperature after drift subtraction, supplies a different observable.

Set \(p_0=429000\) Pa and \(D=\langle(p_0-p)_+\rangle\). With the original static scalar C4 applied to the measured raw pressure, the harmonic field makes that pressure spatially constant at each operating time. The core floor throughout the readout gate gives \(D=0\). Local zero charge and particle current hold for the fixed \(H,E=0\) under Maxwell's laws without an untracked compensating volume charge or current. Retain the N-345 local mass-per-electron upper bound, electron spin occupation, and specular stress and power hypotheses. Their 18 m/s test is
\[
 54\langle P\rangle-18^3\big[0.197+6.07\,10^{-7}\langle p\rangle\big]
 \le8\langle Q\rangle. \tag{1}
\]
[Pressure floor](shaped-wall-burn-equilibrium-distance.md) · [Integrated kinetic wall test](shaped-wall-kinetic-wall-impulse.md)

## Where the electrons and ion pressure can reside

Write \(u_e,\Gamma_e\) for the electron tangential drift and \(n^*=n/\Gamma_e\) for its proper number density. Let \(A=\{\Gamma_e\le1.001\}\), \(a=\mu(A)\), \(N_A=\langle1_A n^*\rangle\). Both \(a\) and \(N_A\) are unnormalized contributions. At each event the number current and positivity of the ion stresses imply
\[
 n|u_e|^2\le\sum_i Z_i n_i|\bar v_i|^2
             \le 3\max_i(Z_i/m_i)\,p_I .
\]
This uses convexity of squared speed and \(m_i |v|^2\le p_{\rm mom}\cdot v\) for every ion. D/T/fully stripped helium satisfy \(m_i/Z_i\ge3.3\,10^{-27}\) kg. On \(A^c\), \(|u_e|^2/c^2=1-\Gamma_e^{-2}>0.00199\). Consequently \(\Theta n\le0.0001 p\) there. On \(A\), \(n\le1.001 n^*\). Adding gives
\[
 \Theta[\langle n\rangle-1.001 N_A]\le 0.0001\langle p\rangle . \tag{2}
\]

On \(A\), the isotropic proper electron spectrum has normal stress \(p_e^*\le P\). Its Lorentz-transformed perfect-fluid stress, the same current bound, and \(m_e\max_i(Z_i/m_i)<0.00028\) give
\[
 p_e\le[1+\tfrac43(\Gamma_e^2-1)]p_e^*
                 +0.00028\,\Gamma_e p_I
     \le1.004 P+0.0003 p.
\]
The first inequality follows from the proper energy bound \(\mathcal E_e^*\le n^*m_e c^2+3p_e^*\). Thus slow-drift locations require ion pressure to supply almost all their raw stress. Using \(p_0\le p+(p_0-p)_+\) on \(A\) and nonnegativity of the stresses gives
\[
 p_0 a\le \langle p_I\rangle+1.004\langle P\rangle+
                                  0.0003\langle p\rangle+D. \tag{3}
\]
Equations (2) and (3) apply to arbitrary correlations of density, temperature, drift and pressure with the readout location. [Current and pressure transformation](shaped-wall-drifting-thermal-wall.md)

## A supporting line for electron wall power

For a radial proper electron spectrum \(f^*(P_{\rm mom})\), the one-way energy cost is \(C(P_{\rm mom})=K(P_{\rm mom})|v(P_{\rm mom})|/4\), integrated against \(f^*d^3p_{\rm mom}\). The lab gross flux dominates the proper flux for each tangential boost. With \(g=2/h^3\), fill the reference ball \(P_{\rm mom}\le R=m_e(10650\ {\rm m/s})\) to occupation \(g\), giving number \(n_R\) and power \(Q_R\). Radial monotonicity of \(C\) implies
\[
 Q_e^*\ \ge Q_R+C(R)(n^*-n_R).
\]
At each momentum \(\bigl(C(P_{\rm mom})-C(R)\bigr)(f^*-g1_{P_{\rm mom}\le R})\ge0\). This affine comparison is valid at *every* number density, including zero. N-358 gives \(n_R<2.64\,10^{22}\ {\rm m^{-3}}\) and \(Q_R>1800\ {\rm W\,m^{-2}}\). Also
\[
 C(R)=\frac{m_e\,10650^3}{4\gamma_R(1+\gamma_R)}
 >1.375\,10^{-19}\ {\rm J\,m\,s^{-1}},\qquad
 C(R)n_R-Q_R<1832\ {\rm W\,m^{-2}},
\]
using \(\gamma_R<1.000001\). Integrate on \(A\) and retain nonnegative power elsewhere to obtain
\[
 \langle Q\rangle\ge1.375\,10^{-19}N_A-1832 a. \tag{4}
\]
The negative intercept scales with the measure of \(A\). Applying it as a full-wall constant would lose the exclusion. [Filled-ball rate and elementary constants](shaped-wall-drifting-thermal-wall.md)

## Finite-gate exclusion

If \(D=\Delta=0\), inequalities (1)–(4) and the two measured temperature budgets imply **\(\langle Q\rangle>920\ {\rm W\,m^{-2}}\)**. One way to see the numerical margin is to suppose \(\langle Q\rangle\le920\). Then (1) and \(\langle p\rangle\ge p_0\) give \(\langle P\rangle<0.0005\langle p\rangle\), while \(\langle p\rangle\le2\Theta\langle n\rangle\). Equation (2) gives \(N_A\ge0.9988\langle n\rangle\). Equation (3) gives \(p_0a\le1.002\Theta\langle n\rangle\). Substituting these two estimates in (4) and using \(\langle n\rangle\ge p_0/(2\Theta)\) already exceeds 920.81 W/m². The theorem uses the original affine inequalities directly.

Under a proposed 600 W/m² readout, the same inequalities retaining \(D,\Delta\) give the following necessary conditions.

| Pressure and temperature inputs | Necessary mean violation |
|---|---|
| \(D=0\) | \(\Delta>50000\) Pa |
| \(\langle p\rangle\ge p_0,\ \Delta=0\) | \(D>75000\) Pa |
| Only \(\langle p\rangle\ge p_0-D\), always true by definition | \(D+\Delta>49700\) Pa |

Because \(p\ge0\), the middle condition requires pressure below \(p_0\) on over \(75000/429000>17.48\%\) of the readout measure. In the frozen C4 chamber with uniform time weighting and spatially constant \(p(t)\), that corresponds to more than 0.262 s of a 1.5 s gate. No duration lower bound is needed when the pressure floor actually holds throughout.

## Why a pressure floor only in the mean is weaker

There is a kinetic wall-moment counterexample if \(p_0\) is imposed only in the mean and a large \(D\) is permitted. The two readout populations below each have zero charge and total particle current, a single tangential electron rest frame, Pauli-admissible electrons and specular traces. Use one D ion per electron. Assign 0.98 of the aperture to a first population with undrifted electrons filling a Fermi ball at \(n_A=(1.40\,10^{22})/0.98\ {\rm m^{-3}}\). Their area-weighted gross incidence is at most \(0.98\,(3h^3 n_A^2/(128\pi m_e^2))<524\ {\rm W\,m^{-2}}\), by the nonrelativistic upper bound on \(K|v|\). Equal counterpropagating tangential D streams of sufficiently small normal width carry a controllable raw ion pressure with arbitrarily small incidence and zero current.

On the remaining 0.02 use electrons and D with the same tangential boost \(\Gamma\) and equal proper number densities. Take a fixed isotropic electron spectrum with mean proper energy much larger than \(m_Dc^2\), and cold D in that frame. With the proper densities proportional to \(\Gamma^{-2}\), the electron lab scalar pressure can be set to any specified finite value by rescaling their common normalization. The D directed stress is smaller by a factor controlled by \(m_Dc^2\) divided by the electron proper enthalpy per particle. The lab number contribution is \(O(\Gamma^{-1})\). Each lab gross flux is \(O(\Gamma^{-1})\) by the tangential boost formula at fixed proper spectral shape, and the electron occupation becomes arbitrarily small. The two species currents cancel exactly. Choose their normalization and the first population's stream pressure to give \(\langle p_e\rangle=\langle p_I\rangle=215000\) Pa, allowing for the first population's small proper electron pressure and the second population's ion stress. Then \(\langle p\rangle=430000\) Pa and each raw species ratio of means is below 100 eV, since \(\Theta\langle n\rangle\ge224304\) Pa. Gross power is below 600 W/m² for sufficiently thin D streams and large \(\Gamma\). All these strict inequalities permit smoothing the electron ball with arbitrarily small changes to its moments. The first population falls well below the pointwise pressure floor. This construction is a collection of local wall readouts; it does not supply a kinetic evolution between the two populations.

The electron hypothesis also matters. N-350 gives zero-current, Pauli-admissible angular wall populations with low gross power at high scalar pressure; their electron spectra are strongly anisotropic in their zero-current rest frame. N-357 identifies a separate current-derivative obstruction for a particular spatial extension. Thus this result excludes the specified electron closure on the original finite gate, without resolving all kinetic wall distributions. [Anisotropic wall example](shaped-wall-gyrotropic-isobaric-slab.md) · [Physical collar extension](shaped-wall-transverse-wall-population.md)
