# The protected core stays inside the wall pressure window

| Field | Value |
| --- | --- |
| ID | N-395 |
| Kind | Kinematic cancellation, temperature-dependent reaction comparison and finite-pulse pressure window |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-256 accepted microscopic reaction and energy-panel enclosure, N-258 homogeneous closed burn, N-297 launch energy, N-392 positive wall traces |
| Requires | The original 15 keV protected homogeneous core with \(5\times10^{19}\ {\rm m^{-3}}\) of each fuel, independent incident populations, conditional zero-dipole daughter emission and the scheduled common energy-matched BGK law. The wall conclusion uses the changed N-392 angular preparation and its higher local inventory. |
| Produces | A uniform core pressure ceiling for the first 1.5 s and a continuous, fixed-count family of admissible wall snapshots at the actual pressure throughout the gate |
| Status | Manuscript physical reduction, reproducible rational upper quadrature, and Lean proofs of the boost cancellation, Maxwell comparisons, temperature bounds, burn clock and interpolation |
| Last updated | 11 December 2026 |

**Throughout \(0\le t\le1.5\) s the actual protected core pressure stays below 1,368,000 Pa.** The proof allows every locally integrable, nonnegative common relaxation rate in the homogeneous core. It includes the unit-rate operating history. The changed N-392 wall loading at the fixed electron count \(4.4\times10^{22}\ {\rm m^{-3}}\) can therefore follow the entire scalar pressure trajectory as continuous algebraic snapshots under 539 W/m², without any wall ash. The missing compatibility condition now concerns the kinetic evolution between those snapshots with the same initial and boundary data. [Closed reacting law](shaped-wall-coupled-collisional-burn.md) · [Positive wall distributions](shaped-wall-gyrophase-density.md) · [Lean deductions](../../PlasmaLean/Design/CorePressureWindow.lean)

## The removed parents pay for the daughter boost

Put \(c=1\) temporarily. Let \(M=m_D+m_T\), let \(W\) be the total invariant pair energy, let \(E_\alpha^*\) be the CM daughter energy including rest mass, and write \(E_{\rm cm}=W-M\ge0\). At a fixed incoming pair the parents jointly remove lab kinetic energy \(K_P=\gamma W-M\). Conditional isotropic emission, or just a vanishing conditional CM dipole, gives mean daughter kinetic energy \(K_\alpha^*+(\gamma-1)E_\alpha^*\). Their difference has the exact form
\[
 \mathbb E[K_{\alpha,\mathrm{lab}}-K_P\mid D,T]
 =K_\alpha^*-E_{\rm cm}-(\gamma-1)(W-E_\alpha^*)\le K_\alpha^* .
\]
The last two terms are nonpositive since the other daughter has positive CM energy. In the accepted channel \(p_*<165\ {\rm MeV}/c\) and \(m_\alpha c^2>3727\ {\rm MeV}\). Rationalizing \(K_\alpha^*\) bounds the new charged energy per birth by \(1000(165)^2/7454<3653\) keV. The N-297 initial charged energy \(U(0)<91.7\) keV per original pair and conservation under collisions now give
\[
 U(t)<91.7+3653 b(t),\qquad
 \tfrac32(4-b(t))\theta(t)\le U(t),
\]
where \(b\) counts reactions per original pair. N-258 also gives \(U(t)\ge U(0)\ge90\) and \(\theta(t)\ge15\) keV. All these estimates concern the actual collision-matched temperature, including the ash. [Daughter kinematics](shaped-wall-coupled-collisional-burn.md) · [Initial energy bound](shaped-wall-reactive-field-slew.md)

## Dominate the changing-temperature fuel pair

For either parent, variation of constants gives \(0\le f_s(t)\le g_s(t)\), where \(g_s\) is a probability mixture of thermal laws drawn from the initial temperature or earlier matched temperatures. The domination drops the nuclear losses and bounds the surviving population factor by one. Locally integrable \(\nu(t)\ge0\) suffices since the weights integrate to one. In the incoming product the two mixture indices can be different.

On the accepted incident support \(E_{0,s}=|p_s|^2/(2m_s)\le200\) keV the normalized Jüttner density at any \(\theta_s\ge15\) is at most \(1.001\) times its normalized Gaussian in momentum at that temperature. Indeed \(K\le E_0\) bounds the Jüttner partition function below by the Gaussian one, and \(0\le E_0-K\le E_0^2/(2m_s)\) bounds the numerator ratio by \(\exp(200^2/[2(1.8\times10^6)15])<1.001\). Extend the Gaussian product to all momenta after this comparison. For independent Gaussian momenta the relative velocity \(\boldsymbol p_D/m_D-\boldsymbol p_T/m_T\) has independent centered coordinates of variance \(\theta_D/m_D+\theta_T/m_T\). The nonrelativistic relative energy \(E=\mu |\boldsymbol p_D/m_D-\boldsymbol p_T/m_T|^2/2\) therefore has Maxwell energy density
\[
 \rho_T(E)=\frac2{\sqrt\pi}\frac{\sqrt{E/T}\,e^{-E/T}}T,\qquad
 T=\frac{m_T\theta_D+m_D\theta_T}{m_D+m_T}.
\]
Here \(T\) is a convex combination of the two source temperatures. The invariant relativistic kinetic energy and Møller speed in the microscopic response still use the N-256 enclosures. In particular acceptance forces \(7<E<92\) keV. The panel comparison below retains the **whole accepted response**, including values exceeding the truncation \(10\) used for the N-258 lower bound. Replacing the physical response by that truncation would invalidate an upper comparison. [Microscopic fit and measurement basis, Bosch and Hale](https://inis.iaea.org/records/4crxt-2ed10) · [Relativistic energy and speed comparison](shaped-wall-collisional-thermal-burn.md)

For every \(E,T>0\), \(E\rho_T(E)\le0.463\). The maximum of \(z^{3/2}e^{-z}\), \(z=E/T\), is at \(z=3/2\). If all temperatures are at most \(\Theta\) and \(E>3\Theta/2\), then \(\rho_T(E)\le \rho_\Theta(E)\) because the same shape decreases on \(z>3/2\). Lean verifies the universal constant and the one-sided comparison using the exponential tangent inequality. On the \(1/8\) keV panel \([a,h]\) use \(0.463/a\) when \(a\le 3\Theta/2\), or if there is no temperature cap. Above that point use \(1.13\sqrt{h/\Theta}\exp(-a/\Theta)/\Theta\), with the square root and negative exponential rounded upward. Multiply by \(1.001^2(h-a)\) and the N-256 panelwise upper response. Independent mixing and positivity preserve the resulting upper bounds for the surviving product.

| End of burn interval | Earlier matched temperatures | Upper integrated response, rounded up | Cap used in the clock |
| ---: | ---: | ---: | ---: |
| 0.006 | 19 keV | 4.092288 | 4.10 |
| 0.018 | 27 keV | 5.706902 | 5.72 |
| 0.033 | 36 keV | 6.497203 | 6.51 |
| 0.045 | Any | 6.807349 | 6.82 |

The response unit is \(10^{-22}\ {\rm m^3/s}\). The three temperature caps follow by inserting their respective burn thresholds in the preceding energy inequality. Burn is nondecreasing, so each cap bounds every earlier thermal source. This supplies a uniform comparison across all pairs of histories, even at very large relaxation rates. [Original exact-rational panel functions](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/collisional_thermal_burn.py)

## The finite clock and the actual wall readouts

Multiplication by \(n_0\,10^{-22}=0.005\ {\rm s}^{-1}\) bounds \(b'\) almost everywhere on each successive interval. To reach 0.045 from zero the required time exceeds
\[
 \frac1{0.005}\left(\frac{0.006}{4.10}+\frac{0.012}{5.72}
                 +\frac{0.015}{6.51}+\frac{0.012}{6.82}\right)>1.524\ {\rm s}.
\]
Continuity of \(b\) provides the four crossings if the final threshold is reached. Thus \(b<0.045\) everywhere on the gate. The finite-rate existence argument of N-258 extends beyond its earlier four-percent milestone on this interval. Up to 4.5 percent the energy inequality keeps the matching temperature in a compact positive interval, masses and charged kinetic energy stay bounded, and the smoothly accepted bilinear source is bounded and locally Lipschitz in the weighted measure norm.

Write \(D\) for the sum of \(K-\boldsymbol p\cdot\boldsymbol v/2\) over the same charges. Then \(0\le D\le U/2\) and the exact scalar pressure is \(p=(2/3)n_0 e_{\rm keV}(U-D)\) in SI units. It follows that
\[
 240000<p(t)<1368000\ {\rm Pa}\qquad(0\le t\le1.5\ {\rm s}).
\]
For the specified unit rate one may use N-392's sharper lower curve, starting at 480652.9902 Pa and increasing its **lower bound** over the gate. The upper bound here also covers all earlier and intermediate times. [Unit-rate lower curve](shaped-wall-gyrophase-density.md)

Fix the smoothed N-392 cold populations and choose the smooth high shells once, with raw pressure per particle exceeding \(1.4\times10^6/(2n)\) for all D/T/e species. The cold values are below 8 eV, each target \(p(t)/(2n)\) is above 17 eV, and the upper pressure bound keeps every target below 100 eV. For each species the required shell weight is the affine function \((p(t)/(2n)-q_{\rm cold})/(q_{\rm shell}-q_{\rm cold})\) in \((0,1)\). These weights are absolutely continuous whenever the core pressure is, preserve all fixed counts, zero current, specularity and the occupation ceiling, and meet the same 539 W/m² uniform wall-power bound as N-392. This extends the admissible interpolation below N-392's rounded lower endpoint by the amount needed at launch. It establishes compatibility of the entire set of instantaneous readouts. Introducing this wall inventory at the original preparation, and transporting the populations so that the kinetic equation produces those time-dependent weights, remain open conditions for a single physical pulse.

## Reproducing the four rational sums

Run the following Python from the project root. All terms and roundings are rational. The existing upper microscopic panel function checks the positive lower denominator and encloses the exponential with the reciprocal of a lower Taylor sum. The late-temperature density bound uses the same elementary upper exponential. The classification of continuous momenta into these panels and the Jüttner and Gaussian comparisons are manuscript arguments. The Lean module formalizes the density shape estimates, energy comparison, threshold implications, continuous crossing theorem and scalar wall interpolation.

```python
from fractions import Fraction as Q
import sys
sys.path.insert(0, "notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations")
from collisional_thermal_burn import response_upper, exp_minus_upper
from narrow_burn_clock import ceil_at, sqrt_floor

temperatures = (19, 27, 36, None)
totals = [Q(0) for T in temperatures]
for j in range(7 * 8, 92 * 8):
    a, h = Q(j, 8), Q(j + 1, 8)
    kernel = response_upper(a, h)
    for i, T in enumerate(temperatures):
        density = Q(".463") / a
        if T is not None and a > Q(3, 2) * T:
            root = sqrt_floor(h / T, 10**6) + Q(1, 10**6)
            density = Q("1.13") * root * exp_minus_upper(a / T) / T
        totals[i] += ceil_at((h - a) * Q("1.001")**2 * density * kernel, 10**9)

bounds = [ceil_at(value, 10**6) for value in totals]
print([str(value) for value in bounds])
assert all(v < Q(c) for v, c in zip(bounds, ("4.10", "5.72", "6.51", "6.82")))
```
