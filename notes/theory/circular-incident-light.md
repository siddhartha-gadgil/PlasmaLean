# Starting with empty rays and charging all incident light

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-480` |
| Title | Starting with empty rays and charging all incident light |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-44` |
| Depends on | [N-475](circular-ten-second-device.md), [N-477](circular-cyclotron-startup.md), [N-478](circular-grey-radiation.md) |
| Dependency requirement | The measured protected core, the kinetic heat identity and the continuous grey transfer law |
| Produces | A peak-power tradeoff, two positive fluxes and a local gain including photon imports |
| Difficulty | Research. One-sided weighted translation limits on irregular boundaries and the link to measured events |
| Status | Verified in Lean for the laws and quantifiers below. Physical interpretations and extensions are identified separately. |
| Lean evidence | Default library, [ten_second_assisted](../../PlasmaLean/Design/CircularMovingGraphRelOnsetScenarios.lean), [PhotonCost.both_launches](../../PlasmaLean/Design/CircularMovingGraphRelStockMeter.lean), [ten_second_gross_light](../../PlasmaLean/Design/CircularMovingGraphRelCrossScenarios.lean) |
| Audit evidence | Circular and full declaration checks at [d7f0a0c6](https://github.com/siddhartha-gadgil/PlasmaLean/tree/d7f0a0c6), covering 50,693 and 115,274 project declarations respectively. |
| Last updated | 2026-12-28 |

An initially empty field has no photons to return to the electrons. The immediate deficit in [N-477](circular-cyclotron-startup.md) led to the paid launch in [N-478](circular-grey-radiation.md). Here the same transfer law gives a second choice. Start with no photons and provide the missing heat as it would have been absorbed. This changes a peak-power condition. The total extra energy and the initial rate have different limits.

## How much power is needed

Use the notation of N-478. The region is a protected tube in the homogeneous high-field core. In keV per initial core electron, the prescribed source function is $S=\chi k$, the emission rate is $j$, and the absorption rate is $a=j/S$. Let $q=S(0)$ and denote by $I_b$ the solution with initial intensity $b$. On each backward light ray,
$$
 I_q(t)-I_0(t)=q\exp\!\left(-\int_0^t a(s)\,ds\right).
$$
Write $\bar I$ for the angular mean and $L_b=j-a\bar I_b$ for the net energy rate entering the photon field. Keep the exhaust $X=C-L_q$ used in the funded launch. Then the [added absorbed heating rate](../../PlasmaLean/Design/CircularMovingGraphRelOnsetBoost.lean)
$$
 H=L_0-L_q=a(\bar I_q-\bar I_0)
$$
gives $X+L_0=C+H$. Only $I_0$ is present in the second experiment. The heated volume is the inner half-radius tube. The [backward-ray identity](../../PlasmaLean/Design/CircularMovingGraphRelOnsetRays.lean) uses the coefficient on the measured device.

**Compiled bounds.** With $4\leq |B|^2\leq M$ in the model units on the outer tube,
$$
 H(0,z)=j(0,z)\geq 27.6,\qquad
 0\leq H(t,z)\leq 32M e^{-t/(2\chi)},\qquad
 \int_0^t H(s,z)\,ds\leq64 M\chi .
$$
The first comparison with the measured source holds almost everywhere in the inner tube. The rates are in keV per initial core electron per second. [The exponential estimate](../../PlasmaLean/Design/CircularMovingGraphRelOnsetPrice.lean) permits arbitrarily small integrated input by increasing opacity. The peak requirement stays large. In particular this construction does not satisfy the original zero auxiliary-power allowance.

The [revised history](../../PlasmaLean/Design/CircularMovingGraphRelOnsetLedger.lean) adds the same rate to absorbed input and to the sum of net radiative loss and the change in exhaust. Hence the thermal balance is unchanged. The peak limit in watts is $10^{20}$ times the joule value of one keV times $32M$ times the volume of the heated region in cubic metres. With $64M\chi\leq0.1$, the [whole-pulse absorbed gain](../../PlasmaLean/Design/CircularMovingGraphRelOnsetGain.lean) using the literal mass defect exceeds $816.98/50.1$. This accounts for the prescribed heat exchange on the protected tube.

## The six populations and the reaction meter

Using a reference thermal stock in place of the actual distributions could miss energy in fast helium and neutrons. On the protected region [all six kinetic moments](../../PlasmaLean/Design/CircularMovingGraphRelStockKinetic.lean) sum to the material energy, including both fast species. At each time the restored measured cell agrees almost everywhere with the reference cell. [Integrating in position first](../../PlasmaLean/Design/CircularMovingGraphRelStockReadings.lean) allows the exceptional set to depend on time. The same calculation identifies the actual free–free, controlled cooling and activated event integrals when the reaction parameters are calibrated as in the experiment.

[Both launch balances](../../PlasmaLean/Design/CircularMovingGraphRelStockMeter.lean) hold in joules on the heated part of every cut at every time. On a positive cut [the counter splits](../../PlasmaLean/Design/CircularMovingGraphRelStockEvents.lean) into the events in this part and a nonnegative complementary count. The literal energy uses the central mass defect $Q$, whereas the calibrated measurement uses $17589$ keV per event.

## Why both one-way limits exist

Small signed export could arise from two individually large fluxes. For a detector $E$, one velocity $v$ and continuous nonnegative fluence $f(z)=\int_0^t I_b(u,z,v)\,du$, let
$$
 U_+(h)=(E+hv)\setminus E,\qquad U_-(h)=E\setminus(E+hv),
 \qquad g_\pm(h)=\int_{U_\pm(h)} f(z)\,dz .
$$
The [one-way theorem](../../PlasmaLean/Design/CircularMovingGraphRelCrossOneWay.lean) assumes a bounded regular detector with a linear bound on the volume of a neighborhood of its boundary. For bounded $f$, each quotient $g_\pm(h)/h$ has a finite right limit. No pointwise normal vector is needed.

Here is the argument for either sign. [A crossing in two steps](../../PlasmaLean/Design/CircularMovingGraphRelCrossSplit.lean) belongs to $U(a)$ or to $U(b)+av$. Each strip has volume $O(b)$ for a step $b$. Uniform continuity of $f$ near the boundary gives, for any $\varepsilon>0$ and sufficiently small $a+b$,
$$
 g(a+b)\leq g(a)+g(b)+\varepsilon b .
$$
Also $0\leq g(h)\leq Kh$. Write $s=nu+r$ with $0\leq r<u$. [Starting from the remainder](../../PlasmaLean/Design/CircularMovingGraphRelCrossPieces.lean) and adjoining $n$ pieces of size $u$ yields
$$
 \frac{g(s)}s\leq\frac{g(u)}u+\varepsilon+\frac{Ku}s .
$$
First take the lower limit in $u$, then the upper limit in $s$. Letting $\varepsilon$ decrease to zero proves convergence.

For the angular integral, strong measurability of the [translated detectors](../../PlasmaLean/Design/CircularMovingGraphRelCrossAngles.lean) and a direction-independent bound allow [dominated convergence](../../PlasmaLean/Design/CircularMovingGraphRelCrossIntegrate.lean). The two limits have [difference equal to the signed export](../../PlasmaLean/Design/CircularMovingGraphRelCrossSigned.lean) in N-478. Only the fluence on arbitrarily small neighborhoods of the boundary can affect either limit. Thus both readings agree with the [actual retarded formula](../../PlasmaLean/Design/CircularMovingGraphRelCrossMeasured.lean) and are independent of extensions outside the protected region.

## Charging every incident photon

Choose a reference region $D$ containing the quarter-radius tube with closure inside the half-radius tube. For $0<r\leq1$, assume the volume within distance $r$ of its boundary is at most $Ar$. Such a [control volume](../../PlasmaLean/Design/CircularMovingGraphRelStripControl.lean) exists. Denote its physical dilation by $E=c_{\rm light}\Lambda D$. For either initial condition and for each sign, [the angularly integrated flux](../../PlasmaLean/Design/CircularMovingGraphRelCrossTraffic.lean) satisfies
$$
 0\leq\frac{\Phi_\pm(t)}{|E|}
 \leq \frac{2A(32\chi+52\chi^2)t}{|D|\Lambda}.
$$
This bound on gross motion has a term linear in $\chi$. The sharper signed bound in N-478 uses cancellation of the isotropic background.

For the empty launch, charge the region $50|E|$ plus $\int_E\int_0^t H$ plus $\Phi_-(t)$, counting returning light again and giving no credit for exports. Convert to joules by the common factor above. The [exact regional balance](../../PlasmaLean/Design/CircularMovingGraphRelCrossBudget.lean) includes outgoing light with the stocks and losses. Choose $64M\chi<0.1$ and then take the size sufficiently large that the gross import per initial electron is less than $0.1-64M\chi$ throughout the pulse. The local debit per electron is then less than 50.1 keV. [The ten-second ratio](../../PlasmaLean/Design/CircularMovingGraphRelCrossGain.lean) with only reactions inside $E$ exceeds $819.9/50.1>16.365$. The contrast with the whole-pulse bound comes from using the homogeneous protected core for the numerator.

## Scope

The fixed region, coefficient and size have the order of quantifiers in [ten_second_gross_light](../../PlasmaLean/Design/CircularMovingGraphRelCrossScenarios.lean). The region is chosen first, the coefficient can then be arbitrarily small, and the size bound can depend on the coefficient. Only the local measurement of radiation is claimed. Emission is isotropic in this model. The absorption law is prescribed for the nonthermal electron distribution. The calculation changes the channel accounting along the measured trajectory. It leaves open a derived spectrum, feedback of radiation on the momentum equation, heating hardware, removal of the residual heat and a full-device radiation treatment.
