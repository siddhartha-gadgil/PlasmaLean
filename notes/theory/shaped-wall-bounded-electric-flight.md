# Electric work allowed on the buffer's first flight to the material

| Field | Value |
| --- | --- |
| ID | N-410 |
| Kind | Direction and energy comparison, exceptional trajectories and finite-duration exclusion |
| Addresses | G-1, G-2, G-8, G-10, Q-39 |
| Depends on | N-275 accepted reaction and characteristic laws, N-285 peak wall contract, N-404 controlled radial buffer, N-407 outward trace, N-408 duration/overlap test, N-409 optional moderate-energy tail |
| Requires | The measured radial outward D/e trace and regular covered normal tube specified below. Fields may vary in time and direction. The longer-gate comparison uses actual charged incidence, positive gains and the indicated flight survival. The all-duration conclusion also requires the same short-gate absorbed-energy account as N-408. |
| Produces | A 350 m wall-layer exclusion for peak fields of 100 MV/m or a measured electric impulse budget, with no condition on the current in the layer. It quantifies the exception allowance, the failing four-microsecond prefix and the minimum effective emitting area. |
| Status | The Lorentz, trace and incidence reductions are manuscript proofs. Lean checks the SI bounds, retained energy, angle and distance estimates, and rejections of the nominal and variable-duration pulse predicates. |
| Last updated | 11 December 2026 |

The N-404 high-energy radial buffer still fails behind a 350 m wall layer when the layer's electric field reaches **100 MV/m**. A stronger version allows arbitrarily high peaks on a counted trajectory provided its integrated field magnitude during the stopped flight is at most **200 V s/m**. At unit relaxation, two microseconds of departures through the full inner surface supply over **565000 J/m²** at the material by four microseconds. The permitted prefix is **0.0024 J/m²**. The result uses the actual outward buffer trace at the edge of the layer. Its interior pressure alone does not determine that trace. [Controlled buffer](shaped-wall-full-buffer-tracking.md) · [Radial departure cone and area budget](shaped-wall-buffer-transmission.md)

## Direction, work and nuclear survival

Keep the N-407 regular parallel surfaces \(d=0,L\), with inward signed distance \(d\), \(0<L\le350\) m, \(\|\nabla^2d\|_{\rm op}\le10^{-4}\ {\rm m^{-1}}\) and \(|B|\le5.2\) T throughout each connecting flight. Write \(n=-\nabla d,\ \omega=p/|p|\) and select departures at \(d=L\) with \(n\cdot\omega\ge0.8\) from the outgoing tagged D/e shell. Its launch momentum \(r\ge M\ge1000m_Tc\) and launch kinetic energy \(K_{\rm dep}\ge0.999rc\). Stop at the first material hit, first return to the launch surface, or \(\tau=2\,\mu{\rm s}\). The estimates apply to ordinary relativistic Lorentz characteristics with physical boundary traces; time-dependent fields need the usual characteristic transport and phase-volume identification. No Ampère condition or zero current in the layer is required.

On the stopped segment require \(\int |E(x(s),s)|\,ds\le200\ {\rm V\,s/m}\), automatically true for \(|E|\le10^8\) V/m. The Lorentz equations imply
\[
 \left|\frac{d|p|}{ds}\right|\le e|E|,\qquad
 \left|\frac{dK}{ds}\right|\le ec|E|,\qquad
 |\dot\omega|\le e(|E|+c|B|)/|p|.
\]
With \(e<1.603\times10^{-19}\) C and \(m_T>5.00\times10^{-27}\) kg, the maximal electric impulse is below \(0.0214M\). Throughout the trajectory \(|p|>0.978M\), speed exceeds \(0.999c\), and \(K\ge0.978K_{\rm dep}\) since the work loss is below \(0.0214rc\). The deuterons retain at least 977 rest energies of kinetic energy, well above the 200 keV incident cutoff. The selected fusion channel therefore cannot consume any unrefreshed tagged deuteron, regardless of other fuel in the layer. Tagged electrons have no fusion sink. [Channel and physical kinetics](shaped-wall-causal-burn.md)

For the pointwise peak bound the change rate of \(\omega\cdot n\) is at most \(e(10^8+c\,5.2)/(0.978M)+c\,10^{-4}<212000\ {\rm s^{-1}}\). Thus the outward projection remains above 0.375. A flight lasting \(\tau\) would advance more than \(0.999c(0.8\tau-212000\tau^2/2)>352\) m outward.

For the integrated-field alternative the impulse can arrive at the very beginning. Compare the spherical angles of the unit momentum and normal instead. Their combined angular path length through elapsed time \(s\) is at most \(\theta=0.023+201000s\). The first term bounds \(e\int |E|/(0.978M)\), and the second bounds the accumulated magnetic turning and change of normal along the physical trajectory. Hence \(\theta\le0.425\) and the outward projection is at least
\[
 \cos(\arccos(0.8)+\theta)
 \ge0.8-0.6\theta-\theta^2/2
 \ge0.8-0.8125\theta>0.45 .
\]
Integrating this last affine bound gives an outward advance exceeding
\[
 0.999c[(0.8-0.8125\cdot0.023)\tau-0.8125\cdot201000\,\tau^2/2]
 >370\ {\rm m}
\]
if a material crossing has not yet occurred. Positivity of the projection prevents return to the emitting surface, and regularity of the tube prevents a different exit. Each qualified particle hits transversely before \(\tau\). These inequalities need the field and curvature bounds only along the stopped branch within the actual tube.

## How many emitted particles must evade that comparison?

Use the N-407 lower tagged pressure \(3845\) Pa and cone energy flux \(Q_{\rm out}\ge3(0.09)(0.999c)(3845)\) on the emitting part. If its normal footpoints cover a fraction \(\eta\) of material area \(A_W\), its physical area factor is at least \((1-350\times10^{-4})^2>0.93\). Define \(g\in[0,1]\) as the fraction of the actual tagged **launch energy flux** on that emitting region satisfying the stopped-path conditions. Define \(s_g\) on the same normalized measure by integrating the indicator of the good trajectories times their unrefreshed survival. Each time window uses its own measured fractions. Under unit-rate relaxation \(s_g\ge0.999g\). Departures outside the selected cone or outside the covered surface have no role in this normalization.

The time-dependent Lorentz flow preserves phase volume, since \(v=\nabla_pK\), and the momentum divergence of \(E+v\times B\) vanishes. The transverse first-hit map therefore transports \(|v\cdot n_{\rm in}|\,dA_{\rm in}\,dt\,d^3p\) to the actual incidence-flux measure at the material. Strict outward progress gives a unique previous tagged launch on that segment. Kinetic energy on arrival is measured at the transformed momentum and retains at least the factor 0.978. Other populations and ordinary positive gains only add gross incidence. This comparison permits nonuniform landing spots, changing fields, and arbitrary hidden populations. [First-hit counting](shaped-wall-emitted-wall-returns.md)

For the 1.5 s gate count departures through \(1.5-\tau\). Per unit **whole material area**, the incoming energy is at least \((0.978)(4.33\times10^{11})\eta s_g\ {\rm J/m^2}\). The measured instantaneous spatial peak dominates the area mean, so the 900 J/m² allowance requires \(\eta s_g<2.13\times10^{-9}\). At unit relaxation, **\(\eta g<2.14\times10^{-9}\)**. In particular, under full coverage fewer than this fraction of tagged departing energy can follow paths meeting the field/curvature bounds in any qualifying pulse.

For departures in the first \(2\,\mu{\rm s}\), the same comparison at unit rate gives
\[
 H(4\,\mu{\rm s})\ \ge\
 \eta g(0.978)(0.999)(0.93)(2\times10^{-6})Q_{\rm out}
 \ \ge\ 565000\,\eta g\ {\rm J/m^2}.
\]
Thus **\(\eta g\ge4.25\times10^{-9}\)** rejects every gate reaching four microseconds under the native 600 W/m² interval limit. For a shorter gate on that same device, use the N-408 absorbed-gain requirement of at least unity and its measured startup and fuel overlap. Charging at least 90 keV per initially counted hot pair, whole-device overlap at most \(6\times10^{22}\ {\rm m^{-3}}\) per such pair in its declared time average, microscopic rate at most \(1.8\times10^{-21}\ {\rm m^3/s}\), and release at most 17600 keV per birth give gain at most \(0.08448\) within four microseconds. Together the tests reject **every positive gate duration** under those inputs. The field bounds concern the transition traversed by the measured particles; they do not establish that an electrically driven inner buffer retains the assumed radial trace. [Short-gate energy ledger](shaped-wall-buffer-gain-duration.md) · [Native Lean exclusions](../../PlasmaLean/Design/BoundedElectricFlight.lean)

Under the alternative whole-gate **space-time mean** wall rule, \(\eta g\ge0.0016\) on the early departures supplies at least 904 J/m² by four microseconds. This exceeds the full allowance \(600T\le900\) J/m² on every horizon from four microseconds through 1.5 s, even with arbitrarily large short spikes. The same independent gain ledger rejects the shorter horizons. [Whole-gate mean theorem](../../PlasmaLean/Design/BufferGainDuration.lean)

## A lower-energy comparison at 120 μm

A different radial D/e buffer can use a measured pressure above 26500 Pa in particles with initial \(\gamma\ge1.8\), as derived in N-409 under its conserved-energy and later-pressure hypotheses. For \(|E|\le10^8\) V/m over 1 ps, the electric impulse divided by \(mc\) and work divided by \(mc^2\) are below 0.059 for both species. Hence \(|p|>1.43mc,\ \gamma>1.74,\ |v|>0.81c\), and \(K_{\rm hit}>0.925K_{\rm dep}\). The D cutoff still precludes reaction loss. At \(|B|\le5.2\) T and \(\kappa\le100\ {\rm m^{-1}}\), the outward projection changes at rate at most \(e|E|/|p|+e|B|/(\gamma m)+c\kappa<6\times10^{11}\ {\rm s^{-1}}\). The 0.8 cone travels over \(0.81c(0.8-0.30)\times10^{-12}>120\) μm if it has not yet hit. The launch ratio \(K_{\rm dep}/|p_{\rm dep}|>0.53c\), true area factor \(>0.97\), and unit-rate survival \(>0.999\) give over **1 J/m² by 2 ps** from 1 ps of full-area departures. The allowed prefix is \(1.2\times10^{-9}\ {\rm J/m^2}\). This second test uses its own measured radial tail and a separate thinner layer. [Conservative pressure-tail bound](shaped-wall-buffer-energy-defect.md)
