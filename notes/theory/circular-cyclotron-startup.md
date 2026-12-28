# Cyclotron power and radiation at startup

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-477` |
| Title | Cyclotron power and radiation at startup |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-44` |
| Depends on | [N-475](circular-ten-second-device.md), [N-476](circular-measured-transport.md) |
| Dependency requirement | The homogeneous electron law, its energy book and the protected high-field tube in the measured pulse |
| Produces | A conditional cooling test on the actual SI electron phase and an obstruction to an initially empty radiation field |
| Difficulty | Research. The local pitch average must be derived from the measured distribution and compared to an energy law holding only almost everywhere. |
| Status | Verified in Lean for the laws and quantifiers below. Physical interpretations and extensions are identified separately. |
| Lean evidence | Default library, [ten_second_gyro_test](../../PlasmaLean/Design/CircularMovingGraphRelGyroScenarios.lean), [Record.dark](../../PlasmaLean/Design/CircularMovingGraphRelPhotonDark.lean) |
| Audit evidence | Circular and full declaration checks at [13cce11a](https://github.com/siddhartha-gadgil/PlasmaLean/tree/13cce11a), covering 48,114 and 112,695 project declarations respectively. |
| Last updated | 2026-12-28 |

## Why a second radiation calculation matters

The gain theorem in [N-475](circular-ten-second-device.md) uses the specified free–free loss and a controllable distributed heat sink. [N-476](circular-measured-transport.md) makes a measured current ratio small by allowing very large magnetic fields. What would happen if the **same electron distribution** also emitted cyclotron radiation and only the controllable sink could be reduced?

A new constraint appears immediately after launch. At fields above two tesla, the pulse needs a positive return of power from the photon field or extra heating to maintain its prescribed stocks. The proof applies on a positive-volume subset of a family of constructed devices. It leaves open a different trajectory or a different choice of device.

## Physical assumptions and prior work

We adopt the **classical single-electron power law** as an additional model assumption. [Condon and Ransom, Essential Radio Astronomy, §5.2, equations 5.37–5.42](https://www.cv.nrao.edu/~sransom/web/Ch5.html) give the pitch-angle dependence and its isotropic average. We use [CODATA 2022](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) central values for the Thomson cross section and vacuum permittivity. The [unit conversion](../../PlasmaLean/Design/CircularMovingGraphRelGyroPower.lean) treats the selected decimal inputs as exact parameters. The algebraic family permits arbitrarily large fields. The classical formula has no claim to validity at every such field.

Gross emission and net energy loss differ in the presence of absorption. [Albajar, Bornatici and Engelmann, Nuclear Fusion 42 (2002), 670, DOI 10.1088/0029-5515/42/6/305](https://iopscience.iop.org/article/10.1088/0029-5515/42/6/305) analyze nonlocal transfer, including reabsorption and wall reflectivity, in a different geometry and closure. [N-261](shaped-wall-radiative-pulse.md) tests first scattering on a known electron column. A bound on the chance of scattering supplies no lower bound on heat returned locally. These are motivations for a time-dependent test. We use no escape fraction or absorption coefficient inferred from those studies.

## From electron momentum to gross power

**Compiled Lean result, conditional on the stated classical law.** At position $z$ and time $t$ in the quiet core, let $p$ denote momentum in keV/$c$, $m$ the electron rest energy in keV and $k$ the kinetic energy. Let $B$ be the SI field in tesla. For the per-electron momentum law,
$$
 j(t,z)=\frac{3C_*}{2m^2}\mathbb E_t\,|B\times p|^2,\qquad
 C_*=\frac{2\sigma_T\epsilon_0 c^3}{3 E_{\rm keV}}\in[66,66.1].
$$
Here $E_{\rm keV}$ is the energy in joules of one keV. [Rotational invariance](../../PlasmaLean/Design/CircularMovingGraphRelGyroPitch.lean) makes the mean squared component parallel to a unit vector one third of the full second moment. Together with $|p|^2=k(2m+k)$ this yields
$$
 j(t,z)=g(t)|B|^2,\qquad
 g(t)=C_*\,\mathbb E_t[k(2m+k)/m^2].
$$
The [pitch-dependent integral](../../PlasmaLean/Design/CircularMovingGraphRelGyroSingle.lean) is evaluated on the calibrated radial windows. The [spatial identity](../../PlasmaLean/Design/CircularMovingGraphRelGyroRecord.lean) holds for almost every position at each time after dividing the measured SI phase by the initial density $10^{20}\ {\rm m}^{-3}$. It needs no Maxwellian assumption.

Write $P(k)=k(2m+k)/(2(m+k))$. The window $0\le k\le55$ gives the upper bound using $k(2m+k)=2(m+k)P(k)$. For the lower bound, $0\le P(k)\le k$ and $(P(k)-u)^2\ge0$ give
$$
 k(2m+k)\ \ge\ 2((m+2u)P(k)-u^2).
$$
Taking $u$ to be a certified lower bound on the mean pressure moment yields the [rate estimates](../../PlasmaLean/Design/CircularMovingGraphRelGyroEmission.lean)
$$
 4.45\le g(t)\le8.65,\qquad g(0)\ge6.9 .
$$
The units of $g$ are keV per initial electron per second per tesla squared. The available [controllable cooling](../../PlasmaLean/Design/CircularMovingGraphRelGyroCooling.lean) satisfies $C(t)>8.81$ and $C(0)<25.52$ in keV per initial electron per second.

## What can fit the old energy law

**Compiled Lean result.** Extra net loss $L$, replacement exhaust $X\ge0$ and additional heat $H$ preserve the thermal history only if $H=L+X-C$. This follows by [uniqueness of the derivative](../../PlasmaLean/Design/CircularMovingGraphRelGyroBook.lean) with the same free–free loss, fuel and alpha histories. Take $L=fj$ for an effective local escaping fraction $f$.

* If $f$ is continuous and $0\le f|B|^2\le1$, setting $X=C-L$ leaves more than 0.16 keV/s per electron. The same neutron and thermal prefix identities hold, including on every partial interval from launch. The choice $f=1/(1+|B|^2)$ is an algebraic witness at each fixed field.
* If $f|B|^2\ge3.7$, the additional heat must exceed 0.01 keV/s per electron on an [initial time window](../../PlasmaLean/Design/CircularMovingGraphRelGyroWindow.lean) wherever the inequality and the balance hold. Indeed $3.7\cdot6.9=25.53$ and the initial inequalities are strict in the needed direction. For $|B|>2$ and full escape this lower bound improves to $0.01+4.45(4-3.7)=1.345$.

The two tests are sufficient conditions. The gap between them is unresolved by these estimates. A feasible energy split does not supply the corresponding microscopic photon and collision dynamics.

## A spatial test on the same device

**Compiled Lean result.** [The combined theorem](../../PlasmaLean/Design/CircularMovingGraphRelGyroScenarios.lean) fixes the permittivity to the stated vacuum value. At any requested relative conduction tolerance $\eta>0$, its device has a positive-volume tube with field exceeding 2 T throughout the pulse. Every [tested realization](../../PlasmaLean/Design/CircularMovingGraphRelGyroTested.lean) retains the calibrated gain in the original model and the transport controls on the two magnetic surfaces. If one adds transparent cyclotron loss while keeping the stocks unchanged, no nonnegative exhaust can support the same law there without extra heating, even up to null sets in time and space.

There is also a [mean power bound](../../PlasmaLean/Design/CircularMovingGraphRelGyroBall.lean) on a ball whose reference radius is fixed before $\eta$. The [harmonic mean-value argument](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticHarmonic.lean) from Tau Ceti and the [sufficient tuning criterion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticCost.lean) imply
$$
 \langle j\rangle_{\rm ball}>4.45\,(3 C_{\rm field}/(2\eta))^2 .
$$
The constant $C_{\rm field}$ is positive for the selected family. The power bound applies to this choice of tuning. The open tube supporting a pointwise bound may shrink in reference coordinates as $\eta$ varies.

## Why merely delaying the escape is insufficient

**Compiled Lean result.** Allow a general power $D(t,z)$ returned from photons. On the high-field tube, [the startup condition](../../PlasmaLean/Design/CircularMovingGraphRelPhotonStartup.lean) is $D+H>1.345$ almost everywhere in position at every sufficiently early positive time where the balance applies. It follows [by spatial integration](../../PlasmaLean/Design/CircularMovingGraphRelPhotonEmpty.lean) that the integral of $D+H$ over the tube cannot tend to zero from the right if the law holds at almost every time.

The [empty initial field test](../../PlasmaLean/Design/CircularMovingGraphRelPhotonDark.lean) allows any measure space of ray labels $\xi$ and velocities $|v_\xi|\le c_{\rm light}$. Normalize the emitted power with the [continuous spatial representative](../../PlasmaLean/Design/CircularMovingGraphRelPhotonSource.lean) on the core. The return has the form
$$
 D(t,z)=\int_\xi\int_0^t K(t,s,z,\xi)\,j(s,z-(t-s)v_\xi)\,ds\,d\nu(\xi).
$$
There is no term for photons already present. Assume $|K|\le k(\xi)$ with $k$ integrable. A smaller ball inside the open tube has early backward cones contained in a larger ball with $|j|\le J$. Thus [the return bound](../../PlasmaLean/Design/CircularMovingGraphRelPhotonRays.lean) is $|D|\le t J\int k\,d\nu$. On some open interval this is below 0.345. Even allowing $H\le1$ leaves an incompatible energy law. No uniform duration of this deficit over arbitrarily large kernels is asserted.

### Status of Q-44

Can the pulse support a transfer equation with a nonzero initial photon distribution at a cost included in the initial energy, or can it accommodate a brief change of the thermal trajectory? The obstruction assumes the original trajectory and an initially empty, integrably bounded ray representation. It makes no claim about singular instantaneous responses, general scattering, an externally illuminated plasma or nonlinear stability.

[N-478](circular-grey-radiation.md) constructs a field with nonzero initial energy on the protected tube. It charges that stock and verifies the heat balance for a freely chosen grey absorption law. The question about a physically derived coefficient remains open.
