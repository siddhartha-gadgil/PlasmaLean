# Charging the initial light and measuring its escape

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-478` |
| Title | Charging the initial light and measuring its escape |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-44` |
| Depends on | [N-475](circular-ten-second-device.md), [N-477](circular-cyclotron-startup.md) |
| Dependency requirement | The measured high-field family, the pressure-matched reference pulse, and the classical gross emission benchmark |
| Produces | An explicit conditional grey radiation field, its energy charge and signed transport on the protected tube |
| Difficulty | Research. Retarded radiation with continuous coefficients and weak spatial measurements |
| Status | Verified in Lean for the laws and quantifiers below. Physical interpretations and extensions are identified separately. |
| Lean evidence | Default library, [ten_second_grey](../../PlasmaLean/Design/CircularMovingGraphRelGreyScenarios.lean), [Record.radiation_history](../../PlasmaLean/Design/CircularMovingGraphRelFluxHistory.lean), [Record.radiation_export](../../PlasmaLean/Design/CircularMovingGraphRelStripHistory.lean) |
| Audit evidence | Circular and full declaration checks at [dae02717](https://github.com/siddhartha-gadgil/PlasmaLean/tree/dae02717), covering 49,253 and 113,834 project declarations respectively. |
| Last updated | 2026-12-28 |

## Can reabsorption cover the initial deficit?

**Yes in a specified grey transfer model, on an interior volume.** The [empty-start obstruction](circular-cyclotron-startup.md) used zero initial radiation. On the same family of high-field devices, give the photon field a small, paid energy at launch. The returning power then covers the entire gross loss at time zero. One absorption law gives small signed net exchange throughout the ten seconds. Charging the stock in addition to all the previous preparation costs gives a calibrated absorbed-gain lower bound of $816.98/50.1>16.30698$.

The existence result uses the freedom to choose an absorption rate. The [underlying kinetic equation](circular-momentum-tail.md) still uses the specified material controller. The new terms partition its heat budget. A collision operator that transfers angular momentum and energy between the measured particles and photons remains open.

## Assumptions on the radiation

All energies here are in keV per initial core electron, rates in keV per initial core electron per second and positions in metres. Give directions $n$ the uniform probability measure on the sphere and put $v=c_{\rm light} n$. Let $k(t)$ be the reference mean kinetic energy of the electrons and $j(t,z)=g(t)|B(t,z)|^2$ the gross emission from N-477. The following are **model choices**. We assign the total power uniformly in direction and use a single frequency-integrated field, no scattering and a constant coefficient $\chi>0$. The local source function, absorption rate and initial stock are
$$
 S(t)=\chi k(t),\qquad a(t,z)=j(t,z)/S(t),\qquad q=S(0).
$$
The relation between emission and absorption in thermal transfer and the linear temperature dependence of Rayleigh–Jeans brightness motivate testing this form. See [Condon and Ransom, Chapter 2](https://www.cv.nrao.edu/~sransom/web/Ch2.html). Our electron distributions are nonthermal. No thermodynamic identity determines $a$ or $\chi$ here. Even for a Maxwellian magnetized plasma the absorption depends on direction and polarization, as in [Albajar, Bertelli, Bornatici and Engelmann (2007)](https://iopscience.iop.org/article/10.1088/0741-3335/49/1/002).

## A solution on the measured device

**Compiled Lean result.** Write $T_\rho$ for the full high-field axis tube in physical space, with $\rho$ the reference width. The field is stationary on it. A [continuous extension](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionMagneticEnvelope.lean) $G$ of the squared field lies between $4$ and a finite cap $M$. Its reference shape and cap work uniformly for the selected device once the scale is sufficiently large. Each backward ray from $T_{\rho/2}$ stays inside $T_\rho$ for the whole pulse. Thus the cost covers the whole outer tube, and the energy law below applies inside the inner tube. The [retarded formula](../../PlasmaLean/Design/CircularMovingGraphRelGreyLocal.lean) there uses only the measured field and $q$ on the outer tube.

Along a ray $z(s)=z_0+sv$, suppress its argument in $a,j$ and write $D(s)=\int_0^s a$. The [transfer law and solution](../../PlasmaLean/Design/CircularMovingGraphRelGreyTransport.lean) are
$$
 I'=j-aI,\qquad I(t)=e^{-D(t)}\left(q+\int_0^t e^{D(s)}j(s)\,ds\right).
$$
Here $I$ is energy per unit solid-angle probability in the stated per-electron normalization. The [kinetic estimates](../../PlasmaLean/Design/CircularMovingGraphRelGreyKinetic.lean) give $16.74<k<31.65$ and $|k'|\le26$. The [opacity bounds](../../PlasmaLean/Design/CircularMovingGraphRelGreyMedium.lean) yield $1/(2\chi)\le a\le M/\chi$. With $Y=I-S$ one has $Y'=-aY-S'$ and $Y(0)=0$. At the endpoints of the interval $[-52\chi^2,52\chi^2]$ the derivative points inward or vanishes. The [integrating factor proof](../../PlasmaLean/Design/CircularMovingGraphRelGreyTrack.lean) gives
$$
 I>0,\qquad |I-S|\le52\chi^2,\qquad
 |L|=\left|j-a\int I\,dn\right|\le52M\chi .
$$

Choose $\chi$ before selecting the scale, finite list of settings, observer or allowed perturbations. We may require $32\chi$ and $52M\chi$ to lie below any given positive tolerances. With both at most $0.1$ in their respective units, [the thermal balance](../../PlasmaLean/Design/CircularMovingGraphRelGreyExchange.lean) holds with returning power $a\int I\,dn$, no added heating and residual cooling $C-L>8.71$. Free–free radiation plus $L$ remains above $0.8$. The same records still fail the zero-inventory test of N-477.

## Where does the energy go?

**Compiled Lean result.** For fixed direction, the time integral $F_v(z)=\int_0^t I(s,z,v)\,ds$ has a [directional derivative](../../PlasmaLean/Design/CircularMovingGraphRelFluxDirectional.lean) even for continuous coefficients. Split a displacement into a shift of the two endpoints of the time interval and the remaining change along a ray. Then
$$
 \partial_v F_v(z)=\int_0^t (j-a I)(s,z,v)\,ds + I(0,z,v)-I(t,z,v).
$$

For a bounded measurable $E\subseteq T_{\rho/2}$, take $U_E(t)=\int_E\int I(t,z,v)\,dn\,dz$. Integrating the derivative over directions and $E$ gives the signed net export $\Phi_E(t)$. It is also a [boundary measurement](../../PlasmaLean/Design/CircularMovingGraphRelFluxOutward.lean). In each direction integrate $F_v$ on $(E+hv)\setminus E$ and subtract its integral on $E\setminus(E+hv)$. Average in direction, divide by $h$ and let $h\to0$. The [result](../../PlasmaLean/Design/CircularMovingGraphRelFluxVolume.lean) is
$$
 U_E(t)+\Phi_E(t)=q|E|+\int_E\int_0^t L(s,z)\,ds\,dz .
$$
The [actual ray values](../../PlasmaLean/Design/CircularMovingGraphRelFluxPhysical.lean) suffice to determine this limit. Adding the residual cooling $C-L$ cancels the last term. With the material energy of the homogeneous reference, the [resulting identity](../../PlasmaLean/Design/CircularMovingGraphRelFluxHistory.lean) includes the initial photons exactly once for every partial pulse.

The signed export has an additional small factor. Choose a regular reference cut $D$ containing the whole quarter-radius tube with closure in the half-radius tube. Let $A$ bound the volume of its two-sided boundary layer divided by thickness, for thicknesses from zero to one. Set $E=c_{\rm light}\Lambda D$. The spatially constant part $\int_0^t S$ cancels from the two strip integrals. The remaining integrand has magnitude at most $52\chi^2t$ and the boundary constant scales as area. The [net export estimate](../../PlasmaLean/Design/CircularMovingGraphRelStripHistory.lean) is
$$
 \frac{|\Phi_E(t)|}{|E|}\le
 \frac{208 A\chi^2t}{|D|\Lambda}.
$$
Thus even for fixed $\chi$ the net radiative transport per initial electron can be arbitrarily small on a growing control volume. The estimate leaves the total outward and inward traffic separately unconstrained.

## Paying for the initial field

**Compiled Lean result.** On each cut the [photon debit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostRecord.lean) equals the stock in its intersection with the outer tube. For the full cut it is $10^{20} E_{\rm keV} q |T_\rho|$ joules. Here $E_{\rm keV}$ is one keV in joules. The [six-species check](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostProducts.lean) includes perturbations in the interface collars.

* Keep all previous losses. The [positive surcharge](../../PlasmaLean/Design/CircularMovingGraphRelGreyStock.lean) changes the denominator of the absorbed gain. The initial charge per measured electron is at most $50.1$ keV. The [revised performance proof](../../PlasmaLean/Design/CircularMovingGraphRelSpatialPhotonCostPerformance.lean) retains the sixteenfold target.
* Keep the $50$ keV budget. Subtract the photons from the previously assigned preparation loss, leaving at least $0.584$ keV per initial electron. The original denominator and gain bound then apply. This convention needs a different allocation of the preparation losses.

## What remains open in Q-44

A small enough $\chi$ makes the absorption arbitrarily rapid. A measured spectrum, a specified frequency band or a kinetic derivation can prevent that choice. The proof covers a positive-volume interior and gives no bound on the physical field needed to prepare the photons. Extending the transport law through the other pressure region and the moving interface layers, coupling it to the full momentum equation and demonstrating the residual heat sink remain open problems.

[N-480](circular-incident-light.md) gives the empty launch under a raised auxiliary cap, identifies the material stocks from the six measured distributions and controls both directions of transport separately.
