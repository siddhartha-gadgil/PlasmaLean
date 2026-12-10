# How long can a compact vessel supply the hot plasma's wall impulse?

| Field | Value |
| --- | --- |
| ID | N-266 |
| Kind | Finite-pulse kinetic and electromagnetic obstruction |
| Addresses | G-2, G-4, G-8, Q-39 |
| Depends on | N-229 and N-262 for physical size, N-246 and N-263 for weak momentum and the relativistic momentum price |
| Produces | A cumulative mass and energy return test, a radius-dependent lifetime, and an incident-power floor with no specified energy accommodation |
| Status | The spacetime and inventory reductions are manuscript proofs. Lean checks the integrated wall price, sign, bulk and endpoint bounds, and the numerical exclusions. |
| Last updated | 2026-12-10 |

**If at least 1% of incident rest mass and 1% of incident kinetic energy are removed from the plasma at the wall, a compact N-220 device cannot sustain the specified hot pressure and magnetic stress for 35 µs at 100 km major radius, or for 3.5 ns at 10 m major radius.** This finite-stock test uses no pointwise cap on the sheath electric field and no low-momentum occupation bound. Its heat conclusion changes if energetic particles return almost elastically. With only the 1% rest-mass removal, a 10 ms pulse still requires more than **600 GW/m² of gross incident kinetic power**, averaged over wall area and time, under the area and operating inputs below.

## Cumulative particle load

Fix one time interval of length \(\tau\), rest-frame vessel volume \(V\) and physical wall area \(A\). Let \(J,E_i\) be the **cumulative** incident rest mass and kinetic energy of all tracked particles over the entire wall, divided by \(V\), in \(\mathrm{kg/m^3}\) and \(\mathrm{J/m^3}\). Count repeated visits. Let \(J_r,E_r\) be corresponding returns into the plasma. The net boundary removals are \(J-J_r,E_i-E_r\); particles transmitted through a wall can remove energy without depositing all of it in the wall. A positive lower bound \(\alpha_m\) or \(\alpha_E\) on the respective removal fraction is a separate measured input. With available net rest-mass and energy budgets \(\rho_a,e_a\),

\[
 \alpha_m J\le J-J_r\le\rho_a,\qquad
 \alpha_E E_i\le E_i-E_r\le e_a .
\]

The budgets include the interval's initial stored inventory and all positive feeds, field work, and nuclear kinetic-energy release available to the tracked populations. If fusion daughters are tracked, account for their energy at birth and for their crossings consistently. Nuclear rest mass converted to released kinetic energy is charged once. If a neutron or photon is omitted, its impulse at production or reabsorption goes into the source instead of the particle-wall term. A passive local boundary or the displayed aggregate budgets ensure \(0\le J_r\le J\), \(0\le E_r\le E_i\). For the mass-only result it suffices to have \(E_r\le E_i\), allowing exact kinetic-energy return.

For any \(w>0\), a massive particle with kinetic energy \(K\) has \(|p|\le mw/2+(1/w+1/c)K\). This follows from \(p^2=2mK+(K/c)^2\) and the arithmetic–geometric mean inequality, and also holds for massless particles. Integrate **both** incoming and outgoing crossing measures. For \(X=(R-R_0)e_R+Z e_Z\), \(a=\sup_W |X|\), and full kinetic momentum flux \(\Pi\),

\[
 {1\over V}\int_0^\tau\int_{\partial W}X\cdot\Pi n\,dA\,dt
 \le a\left[wJ+2(1/w+1/c)E_i\right].                                    \tag{1}
\]

Using the integrated return inequalities here is legitimate even if the local ratios fluctuate: first bound \(|X\cdot\Pi n|\) by \(a\) times the sum of the two unsigned momentum crossings, then apply the whole-history bounds. The estimate permits tangential momentum transfer, velocity-dependent returns and different outgoing species. [Mass-shell and crossing-measure inequalities](shaped-wall-sheath-traction.md)

## A finite electromagnetic energy budget replaces a pointwise field cap

Use the stationary conducting vessel with \(B\cdot n=0\), \(E_t=0\), and \(X\cdot n\ge0\) as holds for a positive radial graph. Let \(g\) be the tracked matter plus electromagnetic momentum density and \(f_{\rm ext}\) the net force outside that accounting. The local conservation law is \(\partial_tg+\operatorname{div}T=f_{\rm ext}\). Denote volume–time averages by angle brackets and define

\[
 H=\langle\Pi_{RR}+\Pi_{ZZ}\rangle,\quad L=\langle X\cdot f_{\rm ext}\rangle,\quad
 F=2\pi R_{\min}\Phi/V,\quad \delta=\sup_W|(R-R_0)/R|.
\]

Let \(M_w^2\) be the time and surface average of the interior magnetic \(|B|^2\) with nonnegative weight \(X\cdot n\), normalized by the integral of that weight. No interior magnetic peak is needed. Assume the volume-mean combined kinetic and electromagnetic energy never exceeds \(e_*\). The toroidal kinetic stress is at most twice kinetic energy; the bending loss of each Maxwell field is at most \(\delta\) times its energy. Thus the total bending loss in pressure units is at most \(2\delta e_*\). The normal electric wall traction contributes \(-\epsilon_0|E_n|^2 X\cdot n/2\le0\) even for a charge-separated sheath. The magnetic wall contribution is at most \((1+\delta/2)M_w^2/\mu_0\), using \(\operatorname{div}X=2+(R-R_0)/R\).

If \(\langle|g|\rangle_V\le g_*\) at the two endpoints, signed storage costs at most \(2ag_*\). Combining the weak balance, \(\langle B_\phi^2\rangle\ge\langle F^2\rangle\), and (1) gives

\[
\begin{split}
 d&=H+L-2\delta e_*+
        {\langle F^2\rangle-(1+\delta/2)M_w^2\over\mu_0},\\
 \tau d&\le a\left[2g_*+wJ+2(1/w+1/c)E_i\right].                        \tag{2}
\end{split}
\]

The left side has units Pa·s. Equation (2) is also a joint gross-crossing requirement with no positive absorption fraction. Internal supported forces must enter \(L\). A measured wall field already includes forces exerted by that wall's external coils. [Weak spacetime balance and boundary conventions](shaped-wall-sheath-traction.md) · [Cut flux and open momentum ledger](shaped-wall-finite-pulse-virial.md)

## Numerical operating test

The N-229 radial enclosure gives \(a\le2.13\,10^{-9}R_0\) and \(\delta<3\,10^{-9}\). For \(R_0\le100\) km this gives \(a\le2.13\,10^{-4}\) m. Use the following **same-interval** measurements or certified bounds:

| Input | Bound |
| --- | --- |
| Kinetic transverse stress \(H\) | at least 436800 Pa |
| Whole-vessel cut flux and boundary magnetic stress | normalized flux at least 4.999 T; \(M_w\le5.05\) T |
| External force moment \(L\) | at least \(-1000\) Pa |
| Available and endpoint rest mass | \(\rho_a\le10^{-6}\,\mathrm{kg/m^3}\); endpoint mean rest density at most the same |
| Available nonrest energy \(e_a\) and stored energy \(e_*\) | each at most \(200\,\mathrm{MJ/m^3}\) |

For context, at \(5\times10^{19}\) D–T pairs per cubic metre, granting 18.4 MeV per initial pair for **complete** burn supplies less than \(148\,\mathrm{MJ/m^3}\). A closed initial charge containing at most \(20\,\mathrm{MJ/m^3}\) in field and kinetic energy can fit in the stated \(200\,\mathrm{MJ/m^3}\) budget. Independent fueling, external heating, auxiliary energy storage or further nuclear multiplication must be accounted separately. The finite-energy condition bounds a volume integral; it allows local field concentrations. The N-258/N-263 hot-profile result can supply the transverse stress on the final 10 ms before the four-percent gate if the homogeneous pressure history holds over at least 21% of this physical vessel at each time. Compactness and a homogeneous burn calculation alone do not establish this spatial premise. [Compact scale and fuel inventory](shaped-wall-coil-scale.md) · [Late-interval pressure inputs](shaped-wall-sheath-traction.md)

The bending term is at most 1.2 Pa and the field and source inputs give \(d>25700\) Pa. Price momentum at the endpoints at \(w=2\times10^7\,\mathrm{m/s}\). For mean kinetic and electromagnetic energies \(k,e_{\rm EM}\), the endpoint bound is \(w\rho/2+k/w+(k+e_{\rm EM})/c<21\ \mathrm{Pa\,s/m}\). For the same trial speed at the material, if each removal fraction is at least \(\alpha>0\), then

\[
 \alpha\big[wJ+2(1/w+1/c)E_i\big]
 \le w\rho_a+2(1/w+1/c)e_a<41.35\ \mathrm{Pa\,s/m}.
\]

With \(\alpha=0.01\) insert \(g_*<21\) and cumulative momentum price at most 4135 into (2). The resulting bound is \(\tau<3.5\times10^{-10}R_0\) seconds for \(R_0\) in metres. At \(R_0\le100\) km, any 10 ms hot interval instead forces **at least one of the actual net mass or kinetic-energy removal fractions below \(3.5\times10^{-5}\)** under the declared budgets. The two removal fractions can be different.

For an incident power bound independent of energy accommodation, keep only \(\alpha_m\ge0.01\). Let \(\bar Q=E_iV/(A\tau)\) be the full area–time mean incident power per square metre. For sufficiently weak shaping the actual physical wall has \(a A/V\le3\): the radial graphs converge in the cell's physical \(C^1\) norm to the round tube, for which the ratio is 2. Otherwise measure this ratio. With \(w=2.99\times10^8\,\mathrm{m/s}\), \(J\le10^{-4}\,\mathrm{kg/m^3}\) and \(c>2.99\times10^8\,\mathrm{m/s}\), (2) yields

\[
 25700\tau\le a(29900+42)+{12\over 2.99\times10^8}\bar Q\,\tau .
\]

For \(\tau\ge0.010\) s this requires \(\bar Q>6\times10^{11}\,\mathrm{W/m^2}\). Gross incident kinetic power, net energy removed from the device and heat deposited in the material are three different observables.

## What partial reflection guarantees

There is an exact limitation even on the actual shaped geometry. Fill a conducting solid torus with spatially uniform isotropic, charge-neutral species distributions supported on smooth positive-momentum shells, take \(E=0\) and a true static vacuum guide. Magnetic rotation preserves each distribution and the current vanishes. Define the material to reflect specularly at occupied kinetic energies and to absorb with positive probability on an unoccupied, lower-energy band. This solves collisionless kinetic transport with that material, has strictly positive isotropic pressure up to the boundary and deposits zero kinetic heat for all time. The incident kinetic power and particle traction are both positive. It is a nonreacting witness to the logical gap between a partially reflecting material law and a positive net removal fraction on the **occupied** crossings. Ideal specular return is the limiting case. For a reacting pulse, the actual time-dependent populations must determine the removal budgets used in (2).

The occupied flux can also have strictly positive absorption with arbitrarily small deposited energy on any fixed interval. Add a collisionless neutral tracer of initial density \(\varepsilon>0\) with momenta in the absorbing band and set absorption there to one. It streams to the wall, carries no Maxwell charge or current and leaves the charged solution unchanged. Initial tracer positions near the wall with outward velocities give positive absorption before the end of the interval. Its entire deposited kinetic energy is bounded by the initial tracer energy, proportional to \(\varepsilon\). This example has both actual reflected and actual absorbed particles. It uses neither fusion nor a positive lower bound on the removal fraction independent of \(\varepsilon\).

The Lean module verifies the field-energy correction, the wall-spacetime integral, aggregate return reduction, signed integration in time and the numerical tests in **bulk_energy_floor**, **wall_impulse**, **aggregate_return**, **momentum_over_interval**, **necessary_impulse**, **compact_demand**, **endpoint_price**, **finite_stock_price**, **compact_lifetime**, **scaled_lifetime**, **ten_millisecond_retention** and **incident_power_floor**. The weak spatial momentum identity and the common geometry, flux and inventory inputs are supplied physical conditions. [Lean source](../../PlasmaLean/Design/CompactWallLoad.lean)
