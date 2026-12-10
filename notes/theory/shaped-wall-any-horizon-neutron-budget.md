# A whole-cycle neutron bound independent of burn duration and burn fraction

| Field | Value |
|---|---|
| ID | N-259 |
| Kind | Conditional exclusion of intact-neutron gain at every stopping time |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-242, N-247, N-256, N-257 |
| Dependency requirement | The causal protected core, spatially homogeneous birth law there, an unreplenished fuel inventory and a microscopic or energy-weighted reaction-rate bound |
| Produces | An energy-volume inequality that permits nonthermal angular populations, changing collision laws and time- or burn-triggered shutdown |
| Status | The physical first-exit argument uses N-247. Lean checks the energy-weighted measure inequality, elimination of the horizon and global startup exclusion. A rational checker certifies the microscopic bound used in the numerical specialization. |
| Last updated | 10 December 2026 |

**For the accepted D–T reaction law and the original density, any positive operating horizon fails to repay a 90 keV startup from intact neutrons if at least 99.73% of the loaded inventory is protected by the light-travel-distance construction.** This includes stopping at any selected burn fraction, and permits unlimited time afterwards to collect those neutrons. The exclusion applies even if every permissible edge fuel pair reacts and a perfect collector covers the hot plateau boundary. It requires a sufficiently large protected share at the particular horizon chosen. It does not require a specific collision frequency, temperature history, magnetic symmetry or alpha-scattering law.

## The rate and path-length factors cancel

Write \(N_0\) for the initially loaded pair inventory, \(n_0\) for the initial plateau density of each fuel and \(V_0=N_0/n_0\). The deep birth volume has measure \(fV_0\), where \(0<f\le1\), and lies at distance at least \(cT\) from the boundary of the hot plateau of volume at most \(V_0\). Assume its space-homogeneous D and T densities do not exceed \(n_0\). Let \(b\) be the deep event count up to \(T\) divided by \(n_0 fV_0\), so its total events per initial pair are \(fb\).

If \(\sigma v_{\rm M}\le K_*\) on every eligible pair, normalize the D–T pair law or use its density directly to obtain \(b\le n_0K_*T\). Let every birth have neutron kinetic energy at most \(E_*\) and free decay length at most \(cL_*\), with \(L_*\) in seconds. N-247's two-ended line integral gives the following bound on the fraction \(F\) of deep-born neutrons that reach the plateau boundary intact:
\[
   2T f F\le L_*(1-f).
\]
Each energy and direction bin obeys the bound separately. This only requires spatial uniformity within a bin. Collisions *of the charged species* may alter the angular or speed distributions during the pulse. Propagation of the neutrons until exit is ballistic with free decay. Inside scattering or secondary multiplication requires a new energy transport law. [First-flight proof](shaped-wall-neutron-escape-area.md)

The deep contribution in units of \(E_*\) is at most \(bfF\), hence at most \(n_0K_*L_*(1-f)/2\). In the closed homogeneous construction \((1-b)f\) initial-pair equivalents of fuel remain inside at shutdown and \(bf\) events have already occurred there. Counting only events born through shutdown, the edge can therefore contribute at most \(1-f\) further events per initial pair. All credited intact energy is bounded by
\[
    E_* (1-f)\bigl(1+n_0K_* L_*/2\bigr)
\]
per initially loaded pair. The particular starting concentrations, fuel-inventory balance and charged-species stopping criterion matter. Allowing additional fuel or additional reactions after the deadline changes the ledger.

For the smooth channel of N-256, the CM acceptance vanishes outside \((8,90)\) keV and each occupied incoming classical momentum energy is at most 200 keV. The 680 exact panels used for the uniform thermal upper bound also certify \(\sigma v_{\rm M}<17.831\times10^{-22}\ {\rm m^3/s}\) pointwise on this entire accepted set. The panel calculation bounds the relativistic incident flux and evaluates the Bosch–Hale fit on an enclosing CM-energy interval. Here that upper bound is used **before** integration against a thermal distribution. With \(n_0=5\times10^{19}\ {\rm m^{-3}}\), use the looser \(n_0K_*\le0.09\ {\rm s^{-1}}\). Incoming kinetic energy plus nuclear release is less than 18 MeV, so \(E_*=18\) MeV is conservative in every emission direction. A rest-frame neutron lifetime of at most 900 seconds gives \(L_*=180\) seconds as in N-256. [Thermal kinematics and cutoffs](shaped-wall-collisional-thermal-burn.md) · [Run the certified response calculation](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/closed_collisional_burn.py)

At a heating-efficiency times electrical-conversion efficiency of at most 0.20, the resulting income on the absorbed-startup basis is at most \(32760(1-f)\) keV. For \(f\ge0.9973\) this is **at most 88.452 keV**, below a full 90 keV thermal startup. At \(f\ge0.9982\) it is less than 60 keV. These are design-dependent exclusions. They occupy an attainable large-dilation regime of any fixed smooth template for a fixed horizon; they place no universal ceiling on what a compact stellarator can collect. Reusing the initial thermal stock, extracting charged energy, capturing decay daughters, neutron reactions inside fuel or a multiplying blanket would all change the credited energy.

## Raising density encounters the whole-vessel field limit

Density can also be left free. Keep the 15 keV initial temperatures and write \(r=n_0/(5\times10^{19}\ {\rm m^{-3}})\). At the same rate and energy ceilings the whole-cycle income is bounded by \(3600(1-f)(1+8.1r)\) keV per initially loaded pair. If at least 99.9% is protected, even *breaking even* at 90 keV requires \(r>2.96\), or \(n_0>1.48\times10^{20}\ {\rm m^{-3}}\) of each fuel. This would require more than **1.42 MPa initial thermal pressure** with equal 15 keV fuel and electrons, before any new ash is produced.

Consider the support-free static branch with that **excess** pressure on at least 21% of the entire original vessel, nonnegative excess elsewhere and the original 5 T **whole-vessel** cut flux retained to the N-253 tolerance. The geometric hypotheses include a star-shaped magnetic outer control surface for the transverse test, bending error at most 0.001 and normalized flux at least 4.999 T. Its mean excess pressure now exceeds 298 kPa. The transverse virial then requires a peak above 5.05 T. **Under these assumptions, no choice of density, pulse duration or burn fraction can both repay startup with intact neutrons and keep the field at or below 5.05 T.** Internal mechanical supports, a different whole-vessel flux, a lower protected fraction, or additional credited energy change one of the measured inputs. The test does not assume a vacuum gap or zero plasma current. [Whole-vessel stress test](shaped-wall-transverse-virial.md) · [Composed density and field theorem](../../PlasmaLean/Design/ProtectedNeutronYield.lean)

## A version for spectra with tails

Let \(d\nu_t\) be the full positive neutron birth measure per unit time per initial **deep** pair, resolved by energy and direction. For a free decay length \(cL(x)\), multiply the conditional chord inequality by \(E(x)\) and integrate over births. The deep intact energy per initially loaded pair, even with ideal exterior capture, is at most
\[
  \frac{1-f}{2T}\int_0^T\int E(x)L(x)\,d\nu_t(x)\,dt .
\]
Thus a uniform upper bound on this energy-times-flight-length production moment replaces *both* a pointwise reaction-rate cap and a hard neutron-energy cutoff in the deep estimate. The actual edge energy still needs an independent inventory or moment bound. This form makes it possible to test empirically supported uncut spectra without assigning the finite-support numerical constants to them. [Lean inequalities and numerical exclusion](../../PlasmaLean/Design/ProtectedNeutronYield.lean)

[The all-product cycle bound](shaped-wall-magnet-cycle-budget.md) also credits the initial hot stock, alpha energy and free neutron decay energy, and compares the result with an explicitly charged fraction of the retained field.
