# How many four-percent burns can repay a magnet charge?

| Field | Value |
|---|---|
| ID | N-264 |
| Kind | All-product cycle exclusion and magnetic field inventory |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-220, N-245, N-250, N-253, N-258 |
| Dependency requirement | Retained whole-vessel cut flux, bounded total hot inventory and primary event count, specified startup and conversion efficiencies, and a magnetic debit in the campaign ledger |
| Produces | A scale-independent field-recovery requirement, a lower bound on the number of fresh burns and a general break-even test |
| Status | The geometric reductions and energy accounting are given below. Lean checks the cut-flux, SI, cycle, finite-campaign and pulse-goal comparisons. |
| Last updated | 10 December 2026 |

**A four-percent burn of the N-258 marked inventory can repay less than 3.5% of the energy in the vessel magnetic field.** This upper bound grants collection of every primary product, every neutron's full beta-decay energy, and the entire initial hot stock. It assumes the 15 keV startup costs at least 90 keV of heat per loaded D–T pair, grid-to-thermal efficiency is at most 50%, and at most 40% of recovered heat becomes electricity. If a campaign must pay one full field charge without recovery, at least **29 fresh gates** are necessary. The tighter certified radius of the actual outer mark raises that count to **31** for sufficiently weak shaping. A persistent guide can have a much smaller debit per campaign. [Marked kinetic burn](shaped-wall-coupled-collisional-burn.md) · [Earlier finite-time drive accounting](shaped-wall-drive-and-edge.md) · [Lean results](../../PlasmaLean/Design/MarkedMagnetCycle.lean)

## What the whole-vessel flux costs

Let \(V\) be the volume enclosed by the magnetic vessel boundary, \(R\ge R_{\min}>0\) its laboratory cylindrical radius, and \(\Phi\) the signed toroidal flux through a meridional cut. A solenoidal field tangent to the vessel has the same \(\Phi\) at each toroidal angle; integrable internal currents and tangential jumps consistent with magnetic divergence do not change this statement. With normalized volume average and \(dV=R\,dR\,dZ\,d\phi\),

\[
 F=2\pi R_{\min}\Phi/V=\langle (R_{\min}/R)B_\phi\rangle,\quad
 F^2\le\langle B_\phi^2\rangle\le\langle |B|^2\rangle,\quad
 U_B=\int_V |B|^2/(2\mu_0)\,dV\ge VF^2/(2\mu_0).
\]

This elementary flux–energy inequality requires no scalar pressure equation, stability certificate or symmetry of the magnetic field. It applies at the time when this flux is actually present. External field energy and electrical losses in magnets can add to the plant inventory. Let \(n_0=5\times10^{19}\,\mathrm m^{-3}\) be the **pair** density, \(j=1.602176634\times10^{-16}\,\mathrm J/\mathrm{keV}\), and \(u_B=U_B/(n_0 Vj)\). When \(|F|\ge4.999\) T and \(0<\mu_0\le1.257\times10^{-6}\,\mathrm{H/m}\), the displayed inequality gives \(u_B>1240\) keV per full-vessel reference pair. With the CODATA central permeability the lower bound is 1241.21 keV. The coarser ceiling \(1.26\times10^{-6}\) alone gives 1237.89 keV; the two integer campaign bounds below persist even at that value. [Cut-flux reduction](shaped-wall-transverse-virial.md) · [2022 CODATA permeability](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=45)

For the weak-shaping N-220 sequence the outer magnetic mark has circular limiting radius below \(17/32\) in units of the original vessel minor radius. The vessel radius tends to one and \(R/R_0\to1\) uniformly. Since \((17/32)^2<0.286\), the outer mark occupies at most 28.6% of the whole volume at sufficiently small shaping. The independently certified positive twist bracket for the original outer target places its limiting radius between 0.5216421740 and 0.5216421741; the limiting volume fraction is below 0.272111. The same convergence then gives a **27.3% cap** in the possibly narrower weak-shaping regime. These numerical bounds are sufficient conditions on the measured shape or on this limiting family, with no uniform threshold on shaping asserted. [Marked-radius bracket and convergence](shaped-wall-pressure-leaf-hodge.md) · [Explicit endpoint check](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/shell_pressure_rank.py)

## Maximum electric return of all products

Let \(N\) be the actual number of fresh loaded pairs, including any taper, and \(f=N/(n_0V)\). A sufficient inventory condition is density at most \(n_0\) with all fuel inside the outer mark. A separately measured \(f\) works just as well. Let \(b\) denote **all primary D–T events divided by \(N\)**, and \(U_0\) the initial charged thermal energy in keV per loaded pair. Two 15 keV ions and two 15 keV electrons cost \(U_0\ge90\), since \(K\ge (p\cdot v)/2\) and a Jüttner particle has pressure temperature 15 keV. For a nonuniform load the same bound on the *whole charged stock per loaded pair* must be established, or its actual value used.

The D–T to alpha-plus-neutron mass release is below 17.590 MeV. Subsequent neutron decay makes less than another 0.783 MeV available from neutron rest energy. Thus \(Q=18.4\) MeV per primary event bounds the total nuclear heat even if all charged kinetic energy, photons, neutron energy and neutrino energy could be recovered without transport or capture losses. The neutron kinetic energy was already included in the D–T balance: decaying it adds the beta mass difference exactly once. This bound excludes additional nuclear conversion of other fuel, breeding-blanket multiplication and external energy sources. An externally heated or driven bath would enter as an additional charged input. [D–T energetics](shaped-wall-burn-pressure.md) · [Neutron beta ledger](shaped-wall-neutron-daughter-pulse.md) · [CODATA nuclear masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

To give the pulse every allowable credit, let **all** initially deposited heat be recovered once as heat at shutdown. The heat credit per pair is then bounded by \(Qb+U_0\), with \(Q=18400\) in keV. It cannot be increased by recovering a product's incoming kinetic energy a second time. At thermal-to-electric efficiency \(\eta_e\le0.4\) and grid-to-thermal efficiency \(0<\eta_h\le0.5\), the maximum pre-magnet net electricity \(s\), in keV-equivalent per loaded pair, satisfies

\[
s\ \le\ \eta_e Qb-(\eta_h^{-1}-\eta_e)U_0
  \ \le\ 7360b-144.
\]

At \(b=0.04\) this is **150.4 keV**, even with zero auxiliary draw. In the vessel normalization the return is at most \(150.4 f\). The coarse 0.286 inventory cap allows 43.0144 keV per vessel reference pair, below 3.5% of the stored field; for \(f\le0.273\) the ceiling is 41.0592 keV, below 3.312%. The conclusion survives any common dilation at the same physical number density, fill fraction and normalized flux, since both total energies scale with \(V\).

N-258 proves a four-percent first crossing for a homogeneous population. A first crossing on a protected subset alone does not count every reaction in a finite vessel. For \(E_{\rm extra}\) events in excess of \(0.04N\), add at most \(7360E_{\rm extra}/N\) keV per loaded pair to the ceiling. The 29-gate conclusion still holds when the full loaded-pair burn is at most 0.04060; the stronger 31-gate conclusion at \(f\le0.273\) holds through 0.04013. If fuel occupies the annulus outside the mark, the inventory cap must likewise be replaced by a measured full-device value.

## One field charge, many pulses and what can be recovered

For \(m\) fresh identical pulses, normalize the campaign's actual unrecovered grid debit attributable to the magnet by \(U_B\), and denote it by \(d\ge0\). Ignoring all other losses makes a necessary condition for positive electric export

\[
 b>\frac{144+1240d/(mf)}{7360}.
\]

A single pulse at \(f\le0.286\) paying a full field charge \(d=1\) would need more than 60.86% burn. With four-percent fresh gates, \(28(0.286)(150.4)<1240\) and \(30(0.273)(150.4)<1240\), giving the 29 and 31 lower bounds. Neither integer is a sufficient number of pulses. Each pulse incurs its own hot-start charge and uses a new counted fuel load. Recounting the same hot inventory in successive time windows would require a carryover ledger. For different pulses use \(\sum_i f_i(7360b_i-144)\), with all quantities normalized to the same vessel, and add verified ancillary credits or subtract actual parasitic draws separately.

If the field starts and ends at zero, the institutionally relevant electrical charge can be written \(U_{\rm charged}/\eta_{\rm ch}-W_{\rm electricity\ returned}+W_{\rm operating}\). Here \(U_{\rm charged}\) must include all energized regions that are counted, and \(\eta_{\rm ch}\) is the charging efficiency. Complete direct electrical return of a losslessly charged magnet can give \(d=0\). For a persistent guide already energized at both ends of a pulse, the field-energy floor measures tied-up inventory, and per-pulse losses, cryogenics or a stipulated amortization determine the debit. A retained field cannot simultaneously remain available to the next gate and be sold as terminal electricity. Heat recovered after a dissipative discharge and electricity returned inductively have different conversion factors. Direct conversion of fusion-product energy with efficiency above 40%, recovery of startup heat as reusable process heat offsetting the next fresh startup, or sale of unburned inventory changes the stated electric ledger. [Operational pulse gain](../../PlasmaLean/Theory/Contract/PulseGain.lean)

As a finite-horizon sensitivity, also grant the entire tritium beta release of less than 18.7 keV for every initially loaded triton that decays before the account closes. If every fresh triton receives at most one year of decay credit and its half-life is at least twelve years, the expected decayed fraction is at most \(1-e^{-\log(2)/12}<1/12\), even granting a full year to each original triton. This overcounts those already consumed by fusion and favors the pulse. The possible extra electricity is less than \(0.4(18.7)/12\) keV per pair. With the tighter radius cap even thirty such gates yield less than 1236.89 keV per full-vessel reference pair, below the field floor. This estimate concerns decay counts or expectations at a stated horizon; fuel breeding, D–D side reactions and longer-lived stockpiles change the nuclear inventory. [US Department of Energy tritium data](https://www.energy.gov/documents/doe-std-1129-2015pdf#page=163)
