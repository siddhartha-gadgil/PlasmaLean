# Can a relativistic tail carry the energy at the two burn milestones?

| Field | Value |
| --- | --- |
| ID | N-244 |
| Kind | Finite-pulse exclusion and refinement of N-243 |
| Addresses | G-2, G-4, G-7, G-8, G-10, Q-39 |
| Depends on | N-242, N-243 |
| Dependency requirement | A bound on the total charged kinetic energy supplied by the counted reactions, the actual homogeneous volume on the declared time interval, and an initial mean-pressure limit on the expanded volume. |
| Produces | Lower energy-exhaust bounds for two stopping times, and a pressure bound for a cycle paid from neutron output alone. |
| Difficulty | Estimating actual energy export, changed reaction rates under collisions and the resulting wall traction on the same device. |
| Status | The relativistic mass-shell estimate, boost and energy ledgers, and one-percent liner exclusions are Lean theorems. The volume limit and homogeneous kinetic evolutions use the manuscript construction. |
| Lean evidence | Default module [FiniteBurnAshPressure](../../PlasmaLean/Design/FiniteBurnAshPressure.lean), especially `gate_balance`, `mean_yields`, `mean_yield_exports` and `neutron_only_liner_exhaust`. |
| Audit evidence | The geometric volume fraction and the loaded-equivalent fraction are separate. The emission restriction is conditional on each incident pair. Angularly unrestricted estimates are included. |
| Last updated | 10 December 2026 |

At 3% and 4% fuel burn the one-percent liner has too little volume to hold all the charged energy at the initial mean pressure. The result allows arbitrarily relativistic final electrons, internal transfer of ash energy and anisotropic momentum distributions. The burn fraction alone specifies the endpoint. No electrical gain is required for this exclusion. [Reacting fuel preparations](shaped-wall-reacting-core.md) · [Earlier pressure and exhaust bounds](shaped-wall-ash-exhaust.md)

### Which volume is being heated?

Write \(V\) for the volume inside the initially marked plasma torus, \(n\) for the initial plateau pair density and \(p_*\) for its uniform charged pressure. Use keV per nominal pair, dividing all energy integrals by \(nV\) and converting to keV. In those units \(P=p_*V/(nV)\). Select a dilation at which the exact homogeneous plateau through the burn occupies at least \(f=0.95\) of **geometric** \(V\). The missing inner collar has relative volume \(O((w+cT)/D)\) and hence this choice exists for each fixed horizon. A percentage of the loaded-equivalent volume alone would not justify this bound. The proof leaves the required dilation unevaluated. For an enclosing liner within one percent of the minor radius, the marked core and cavity round-tube comparisons give \(V_f/V\le R=(1.011/0.999)^2\). [Causal plateau volume](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-curved-layer.md) · [Geometric comparison](shaped-wall-ash-exhaust.md)

Let \(A\) be net energy exported from the charged kinetic inventory under consideration, including any work, radiation or transfer to other stores. Count such energy once. Suppose the final charged matter supplying the trace moment is subject to the mean pressure ceiling \(p_*\) throughout the available volume in the sense \(\int p_f\,dV\le p_* V_f\). All nonnegative charged kinetic energy may be credited to the final inventory, including energy in the collar. Initially \(U_0\ge 1.5p_* fV\) on the counted plateau. Every particle of kinetic energy \(K\) and Lorentz factor \(\gamma\) contributes \((1+1/\gamma)K\ge K\) to the stress trace, so \(U_f\le3\int p_f\,dV\) regardless of the final tail. The scalar pressure is one third of the full kinetic trace in the fixed device frame. Directed flow energy must be accounted separately if pressure is defined in a moving fluid frame.

If the burnt fraction in the plateau is \(b\), and its events add a mean of at least \(q\) keV to charged kinetic energy after subtracting consumed fuel, these facts give

\[
A\ \ge\ 0.95(1.5P+qb)-3RP.
\]

This requires an energy ledger for those events and any extraction or adverse contributions elsewhere in the control volume. In the causal homogeneous construction the plateau directly supplies its energy pointwise at the endpoint. The right side decreases with \(P\). The narrow preparation has \(P\le40.3\) keV. The broad 15 keV momentum Gaussian has \(P\le50\) keV. Indeed each uncut ion has \(\langle |\pi|^2/(3m)\rangle=15\) keV, the decreasing radial cutoff reduces this mean, and relativity reduces the pressure moment further by the factor \(1/\gamma\). Both preparations have two electrons with pressure moment 10 keV each per initial pair. [Narrow ion and electron moments](../reasoning/2026-12-10-shaped-wall-equilibrium/reacting-core-pulse.md) · [Broad injection moments](../reasoning/2026-12-10-shaped-wall-equilibrium/broad-thermal-burn.md)

| Charged-energy source | 3% burn, narrow preparation | 4% burn, broad preparation |
| --- | ---: | ---: |
| Every outgoing direction, \(q\ge2330\) keV | \(A>0.0105\) keV/pair | \(A>6.16\) keV/pair |
| Zero mean CM emission momentum for each incident pair, \(q\ge3390\) keV | \(A>30.2\) keV/pair | \(A>46.4\) keV/pair |

The small first margin relies on the specified volume and geometric tolerances. Halving the time by increasing the reaction rate would leave these bounds unchanged at the same consumed fraction. Elastic collisions may redistribute energy arbitrarily. A collisional prediction of the stopping times or of the per-event input still requires its own evidence. The event bounds above assume both incoming ions are below 60 keV in the lab, or an independently established integrated yield floor. [Compiled burn and liner comparisons](../../PlasmaLean/Design/FiniteBurnAshPressure.lean)

### The neutron and alpha shares of one event

Use units with \(c=1\). For the incident range, the CM product momentum obeys \(p_*>162\) MeV and the alpha mass is below 3728 MeV. The mass shell \(K_*(2m_\alpha+K_*)=p_*^2\) gives \(K_*>3.515\) MeV. In the model with uniform CM direction, or any angular law with zero conditional CM dipole, the linear boost term averages to zero at each incident pair. Thus the mean lab energy including rest is \(\gamma_{\rm CM}(m_\alpha+K_*)\). After subtracting at most 0.120 MeV of incident fuel kinetic energy, the mean charged addition exceeds 3.39 MeV. Energy conservation and the outward-rounded mass difference \(Q\le17.590\) MeV give mean neutron energy below 14.199 MeV. These are reaction-weighted means and do not bound each emitted neutron separately. Isotropy of a pooled lab distribution does not imply the required conditional symmetry. [Binary reaction and CM momentum bounds](../reasoning/2026-12-10-shaped-wall-equilibrium/dilute-reacting-pulse.md) · [CODATA nuclear mass energies](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

For a cycle in which neutron energy is the only credit, cap heater efficiency times electrical conversion efficiency at 0.20 and charge the entire initial kinetic stock. Let \(Y\) be the credited event count times the joules-per-MeV conversion. For these same reactions positive net output requires \(U_0<0.20(14.199)Y\) and the charged balance gives \(U_f+A\ge U_0+3.39Y\). For the actual initial pressure-volume integral \(P_0\), this implies \(3\int p_f\,dV +A>3.29P_0\). If the volume used for its initial mean is the marked volume and that mean caps the final pressure, a one-percent liner gap forces \(A>0.21P_0\). This last comparison uses a common initial volume and all credited events. Debiting just the plateau while crediting all device reactions would require a new fraction in the inequality. A cycle that recovers hot charged matter as an additional source of electricity needs a different credit ledger. [Compiled neutron-only cycle bound](../../PlasmaLean/Design/FiniteBurnAshPressure.lean)

The exclusions apply to saturated mean pressure with the specified gap. Possible changes include pressure headroom, measured energy export and changing the geometry or burn fraction. Checking which of these is compatible with stable confinement and the cost of a pulse requires the same physical candidate.
