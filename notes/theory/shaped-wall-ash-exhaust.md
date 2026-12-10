# How much alpha energy must leave a pressure-limited burn?

| Field | Value |
| --- | --- |
| ID | N-243 |
| Kind | End-of-cycle exclusion and a pressure-controlled kinetic reference |
| Addresses | G-2, G-4, G-7, G-8, G-10, Q-39 |
| Depends on | N-221, N-239, N-242 |
| Dependency requirement | One consistently billed heated volume and event population, a lower retained charged energy per event, and an energy–pressure relation for that population. The selective-exhaust example uses the narrow N-242 spectrum. |
| Produces | A collision-insensitive charged-energy ledger, a hard-tail alternative, and a necessary removal fraction for an idealized pressure-controlled core. |
| Status | The energy and exhaust implications compile in Lean. Internal energy conservation, final-state moment information and the physical means of export are explicit inputs. |
| Last updated | 10 December 2026 |

Slowing fusion alphas transfers energy to electrons and fuel ions. If they remain in the same hot core, that redistribution still counts in total charged pressure. On a full-startup cycle with positive net electricity, the retained-alpha problem persists even if collisions completely redistribute the energy. In a pressure-limited core the outward charged-energy flux may therefore need a **lower** bound as well as an upper bound on thermal fuel loss. [Electron–ion partition of fast-particle energy](https://arxiv.org/abs/1106.1463) · [Energy-conserving collisional kinetics](https://doi.org/10.1063/1.4935124) · [Lean ash-energy and exhaust bounds](../../PlasmaLean/Design/CollisionalAshBudget.lean)

### A balance that survives collisional redistribution

Let \(P_0=\int p_0\,dV\) and \(P_f=\int p_f\,dV\) denote initial and final pressure-volume integrals in joules, with scalar pressure taken as a third of the trace of the charged kinetic stress. Use a common rest frame with bulk-flow energy accounted for explicitly. Let \(U_0,U_f\) be the corresponding charged kinetic energies. Let \(A\) be net energy exported from these degrees of freedom, including charged heat exhaust, radiation, mechanical work or energy stored in other specified degrees of freedom. Energy supplied during the pulse reduces the net \(A\). An internal transfer from retained ash to retained electrons contributes zero to \(A\). One must include inflow, outflow and any electrical work in the ledger of a moving control volume.

Assume the reacting pairs leave at least 2.33 MeV of additional charged kinetic energy per event before export. N-242 gives this for all its under-60-keV incident fuel ions and every emission direction: subtract at most 0.120 MeV of initial D and T kinetic energy from the at-least-2.456-MeV alpha kinetic energy. A collisional reaction history must either retain this incident-energy condition or independently bound the *integrated* charged-energy yield by the same number. In formulas below \(Y\) is event count times the joules-per-MeV factor. Then \(U_f+A\ge U_0+2.33Y\). Positive net electricity under the full-startup ledger, a heater times conversion efficiency no greater than 0.20, and a credit at most the nuclear yield imply \(U_0<0.20(17.590)Y\). Also \(U_0\ge1.5P_0\) by relativistic kinematics. These give \(U_f+A>2.49P_0\). [Kinematics and charged pressure per event](../reasoning/2026-12-10-shaped-wall-equilibrium/broad-thermal-burn.md) · [Full-startup convention](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-pulse-gain.md)

Each particle contributes \(p\cdot v=K(1+1/\gamma)\) to the stress trace. If at least 90% of final charged kinetic energy is in particles with \(\gamma\le1.2\), then \(3P_f\ge(1+0.9/1.2)U_f\). The remaining energy may be arbitrarily relativistic. Consequently

\[
             \frac{12}{7}P_f+A>2.49P_0 .
\]

* With zero net energy exported, **\(P_f>1.45P_0\)**. Expansion and increased pressure can both contribute to that integral. At fixed volume the mean charged pressure must rise by more than 45%.
* Keeping \(P_f\le P_0\) requires **\(A>0.77P_0\)** by the end of the burn. For a nominal 40 keV of pressure-volume per loaded D–T pair, this exceeds 30.8 keV per pair. If ordinary particle exhaust is the sole outlet and the total outgoing particle count is at most 5% of the four initially loaded charged particles per pair, the mean exhaust energy must exceed **154 keV per particle**.
* Even without the 90% assumption, keeping \(P_f\le P_0\) with \(A=0\) requires **more than 75% of final charged kinetic energy** in particles with \(\gamma>1.2\). Otherwise the lower stress bound \(3P_f\ge(1+0.25/1.2)U_f\) already gives a contradiction.

The inequalities apply to any duration. They concern the same spatially integrated stock charged at startup and the events counted in the electricity credit. They do not give an elastic collision rate, a universal fraction of fast-electron energy or a required amount of *particle* exhaust when another energy outlet is available. [Compiled energy and number-loss inequalities](../../PlasmaLean/Design/CollisionalAshBudget.lean)

### Can expansion absorb this energy inside the actual liner?

Write \(a=4A_2\) metres for the limiting minor radius at the four-metre scale, or use its consistently dilated value. The initial core contains the round tube of minor radius \(0.999a\) and is contained in that of radius \(1.001a\). Distance to the major circle is 1-Lipschitz. Thus a full enclosing liner at maximum distance \(da\) from the marked torus, chosen in its outward tubular neighborhood, has its entire cavity inside the round tube of radius \((1.001+d)a\). The cavity inclusion also follows by connecting points outside that larger solid torus to spatial infinity without touching the liner. The two round comparison tubes have the same major radius. Their exact volumes bound every possible expanded plasma volume inside this cavity by
\[
                  V_f/V_0\le [(1.001+d)/0.999]^2 .
\]
For \(d\le0.20\) this is **less than 1.45**. Thus even expansion to fill the liner cannot absorb the retained energy at the original mean charged pressure in the zero-exhaust case above. N-238 permits choosing individually admissible liners arbitrarily close. The result applies to every such choice satisfying the stated gap, including the four-metre template and its homotheties. For a one-percent gap, holding mean pressure at or below its initial value requires **\(A>0.73P_0\)** even allowing the whole available cavity. This removes fixed plasma volume as a hypothesis of the exclusion. It retains the explicitly tested bound on pressure and charged energy per event. [Outer marked core and physical torus volumes](../reasoning/2026-12-10-shaped-wall-equilibrium/liner-and-inventory-scaling.md) · [Lean liner-volume and exhaust bounds](../../PlasmaLean/Design/CollisionalAshBudget.lean)

### A pressure-controlled reference for selecting exhaust

There is a constructive balance for an open homogeneous isotropic core. For each event let \(a\) be the scalar stress moment of its newborn alpha, \(f\) the sum of the moments of the two consumed fuel ions, and \(e\) the mean stress moment of a removed electron. Each moment here is \(\pi\cdot v/3\), in energy units. Suppose an independently modeled system removes a fraction \(x\) of the newborn-alpha population and two electrons for each removed alpha. For \(a>f\ge0\), \(e\ge0\), set

\[
                  x=\frac{a-f}{a+2e}.
\]

It lies in \((0,1]\), balances mean charge exchange, and gives \((1-x)a=f+2xe\). Consequently the scalar charged-pressure change vanishes in the homogeneous core. One may apply this weighting to each event and average over its emission direction. Rotation covariance preserves isotropy in the reference. Removing electrons with a momentum-independent hazard removes their instantaneous mean pressure moment and preserves their temperature in the absence of other collisions. The D and T loss equations and neutron production are untouched. Through 3% burn, the removed electron fraction is at most 3% of its initial population. The reservoir must receive the outgoing energy, particles and momentum.

For the N-242 narrow spectra, \(a\ge1.636\) MeV, \(f\le0.0203\) MeV, and \(e=0.010\) MeV. This strategy at a saturated pressure cap requires **more than 97.5% of newborn alphas** to be removed when no other pressure or energy outlet is used. Small net loss of thermal fuel and rapid removal of newborn alphas are distinct operating goals. This computation specifies an open-core control target. The N-242 causal core cannot remove those alphas into a distant liner during the burn. A physical device would have to realize the energy transfer and charge closure on the pulse timescale and charge its cost; no such collector is included in this proof. [Reacting core and its causal boundary](shaped-wall-reacting-core.md) · [Lean selection and fraction floor](../../PlasmaLean/Design/CollisionalAshBudget.lean)

[N-244](shaped-wall-burn-pressure.md) removes the final energy-distribution assumption at the two specified burn milestones and in the neutron-only cycle. It also uses 17.590 MeV as the outward-rounded nuclear energy ceiling.
