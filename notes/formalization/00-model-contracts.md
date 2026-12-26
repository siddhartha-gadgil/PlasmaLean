# PlasmaLean: model contracts and the meaning of a design proof

Prepared 10 October 2026 from [PlasmaLean](https://github.com/siddhartha-gadgil/PlasmaLean), commit `466920416e97561e4669759ab4077b9a23281ebd`, [domain-libraries.md](https://github.com/siddhartha-gadgil/PlasmaLean/blob/466920416e97561e4669759ab4077b9a23281ebd/notes/domain-libraries.md), [Stellerator.md](https://github.com/siddhartha-gadgil/PlasmaLean/blob/466920416e97561e4669759ab4077b9a23281ebd/notes/Stellerator.md), and the [website](https://siddhartha-gadgil.github.io/PlasmaLean/index.html). The checked source has starter Lean code and pins Lean/Mathlib `v4.34.1`. These notes propose new mathematics and implementation; they do not report completed formalizations.

## Contents

- [Contracts](#contracts)
- [Architecture](#architecture)
- [Stellarator contract: C1, C2 and C5](#stellarator-contract-c1-c2-and-c5)
- [Corrections to the starting notes](#corrections-to-the-starting-notes)
- [The model hierarchy](#the-model-hierarchy)
- [Certificate composition](#certificate-composition)
- [First implementation targets](#first-implementation-targets)

## Contracts

The project can prove precise implications from mathematical models and data envelopes. A practical design needs several such implications, plus evidence that the models and supplied envelopes apply to its operating regime. Lean checks the implications; experimental validation supplies evidence about the regime.

Use separate predicates, with explicit parameters:

| Predicate | Required content |
| --- | --- |
| `EquilibriumExists` | Solution space, equations, boundary conditions, constraints, and distance from a numerical candidate |
| `FieldLineBarrier` | Embedded invariant separating surface for the stated magnetic field |
| `ParticleConfinedUntil` | Full-orbit or reduced dynamics, initial set, spatial region, time horizon, and reduction error |
| `LinearMHDStable` | Equilibrium, admissible displacement space, boundary/wall model, controlled norm or observable, and stability definition |
| `NonlinearStable` | Evolution model, solution class, initial neighborhood, norm/modulo symmetries, and interval of existence |
| `TransportBound` | Species, collision/turbulence model, profiles, heat/particle flux, and averaging interval |
| `ComponentFeasible` | Geometry, loads, constitutive data, tolerances, temperatures, degradation, and duty cycle |
| `DesignFeasible` | Explicit conjunction of the required contracts for the same candidate and operating states |
| `EmbeddedCurrentFreeTransform` (C1) | A nonempty family of embedded field tori with bounded net loop current and a positive lower bound on the magnitude of the rotational transform of each surface. [Stellarator contract](#stellarator-contract-c1-c2-and-c5) |
| `BounceAveragedDrift`, `Omnigenous`, `EffectiveRippleBound` (C2, partly in Lean: `Contract.OmnigeneityContract` over `Kinetic.Boozer.OmnigenousOn`/`ApproxOmnigenousOn`, Boozer guiding-centre model; `EffectiveRippleBound` not in Lean) | Field, certified surfaces, guiding-centre model, species (thermal ions and electrons), energy and pitch ranges, trapped-orbit class, drift or ε_eff bound; see [stellarator contract](#stellarator-contract-c1-c2-and-c5) |
| `FinitePulsePerformance` (operational C2/C5) | On a supplied transport history for the same equilibrium, maintain the species profiles, inventory and energy floors, machine limits, and requested output throughout a specified finite pulse. The yield or gain is tested at the end of the declared interval or electric cycle. |

Avoid an unqualified `Stable : Prop` encompassing all these meanings. In particular, linearly stable ideal MHD is compatible with kinetic microinstabilities and poor confinement.

Record each assumption's origin: mathematical theorem; chosen model law; measured datum or empirical fit; machine requirement; or unresolved research hypothesis. Keep arithmetic error, discretization error, parameter/data uncertainty, and model discrepancy separate.

## Stellarator contract: C1, C2 and C5

Added 30 October 2026 with the user-approved restructuring of the plan around the stellarator
contract (`notes/implementation-plan.md`, section "The stellarator contract"): C1 current-free
rotational transform, C2 omnigeneity or small neoclassical transport for thermal particles, C3
finite-β MHD stability, C4 existence, C5 thermal performance on the same candidate. C3 and C4 use the existing predicates `LinearMHDStable` and
`EquilibriumExists`/`FieldLineBarrier`. The entries below for C1, C2 and C5 are **normative
specifications** (plan question Q-21, goal G-11). The geometric C1 and C2 clauses have partial
formalizations. The operational C2/C5 route below applies to a supplied finite-pulse history.

**Lean status (30 October 2026, Q-21, Q-18): C1 and C2 partly in Lean** (default build, standard
axioms only). Module `PlasmaLean/Theory/Contract/StellaratorContract.lean`, namespace
`PlasmaLean.Contract`:

- C1 net current: `ampereCurrent μ₀ B` (`(∇ × B)/μ₀` of the same field), `netToroidalCurrent μ₀ B X
  ζ₀ k₀` (flux of that current through the section `ζ = ζ₀`, `0 ≤ k ≤ k₀`, of a toroidal
  coordinate map `X`), `NetCurrentBound`, `CurrentFree`; vacuum gives zero
  (`netToroidalCurrent_eq_zero_of_vacuum`, `currentFree_of_vacuum`); degenerate
  `netToroidalCurrent_zero_field`; counterexample `netToroidalCurrent_rotation` (`4πk₀/μ₀` for
  `B = e_z × x`), `rotation_not_currentFree`.
- C1 transform: `FieldTorus B R z ι` (a cylindrical parametrisation mapping each straight line
  of slope ι to a curve tangent to B), `PoloidalAngle` (angle convention about a continuous 2π-periodic reference curve
  `(R₀(φ), z₀(φ))`, e.g. an approximation of the magnetic axis; a fixed circle is the constant case,
  `poloidalAngle_const_iff`; audit fix AR-L4, 31 October 2026; without
  it ι is defined only modulo integers), `IotaOnTorus`; `IotaOnTorus.tendsto` (ι is the asymptotic
  poloidal advance per toroidal radian along field lines). Tokamak exclusion:
  `iota_eq_zero_of_purelyToroidal` (purely toroidal field, e.g. vacuum axisymmetric
  `B = (μ₀I/2πR) e_φ` ⇒ ι = 0) and `not_currentFreeTransform_of_purelyToroidal`.
- C1 predicate: `SurfaceData`, `SurfaceData.Spans` (section spans the poloidal loop of the torus),
  `CurrentFreeTransform μ₀ B S I_max ι_min`; `not_currentFreeTransform_of_current`,
  `CurrentFreeTransform.mono`. (There is no general vacuum lemma for the loop form; vacuum
  candidates prove C1 per certified torus, e.g. `rationalStellarator_currentFreeTransform`,
  `DommaschkKamC.dommaschk_C1_unconditional`. The section form has `currentFree_of_vacuum`.)
- C1 embeddedness clause (normative since 23 November 2026): every confining surface is an
  embedded torus. In Lean: `EmbeddedSurfaces S` and `EmbeddedCurrentFreeTransform μ₀ B S I_max
  ι_min` (`Theory/Contract/EmbeddedSurfaces`), which extends `CurrentFreeTransform` by
  `EmbeddedTorus` for each surface (`C²` parametrisation, injective modulo the two periods,
  injective differential; then the surface is the image of a `C²` smooth embedding of the
  2-torus). The exact rational stellarator torus A and the exact Dommaschk tori C and A
  satisfy the extended predicate (Q-36, 23 November 2026). The generic theorem
  `FieldTorus.embeddedTorus_of_irrational` assumes C² profiles, a C¹ field locally at the image,
  an irrational transform and a poloidal angle of winding one. The rational example keeps
  zero current and transform (75 + √5)/562. On the Dommaschk pair `dommaschk_Q16_embedded`
  certifies embeddedness on the same surfaces that carry the current, transform, ray-order
  and defect bounds. The [circular vacuum construction](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) proves `EmbeddedCurrentFreeTransform` on two radially separated tori with a common unit-circle reference, zero loop current at every toroidal angle and absolute transform at least 1/3. The underlying `FieldTorus` and `NestedTori` predicates still need a
  separate embedding argument in other applications. [N-52](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/irrational-return-embedding.md)
- C2 geometric routes (user decisions, November 2026) include the chart form below and the
  **band form**: for stated species, energy and pitch ranges and a stated birth band of phase
  space, a certified bound keeping the orbits within a stated radial range through a stated
  time (the form of N-51, `VolumeChart.exists_inverse_square_orbits`). The band form is weaker
  than omnigeneity; a claim must state band, species, time and model. `GuidingCentreBand` implements this form for one species at a time in the static Littlejohn
  model. It fixes the physical field and a compact reference axis, finite positive birth measure,
  fraction, energy/pitch windows, radial tolerance and positive time. The excess-excursion
  theorem applies to every partial orbit. A thermal stellarator instance remains open. **Patched 25 November 2026 (N-213, audit AW-H3):** the clause is `BandContract s B = s.Admissible ∧ MeetsBand s B` (`Theory/Contract/BandSpec`). The specification `s` fixes species, an absolutely continuous birth law, a support with interior, energy and pitch windows, a closed `C¹` axis, horizon, excursion and required fraction (all symbolic) before any proof; `MeetsBand` adds a `C²` divergence-free field on a region containing every partial orbit. `GuidingCentreBand` with prover-chosen inputs (point-mass laws, existential horizons) does not meet the clause. **Adopted 28 November 2026 (user decision, N-213):** `BandContract` is the band form of C2 and the Lean definition is unchanged. An instance counts as progress on C2 only under an acceptance rule applied at review: the horizon is stated against the bounce time, the excursion against the orbit width and the minor radius, the support is given in elementary terms and not through the trapped reference population, and the inputs are stated before the proof. The QA2R instance (`DommaschkWideTubeRows000Band.band_contract`, N-216) is formal and does not meet the rule; C2 remains open. The [circular vacuum family](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/notes/theory/circular-formalization.md) adds two simultaneous local instances with reference periods and radial spread relative to a swept magnetic boundary. The widths and field threshold are existential. Predeclare species, trapped birth coverage, allowable physical excursion and time. Include reduction errors in the bound and estimate losses outside the band before using it for C5 (N-53).
- C2: `OmnigeneityContract F c κ_max` (`ApproxOmnigenousOn` of `Theory/Kinetic/Omnigeneity`; `κ_max
  = 0` is `OmnigenousOn`, `boozerModelOmnigeneity_zero_iff`), scope: the vacuum Boozer guiding-centre
  model (supplied), all species, μ and energies. `BoozerAxisymmetric`; axisymmetric ⇒ omnigenous
  (`omnigenousOn_of_axisymmetric`, ι ≥ ι_min > 0; `omnigenousOn_of_axisymmetric_iota_zero`, ι = 0,
  vacuously); `constField_omnigeneityContract`; counterexample
  `driftMirror_not_omnigeneityContract`.
- Instances (`Design/RationalStellaratorContract`): **C1 witness**
  `rationalStellarator_currentFreeTransform` (`field (1/4)`, `I_max = 0`, ι_min = ι_A =
  (75 + √5)/562 on the exact KAM torus near torus A; `ExactTorus.iotaOnTorus`); tokamak exclusion
  for `∇φ`: `toroidal_not_currentFreeTransform`, with `circTorus_iotaOnTorus` (ι = 0 attained) and
  `toroidal_circ_current_zero` (it passes the current clause). (`Design/LandremanNetCurrent`, Q-18):
  `torCurrent_eq_netToroidalCurrent` (rfl), `family2_net_current_pos` (I_tor > 0 for μ₀ > 0,
  λ > 0, 0 < k₀ < 19/20), `family2_net_current_ge` (λ-independent lower bound 2π `curInf`/μ₀),
  `family2_not_currentFree`, `family2_not_currentFreeTransform` (fail the section-flux clause for
  I_max < I_tor(k₀)). **Audit AR-H1 (31 October 2026):** the section-flux clause was vacuous with
  degenerate sections. C1 now uses the Ampère circulation μ₀⁻¹∮B·dl around each torus's own poloidal
  loop (`loopCurrent`; μ₀ > 0, C¹ loop, B continuous on it) and |ι| ≥ ι_min. "Equivalently, by
  Stokes" is a theorem for regular sections (`SectionStokes.netToroidalCurrent_eq_lineIntegral_div`).
  Family 2 fails C1 again for surfaces whose loop is `loop2 λ k₀`
  (`family2_not_currentFreeTransform`).
- Still open: ε_eff (`EffectiveRippleBound`) and the 1/ν link; a generic 3-D field with an
  explicit trapped orbit and nonzero drift beyond the Boozer model fixture `driftMirror`; the
  theorem "axisymmetric, current-free, nested surfaces ⇒ purely toroidal" (maximum principle for
  Δ*ψ = 0); section-independence of the net current (the contract fixes a spanning section);
  moving reference curves for the poloidal angle; a nested family of certified tori with
  ι ≥ ι_min for the rational stellarator (only one exact torus); family 1's net current; the
  identification of the Boozer model with a Cartesian field.

### C1. Embedded current-free transform

| Component | Required content |
| --- | --- |
| Domain and section | A toroidal domain Ω (open, solid-torus-like) and an oriented cross-section Σ ⊂ Ω (a surface bounded by a poloidal loop on ∂Ω, or the part of a section inside a flux surface S). The definition must state which surface is used; the value is section-independent when ∇·J = 0 and J·n = 0 on the flux surfaces (a theorem obligation, not an assumption) |
| Net toroidal current | I_tor(S) = ∫_Σ J·n dA with J = (∇ × B)/μ₀, the Ampère current of the same field (not a separately supplied J). Equivalently, by Stokes, μ₀ I_tor = ∮ B·dl around a poloidal loop on S, minus nothing (no external conductor threads the poloidal loop inside Ω). Units: A |
| Current bound | ‖I_tor(S)‖ ≤ I_max for every confining surface S, with I_max a stated number and its origin recorded (bootstrap-level estimate, a machine requirement, or 0). Vacuum (J = 0 on Ω, the kernel `VacuumField`) implies I_tor = 0 and is the limiting case |
| Rotational transform | A family of invariant tori (certified, e.g. KAM tori with explicit parametrizations) on which the field-line flow is conjugate to a linear flow with rotation number ι(S), or ι(S) = dψ_p/dψ_t from flux labels; the definition fixes the angle conventions and the orientation |
| Transform bound | The magnitude of ι(S) is at least the stated ι_min > 0 on every confining surface S. This includes the negative signed transforms of the Dommaschk pair. |
| Embeddedness and common witnesses | The current bound, transform bound and C² embedding hold on each surface of the same nonempty family for the same magnetic field. The transform is witnessed by the field-line equation and the poloidal angle. |
| Sanity triad | (1) witness: the exact rational stellarator vacuum field with its certified torus (I_tor = 0, ι ≈ 0.137); (2) **current-free axisymmetric ⇒ ι = 0**: an axisymmetric field with I_tor = 0 on every surface has zero poloidal field on the surfaces, hence ι = 0, so it fails C1 for every ι_min > 0 (no confining transform); (3) a tokamak-like field (Solov'ev, or Landreman family 2 with I_tor > 0) violates the current bound for small I_max |
| Not covered | Current profiles inside S (only the net current), surface currents of stepped-pressure equilibria (to be included via a measure-valued J or a jump condition), external conductors threading the domain |

### C2: `BounceAveragedDrift`, `Omnigenous`, `EffectiveRippleBound`

| Component | Required content |
| --- | --- |
| Model | A guiding-centre model named as a hypothesis (Littlejohn or a Boozer-coordinate drift model), species (charge, mass), energy E and magnetic moment μ (or pitch λ) ranges; the flux label ψ and field-line label α on certified surfaces with a chart (Boozer or other straight-field-line angles) whose existence is proved |
| Trapped orbits | For fixed (ψ, α, E, μ), a bounce interval between consecutive turning points where v∥ = 0 on the field line, with v∥ ≠ 0 inside; nondegeneracy of the turning points (B·∇B ≠ 0 there) stated or the degenerate (marginally trapped) set excluded |
| Bounce-averaged radial drift | ⟨ψ̇⟩_b = (∮ v_d·∇ψ dl/v∥) / (∮ dl/v∥), with v_d the drift velocity of the stated model; equivalently, in terms of the second adiabatic invariant J = ∮ m v∥ dl, ⟨ψ̇⟩_b is proportional to ∂J/∂α. The proportionality must be a theorem in the chosen model |
| `Omnigenous` | ⟨ψ̇⟩_b = 0 for every trapped orbit in the stated class on every confining surface (equivalently J independent of α). Quasisymmetry in Boozer coordinates is sufficient in the stated guiding-centre model. Quasi-isodynamicity combines omnigeneity with poloidally closing contours of field strength. [Landreman and Catto](https://doi.org/10.1088/0741-3335/53/3/035016) |
| Bounded drift | The quantitative form: sup ‖⟨ψ̇⟩_b‖ ≤ D over the class, with D and its units stated, for thermal ions and electrons at stated temperatures (not only 3.5 MeV alphas) |
| `EffectiveRippleBound` | ε_eff(ψ) ≤ ε_max on the confining surfaces, with ε_eff defined exactly as in Nemov–Kasilov–Kernbichler–Heyn (Phys. Plasmas 6, 4622, 1999), including the field-line length and the normalization (reference field B₀, major radius R₀); a certified value needs enclosures of the bounce integrals, not samples. The link to a 1/ν-regime diffusivity (χ ∝ ε_eff^{3/2}) is a supplied model law, used only in G-2 (Q-22) |
| Sanity triad | (1) **axisymmetric ⇒ omnigenous**: in an axisymmetric field ⟨ψ̇⟩_b = 0 for every trapped orbit (canonical momentum conservation), so ε_eff = 0; (2) consistency with C1: an axisymmetric field passes C2 but fails C1 when current-free (ι = 0), so C1 ∧ C2 excludes tokamaks and trivial fields; (3) a generic 3-D field is not omnigenous: an explicit field (for example a field with a single-harmonic helical ripple on a torus) with a trapped orbit class and ⟨ψ̇⟩_b ≠ 0 |
| Not covered | Collisions, the radial electric field (E × B drift, which matters in stellarators and must be added as a separate clause), finite orbit width, and turbulence; C2 alone is not a transport bound (`TransportBound` remains separate) |

### C5: `ThermalPerformance` (temperature on the same candidate)

**Operational C2/C5 (10 December 2026).** For a finite D–T pulse first choose a
`PlasmaLean.Contract.PulseSpec`. At each positive-radius control volume and each time through
the pulse, `FinitePulseTransport` checks separate D, T and electron particle balances and their
combined thermal energy budget. The available allowance includes the initial reserve and excludes
other identified losses. D–T fuel consumption uses the same fusion energy that counts towards
yield. `FinitePulsePerformance` adds pointwise core density and temperature floors, deposited
alpha heating, heating and fueling limits, edge temperatures, peak wall loads and the specified
output target. The burn interval may end while the device still has stored energy. An optional
effective-ripple test accepts a supplied dimensional rate law in its collisionality regime.

At each cut, a sufficient alternative uses energy-weighted first exits and separate first-exit counts for each species. The history must also account for sources, energy changes and any returns or arrivals used as credits. The allowance comes from the specified operating point and its initial stock. A rare loss can carry a large fraction of the energy. Piecewise constancy of the bounce action within orbit classes gives one physical route to low neoclassical losses when the transitions are treated. A simulation or experiment must still determine the relevant rates, including turbulent transport where present. [First-passage theorem and literature review](https://github.com/siddhartha-gadgil/PlasmaLean/blob/research/2026-12-09-chern-hodge-complex/notes/theory/shaped-wall-finite-first-passage.md) · [Piecewise omnigenous stellarators](https://doi.org/10.1103/PhysRevLett.133.185101) · [W7-X transport measurements](https://doi.org/10.1038/s41586-021-03687-w)

For any subinterval `[a,b]` of a successful pulse, `FinitePulsePerformance.wall_energy_interval` bounds the integrated wall flux by the duration times the chosen wall-flux limit. A measured cohort exceeding that budget rules out the same history through `not_performance_of_wall_energy`. The protected shaped-wall example specifies 1.5 seconds and measures gross incident charged energy at its material. Its 600 W/m² ceiling permits at most 900 J/m² in that interval. The Lean theorems `AlphaRecoilIncidence.no_operating_pulse` and `DeepSkippingStress.no_operating_pulse` apply this integral bound to two specified wall populations on the same reacting history. Each theorem requires the physical first-impact energy to enter the measured wall flux, the stated collision and momentum balances, and the absence of an additional inward force. A specular material may return incident energy to the gas, so the readout definition determines whether the test applies. The general finite-pulse contract still takes duration, loss allowances, wall limits and the desired output from the chosen operating specification.

A material failure on an early interval tests every pulse that includes that interval. An independently measured upper bound on fusion energy can test shorter gates on the same absorbed startup account. The theorem `BufferGainDuration.no_pulse_of_fuel_overlap` implements this duration split for the transmitting buffer, using the integral of deuteron density times triton density throughout the device. An operating input excludes a robust design when every otherwise admissible equilibrium and transport history at that input fails. The theorem `no_robust_transmitting_buffer` applies that quantifier to the preparation and physical bounds in N-408.

`Bridge.DesignContracts.withFinitePulse` uses the existing robust design entry point. The
physical realization relation must link the history to its equilibrium, geometry, species
profiles, reactivity, electric field, turbulent fluxes and wall deposition. A maintained state
is a separate goal from a positive fusion yield, absorbed plasma gain or net electric export.
Geometric chart and band results remain available for estimating fluxes. A partial or piecewise
action certificate alone supplies no thermal flux law. [Formal interface](https://github.com/siddhartha-gadgil/PlasmaLean/blob/main/PlasmaLean/Theory/Contract/FinitePulse.lean)

| Component | Required content |
| --- | --- |
| Candidate | The **same** decoded field, equilibrium and surfaces that satisfy C1–C4 (common witness), with the flux-surface geometry of that equilibrium (volumes, ⟨‖∇ψ‖²⟩) used in the transport model |
| Requirement | Core temperature T(0, t) ≥ T_burn (e.g. 10 keV) for t in the operating interval [0, T_op] (or all t ≥ 0), and temperature and heat flux at the edge and wall below stated wall and material limits |
| Power balance | Alpha heating from Bosch–Hale reactivity (enclosure supplied as a named law), bremsstrahlung with the Z_eff of a quasineutral composition (`PhysicalPlasma.composition`), auxiliary heating if any, and transport losses |
| Transport losses | Neoclassical part derived from C2 (an ε_eff or bounce-averaged-drift bound turned into χ bounds for thermal ions and electrons through a stated neoclassical law, e.g. 1/ν regime χ ∝ ε_eff^{3/2}); anomalous (turbulent) part a stated, supplied scaling (ISS04 with its renormalization factor, or an available-energy Â bound). Never hidden in a free constant |
| Solution | The transport solution either constructed (existence proved) or explicitly supplied as a hypothesis, stated in the scope of every claim; pressure equal to (not only bounded by) the force-balance pressure for a full consistency claim |
| Coupling | C2 couples into C5: poor omnigeneity means large 1/ν losses, which can make burn inaccessible (compare the proved Stellaris obstructions at measured renormalization factors) |
| Sanity | (1) witness: the Solov'ev budget results (`solovev_one_plasma_actual`), which satisfy the temperature clause for a **tokamak model** with a supplied transport solution, hence not C5 for a stellarator candidate; (2) obstruction: with the measured ISS04 renormalization the 0-D steady state is inaccessible (`stellaris_measured_fren_no_access_steady`); (3) monotonicity: increasing the loss (larger ε_eff or χ) cannot turn an inaccessible burn into an accessible one |
| Not covered | Profile control, impurity accumulation, alpha ash, density limits and exhaust, unless added as separate clauses |

## Architecture

Preserve the existing kernel → sanity checks → verified library architecture. The domain kernel is a set of definitions and law interfaces, distinct from Lean's logical kernel.

Suggested module groups, all initially inside the existing `PlasmaLean` library:

| Group | Purpose |
| --- | --- |
| `Kernel` | Euclidean domains, fields, species, physical constants, boundaries, model predicates, material-law interfaces |
| `Sanity` | Witnesses, limits, units, symmetry, conservation, and counterexamples to overbroad definitions |
| `Theory.Geometry / Equilibrium / Stability / Kinetic` | Derived mathematics |
| `Theory.Engineering` | Thermal, mechanical, electromagnetic, irradiation, and lifetime consequences |
| `Certificates` | Exact data, enclosures, checkers, and proved checker soundness |
| `Bridge` | Import conventions, reductions, certified reconstruction, and composition between models |
| `Design` | Operating specifications and concrete certified candidates |

Do not introduce additional project axioms. Put physical laws in structures/typeclasses and invoke them as hypotheses. Do not manufacture universal instances for empirical material laws. Prove simple consistent instances and existence witnesses to guard against vacuity. Allow the usual logical axioms already used by Lean/Mathlib; “no new domain axioms” is the relevant architectural restriction.

For each theorem record: declaration; source locator; hypotheses; units; boundary and regularity; norm; quantifiers; model; computational errors; empirical inputs; and remaining gaps. No scientific result becomes established merely by appearing in a typeclass field.

## Corrections to the starting notes

The original notes provide valuable directions, but the following refinements are necessary before formalization.

| Starting claim or suggestion | Precise replacement |
| --- | --- |
| Pressure surfaces “must be nested tori” | Force balance implies tangency. A connected, compact, orientable regular level surface carrying a nonvanishing tangent field has Euler characteristic zero, hence genus one. Compactness, absence of boundary, nonvanishing field, and connectedness must be checked. This does not produce a global nested foliation. |
| Global nonsingular Boozer coordinates | Use a flux annulus and circle-valued angles; treat the magnetic axis and any separatrix separately. Existence and regularity of the chart are theorem obligations. |
| `p = 0` is the vacuum limit | Zero pressure implies force-free balance `J × B = 0`. Vacuum additionally requires `J = 0`. A multiply connected vacuum region can carry nontrivial circulation without a single-valued scalar potential. |
| Exact quasisymmetry universally impossible in an asymmetric device | Extract the actual Garren–Boozer compatibility/overdetermination result for its chosen expansion and hypotheses. Counting equations alone is not a general impossibility proof. Distinguish different definitions of quasisymmetry. See [Garren–Boozer and Burby et al.](09-literature.md#geometry-equilibrium-and-symmetry). |
| Mercier positivity certifies plasma stability | State the exact local/asymptotic interchange criterion and sign convention. It does not cover every global, free-boundary, resistive, or kinetic mode. |
| A positive lowest discretized eigenvalue proves continuum stability | For a conforming trial space the minimum Rayleigh quotient is an upper bound on the continuum infimum. Certify omitted modes, cross terms, coefficients, boundary terms, and equilibrium error before claiming a lower bound. |
| `δW > 0` for every nonzero displacement is the automatic goal | Neutral/relabeling modes and continuous spectrum may preclude strict coercivity. Choose the quotient, observable, or nonnegative-energy conclusion supported by the model. |
| KAM ensures absolute persistence of nested surfaces | Appropriate KAM theorems preserve selected sufficiently nonresonant invariant tori under quantitative hypotheses. They do not fill the region with tori or guarantee particle confinement. |
| A radii polynomial needs a “negative root” | Require an admissible positive radius at which the appropriate polynomial is negative, plus contraction, domain, and fixed-point-to-equation conditions. |
| Filament curvature and example clearances ensure construction | Include finite winding packs, ribbon strain, forces, supports, heat, irradiation, ports, and tolerances. Source limits from the chosen material and machine. |
| Stellarators are immune to current-driven disruptions | They do not require a large inductive plasma current for confinement. Finite plasma currents and multiple instability mechanisms remain possible. |

The [BFKK paper](09-literature.md#stability-and-kinetic-theory) includes interface and vacuum terms; reproduce the appropriate full boundary formulation before extending a fixed-boundary result.

## The model hierarchy

Select a model by the phenomenon being certified, rather than making ideal MHD explain every effect.

| Model | Principal use | Additional obligations |
| --- | --- | --- |
| Magnetostatics with specified currents | Coil fields, forces, vacuum geometry | Finite conductor corrections, boundary/circulation data |
| Static isotropic MHD | Pressure/current equilibrium and large-scale stability | Domain, boundary, pressure/current profiles, regularity, model-validity regime |
| Resistive/two-fluid/anisotropic MHD | Reconnection, diffusion, pressure anisotropy, flows | Closure, dissipation, singular perturbation and wall models |
| Guiding-centre dynamics | Drift-orbit and energetic-particle confinement | Small gyroradius ordering, nonvanishing field, reduction error |
| Drift-kinetic/Fokker–Planck | Neoclassical transport, bootstrap current, ambipolar electric field | Collision operator, boundary conditions, conservation, profiles |
| Gyrokinetic dynamics | Microinstability and turbulent transport | Ordering, field equations, energy/free energy, nonlinear closure |
| Vlasov–Maxwell with specified collisions/sources | Higher-fidelity kinetic reference | Well-posedness, high-dimensional analysis, reduction theorems |
| Heat/elasticity/circuit/neutron transport | Component and reactor feasibility | Empirical constitutive laws, coupled source envelopes, life history |

Full-orbit Newton–Lorentz dynamics and Vlasov–Maxwell are also models; do not call one an exact statement of all physical reality. Reduction arrows require quantified theorems or explicit supplied error envelopes.

## Certificate composition

Let `a` describe coil/plasma/component geometry; let `θ ∈ U` collect correlated operating, manufacturing, and material parameters. The useful robust statement is typically

$$
\forall\theta\in U,\quad
\exists e_\theta,\quad
\operatorname{Equilibrium}(a,\theta,e_\theta)
\land \operatorname{Stability}(e_\theta,\theta)
\land \operatorname{Transport}(e_\theta,\theta)
\land \operatorname{Components}(a,e_\theta,\theta).
$$

All parts must use the same witness `eθ`. Independent proofs of `∃ e, Equilibrium e ∧ Stable e` and `∃ e, Equilibrium e ∧ Transport e` do not guarantee a common witness. Prefer a unique gauge-fixed equilibrium branch where possible, or carry the witness through dependent certificate records.

Suppose a proved reference form `qθ₀` has margin `c>0` in norm `V`. Identify all forms on the same admissible space, using a proved pullback when domains change. If a second theorem proves, for `L≥0`,

$$
|q_\theta(\xi)-q_{\theta_0}(\xi)|\le L\|\theta-\theta_0\|\|\xi\|_V^2,
$$

and `‖θ-θ₀‖≤R` for every `θ∈U`, then `LR<c` yields the robust margin `c-LR>0`. A diameter bound is an alternative only when `U` is bounded and `θ₀∈U`. The existence of such a norm-compatible perturbation estimate is a mathematical target, not an automatic consequence of continuity.

## First implementation targets

1. Define a small algebraic equilibrium interface with `μ₀ > 0` and exact force balance; prove field/current tangency.
2. Construct uniform-field, constant-pressure witnesses and a nonzero-current force-free example.
3. Define the certificate/assumption record without any physics-specific global theorem.
4. Formalize exact interval containment and one useful geometric or thermal bound.
5. Define an abstract symmetric energy form and prove the elementary conservation/coercivity theorem before implementing the continuum MHD bridge.

Continue through [08-roadmap.md](08-roadmap.md). Consult [09-literature.md](09-literature.md) for primary sources and an extraction protocol.

**C2 in Lean (2 November 2026, audit AC-1):** `Contract.OmnigeneityContract B Ω c κ` = `∃ F, BoozerModelOf B Ω c F ∧ BoozerModelOmnigeneity F c κ` (`Theory/Contract/BoozerModel`). The chart requirement of the specification is `BoozerChart` (vacuum Boozer form). The previous predicate, constraining only the Boozer model, is `BoozerModelOmnigeneity`; results about `exactQA`/`reactorQA` are model-level, not C2 for a field.
