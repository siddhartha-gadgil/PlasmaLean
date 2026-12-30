# Audit record and use of the fixed stellarator standard

**Private · 27 December 2026 · STELLARATOR-1.0-20261227**

Read [the 15-page specification](Stellarator-standard.pdf) or its [source](fixed47/Standard.md). They express one standard. The [numeric file](fixed47/limits.json) implements part of it. The checks cannot authorize machine operation. Earlier research is historical. The only active hardware class is the supported external stellarator defined on pp. 8–11.

## Decision trail

The 21 December brief defines success. I chose one compact engineering class using actual Wendelstein 7-X construction as the scale. Additional restrictions are deliberate search choices. For example the five nominal periods, 5.5 m mean radius ceiling, 16 m by 5 m machine core, fixed external coil families, specific controllers and one-gyrotron loss test fix the search space. The project geometry limits include shields and supports as defined on p. 8. No integrated device with these simultaneous ratings is asserted. The settings do not enlarge the published operating authority of any experiment.

| Input | Evidence checked | Decision |
|---|---|---|
| Main and trim magnets | Rummel, Bykov, Wanner, Jaksic, Füllenbach | Keep the finite construction and ceilings. Test real strength, tolerances, quench and coupling. |
| Exhaust | Boscary, Smirnow, Grulke | Use conservative combined surface limits and the element limit simultaneously. Account for volumetric heating independently. |
| Feedback and fuel | Krier, Wegner, Bozhenkov, Schlisio | Hold equipment and input ratings fixed. Optimize only the calibrated settings, injection schedule and causal policy. A gas maximum from one system does not qualify another valve. |
| Duration | W7-X 20250520.011 and LHD 131059 | Use actuator, heat and diagnostic evidence. No transfer of performance or plasma profiles. |
| D–T | Maggi and the JET team | Keep a separate nuclear safety gate. Tighter project accounting ceilings do not grant authorization. |
| Physics | Braams–Karney, de Souza, FENDL, AMJUEL, EIRENE, ADAS | Fix the parent equations, physical exchange rules, data policy and reference operators. Require bounded discrepancy on the same history. |
| Comparator | JT-60U proceedings, CICLOP conventions, W7-X and JET | Keep the maximum rule. The comparable peak audit is still open. No record is certified. |

See [source fingerprints](fixed47/sources.tsv) for the consulted versions of all 27 public references linked in the standard. Each hash describes the local PDF or page used, including author copies where applicable. A public identifier may point to a publisher page or a newer rendering. The fingerprints record provenance. They are not an uncertainty analysis or a copy of every required coefficient table.

## Second, adversarial review before the freeze

The first pass independently checked [kinetics](physics47.md), [engineering](hardware47.md) and [metering](accounting47.md). The same three reviewers then tested the consolidated draft for inconsistencies. These changes are incorporated in v1.0.

1. Use an actual closed circuit with leads, returns and projected charging errors. Test every full meridian, including current outside closed surfaces.
2. A fixed geometric tube gives the central volume without assuming a perfectly nested interior. At 5.5 m mean radius its section radius is between 67.86 and 67.87 mm. Apply the rest-frame correction before phase or spatial averaging. Remove the unresolved low-energy nonthermal component conservatively.
3. Evaluate all moments with consistent phase weights. The derivative must commute or incur its own correction. Split electromagnetic work after taking the product and integrating. Freeze continuous force families, microscopic event grouping, charged kinetic moments of model discrepancies and the coherent versus incoherent radiation partition.
4. Avoid duplicate neutron equations, duplicate electromagnetic heating and duplicate mechanical dissipation in the heat equation. Require nonempty joint input sets, differential kernels and domain coverage.
5. Count every tritium-bearing case, including D–D production. Distinguish instantaneous tritium inventory from rolling throughput, including repeated processing.
6. Close the pellet mass and propellant loopholes. Include sampling phase, calibration, cross-coupling and measured valve variation. A rate or a recovery example cannot replace the complete actuator law.
7. Require joint normal disturbances including a lost gyrotron. A protective shutdown under additional faults protects the plant. It cannot complete an aborted performance interval.
8. Keep measured and nominal engineering inputs separate. No extrapolation from a cooling test, a component current limit or a short pulse to a qualifying plant.

## What is frozen, and what is unknown

The mathematical problem is **set-valued** wherever physical data have uncertainty. A design and causal policy are chosen before the admissible realization. The realization includes actual coefficient functions and fabrication outcomes. All state equations and constraints use the same realization. A controller receives only its allowed observations. Unknown physical response remains a verification obligation, never a design control.

The nominal Coulomb logarithm of 15 is a bookkeeping choice. A validation bound on the deviation of the physical operator from that reference is compulsory. Similarly, the data rule fixes how nuclear, atomic, surface and structural inputs enter. There is no fully populated, validated input deck for a new machine yet. In particular, angle-dependent product data, edge return kernels, material and support properties under load and irradiation, diagnostic clocks and gains, all actuator transfer functions and physically reachable perturbations still need qualification. A ranking under nominal data is exploratory. Inventing values for unknowns, changing the score, weakening a limit, omitting a failed perturbation or introducing new hardware is outside the search.

The highest comparable short triple product remains to be established. The number 3.06 × 10²¹ is the lowest threshold allowed by the rule. A successful historical comparison must document the upper reference it used. Failure of all designs in this hardware class would leave the broader impossibility question open.

## Running the offline checks

From the directory containing this file, use Python 3.10 or later. The numerical checks use only the standard library.

~~~sh
python -B fixed47/check.py
python -B fixed47/tests.py
python -B fixed47/check.py --template Q
python -B fixed47/check.py --template R
python -B fixed47/check.py path/to/filled-record.json
~~~

The blank templates intentionally fail until filled. Each case ID names one installation, state, route, policy and joint disturbance file. Evidence strings must refer to independently reviewed documentation. The program checks presence only. Exact integers, decimal strings and JSON decimals are supported. Use SI except as marked. The upper and lower maps are certified outward enclosures of actual plant values over the designated normal or fault scope. Use physical dimensions, integrated quantities and local extrema as named. For a fitted pellet unit specify fuel, [lower, upper] diameter, length and speed, minimum spacing, programmed trigger and helium propellant. With no such unit use zero injectors and null pellets. The hardware and challenge definitions are copied unchanged. The latter describe tests to run, never proof that they passed.

Cells cover consecutive **closed** time intervals in seconds from zero. Enclose the entire interval, all permitted realizations and both limiting values at every jump. A point observation is insufficient. For Q provide minimum D–T release and maximum gross input. For R provide a justified upper comparable peak, minimum central pressure product, inventory range, source and signed derivative ranges and independent gross loss bounds. The checker requires both loss enclosures to establish the test and checks possible inventory drift from cell to cell. This conservative screen may remain inconclusive when correlated, sharper proofs suffice. It never returns a physical certificate. Use the official standard for the complete review. A contradiction between documents or software must be recorded and resolved before relying on the affected inference.

The freeze records SHA-256 fingerprints of the Markdown standard, structured limits and source inventory. The pinned digest of that list is `9fc95bf950c6186e0ea83cd2be11fae75db6baa578a8501c78e51e0a564c543a`. The check detects accidental edits. It provides no signature or operational authorization. To reproduce the PDF use Python, Pandoc, XeLaTeX, Poppler, P052 and Noto Sans in the supplied environment.

~~~sh
python -B fixed47/render.py
~~~

The small release includes these checks and the four cited private project papers. The full research archive also retains historical work. Those papers and older calculations supply tests, never an alternate specification.
