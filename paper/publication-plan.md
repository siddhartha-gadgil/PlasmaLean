# Two papers on finite windings and kinetic evolution

Editorial assessment of 29 December 2026. The [long manuscript](circular-stellarator.pdf) is a common technical reference. The two articles should each have their own question, statement, proof, comparison with prior work and audit trail. The mathematical boundary is the release of the plasma. The equilibrium in the first article supplies initial data for the second. After release the kinetic system does not maintain either pressure jump by assumption.

## A. Finite windings and ideal stability

**Recommendation.** Fix the main theorem now. Improve its exposition, audit the hypotheses and circulate the paper for review. A proof of general nonlinear evolution would be a further paper.

Use [`coil_wall_minimum`](../PlasmaLean/Design/CircularMovingGraphWallCoilMinimum.lean) at [aece0a36](https://github.com/siddhartha-gadgil/PlasmaLean/commit/aece0a36464f13e48964784839fb085b25371449). It places both magnetic tori, the balanced interfaces, the winding, the energy comparison and the linear evolution on the same geometry. No ten-second flight distance enters. The closest journal precedent is the construction of stepped-pressure equilibria and vacuum fields by [Enciso, Luque and Peralta-Salas](https://ems.press/journals/jems/articles/13816001). Identify the new simultaneous conclusions with precision.

Before circulation, a reader should be able to do all of the following.

1. Trace the pressures, the free parameters and the order of choices through the vacuum approximation, the displacement of both interfaces and the winding. Explain the distinction between the two sheet currents, their cancellation and the volume current inside each winding tube.
2. Check the wall geometry and the class of competitor displacements. State what is held fixed in the potential comparison, give the smallness norm, and identify the norm controlled by the quadratic form.
3. Verify the phase space, generator domain, boundary conditions and conservation law for the unforced linear group. Distinguish the exact energy comparison from existence and stability for general nonlinear moving interfaces. Identify any manuscript-only arguments in the text, including any different choice of wall.

## B. Coupled kinetic evolution

**Recommendation.** Maintain a dated draft alongside the research. Set one fixed-density ten-second theorem as the baseline. Extend it when a result improves those hypotheses, reconciles measurements on one solution, or gives an independently interesting theorem with a different regime. A short complete proof of the limiting equations is more valuable here than additional diagnostics.

| Question for the audit | What the reader should be able to check |
| --- | --- |
| What is the initial datum? | The kinetic pressure matches the stress balance. The magnetic sheets at launch do not arise from the initial kinetic current. Show how the weak Maxwell equation treats the release. |
| Which collision and reaction laws? | Give the six populations, momentum and angular diffusion coefficients, the behavior at zero momentum, the gated pair law, removal and injection, and the prescribed controller. Separate assumptions in the model from approximation cutoffs proved inactive. |
| What is common? | List the order in which geometry, preparation, sensor, fit, rates, perturbations and length can be chosen. Distinguish one geometry, one scale for finitely many scenarios, one solution carrying several records and bounds for every already existing solution. |
| Why does a solution exist? | Prove compactness and identify products in the weak equations, initial traces, the energy relation and high momentum control. Explain where a path representation is used and where it is a consequence. Existence alone does not give uniqueness or continuous dependence. |
| Where does the small loss come from? | Exhibit the spatial dilation, the causal gap greater than 2,997,924,580 m, the volume denominator and the distinction between signed transport, gross crossings and first exits. This regime leaves confinement over many transits of a bounded vessel open. |
| What is paid? | Specify the energies and units in the gain ratio. Separate absorbed energy from electricity. Identify the assumptions on photon transport, heat capture, wall loads and external work. Keep dilution, long duration, chosen scattering rates and their radiation allowance separate from the fixed-density claim. |

Compare the solution and compactness arguments with [DiPerna and Lions](https://onlinelibrary.wiley.com/doi/abs/10.1002/cpa.3160420603) and [Arsénio and Saint-Raymond](https://www.numdam.org/articles/10.1016/j.crma.2013.04.025/). Explain which estimates must be re-established for the present collision and source operators.

## Journal choices

- **A.** Consider *Journal of the European Mathematical Society* first if the independent mathematical review confirms a substantial advance over its [direct precedent](https://ems.press/journals/jems/articles/13816001). Check [the instructions](https://ems.press/journals/jems/submit) for the twelve-month interval per author and the recommendation of *Memoirs of the EMS* for papers over 80 pages. *Archive for Rational Mechanics and Analysis* is another strong fit, especially if the focus is the free-boundary argument and the energy principle. See its work on [magnetic topology](https://link.springer.com/article/10.1007/s00205-024-02078-5).
- **B.** Start with [*Kinetic and Related Models*](https://www.aimsciences.org/krm), which publishes [relativistic Vlasov–Maxwell analysis](https://www.aimsciences.org/article/doi/10.3934/krm.2016005). Consider *Communications in Mathematical Physics* if the proof yields a general kinetic theorem with significance outside this example. Compare its [sharp asymptotic results](https://link.springer.com/article/10.1007/s00220-019-03604-3). Reserve [*Journal of Plasma Physics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/information/author-instructions/preparing-your-materials) for a version with a clear physical advance on confinement or transport.

These are assessments of fit. Have both authors review and approve the work, document contributions and AI use, check related-paper overlap, cite the longer report and disclose it to the editor. Check current venue requirements at submission, including [EMS Press ethics](https://ems.press/code-of-conduct) and [AI policy](https://ems.press/ai-policy) or [KRM instructions](https://www.aimsciences.org/krm/submitapaper).

## Reproducing the baseline locally

The [audit](../scripts/circular/check_articles.lean) prints each statement, checks all its axiom dependencies and counts the reachable project declarations through types and values. The counts below use the proof snapshot [aece0a36](https://github.com/siddhartha-gadgil/PlasmaLean/commit/aece0a36464f13e48964784839fb085b25371449).

| Root set | Project declarations | Project modules |
| --- | ---: | ---: |
| A · `coil_wall_minimum` | 14,361 | 2,600 |
| B · `ten_second_device`, `ten_second_uncut_readings`, `ten_second_round_scenarios` | 34,938 | 5,254 |

The two sets share 14,155 declarations, including generated ones. Cite the exact inputs from A in B and give a standalone explanation of them. Counting dependencies does not certify the interpretation of definitions or identify the mathematical novelty. Only `propext`, `Classical.choice` and `Quot.sound` passed the axiom check.

Use the repository toolchain and dependencies. The following commands run locally and may require substantial memory and time. If compatible build products are present, run the last command alone.

```sh
lake build PlasmaLean.Design.CircularMovingGraphWallCoilMinimum \
  PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds \
  PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice \
  PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios
lake env lean -DwarningAsError=true scripts/circular/check_articles.lean
```
