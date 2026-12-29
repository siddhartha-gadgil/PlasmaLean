# A ten-second kinetic–Maxwell pulse from a stepped stellarator equilibrium

[Read the printable draft](main.pdf) · [LaTeX source](main.tex) · [Companion article on finite coils and the ideal energy minimum](../finite-coils/)

AI-assisted working draft for review. OpenAI Codex and ChatGPT assisted with research, mathematical development, Lean proof generation and drafting. Independent review is pending.

## What to check

The main result concerns a particular gated six-population model. Two pressure sheets of a coil-supported magnetic equilibrium are released into the kinetic–Maxwell equations. The discharge starts with zero particle current. A comparison near the sheets gives a momentum bound independent of the spatial enlargement. Causal separation protects the homogeneous reacting regions for ten seconds.

| Question | Reading |
|---|---|
| What is prescribed at launch and what moves? | [Theorem 1.1 and magnetic input](launch.tex) |
| Which collision rates, active windows and sources enter the weak equations? | [Model and energy identities](model.tex) |
| How is the burn certified beyond a rate at the initial temperature? | [Incident windows, depletion and stored fast-ion energy](calibration.tex) |
| What removes the auxiliary momentum stop? | [Compactness](compactness.tex), [planar solution](sheet.tex), [three-dimensional comparison](comparison.tex) |
| Which counts and fluxes are measured on the same solutions? | [Spatial estimates, cuts and energy](observations.tex) |
| What is testable, and what changes for a longer pulse? | [Fast helium, local heat extraction, radiation and dilution](physics.tex) |
| What does a formal statement about a common device give? | [Quantifiers, assumptions and Lean guide](proofs.tex) |

The gain counts accepted events at 17,589 keV each on an absorbed input of 50 keV per initial electron, including preparation loss. It excludes plant costs, field preparation, extraction power and electricity conversion. The model specifies the controller, free–free loss, angular diffusion, product directions and conversion clock. Net cyclotron escape is absent from the main law. The additional cooling and photon tests state their own assumptions. There is no effective laboratory size estimate, solution uniqueness theorem or engineering claim.

## Revision ledger

Each article link points to the source file at its own immutable revision. Search that file for the printed declaration name or its final component in the enclosing namespace.

- The [reference monograph](https://github.com/siddhartha-gadgil/PlasmaLean/tree/99291fb00b251da79b59c5e0668d4c149f3139ad/paper) records progress through [31f27910](https://github.com/siddhartha-gadgil/PlasmaLean/tree/31f279106ef49b34a0edcc6ef3f06da5cc5dd9f0).
- The article's [common-device theorem at eefdd08f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/eefdd08f926ffcb63e22e4bf40c4a4856291ea3d/PlasmaLean/Design/CircularMovingGraphRelSpatialCommonDevice.lean) shares the winding and stored wall. Each pulse property retains its own scale and solution quantifiers. The simultaneous witnesses carry additional hypotheses.
- At [fc2a9f7f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/fc2a9f7f153ad2885fd0ff7e1fb7feb87be60f16/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionNominal.lean) the physical reaction law, six weak equations and measured powers are tied to the same data. [The longer experiment](https://github.com/siddhartha-gadgil/PlasmaLean/blob/fc2a9f7f153ad2885fd0ff7e1fb7feb87be60f16/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteReactionPulse.lean) changes size, clock, density and rates.
- At [c9486d1f](https://github.com/siddhartha-gadgil/PlasmaLean/blob/c9486d1f4248f5a2eea4643691e422d6e322dc18/PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoolingMeasured.lean) the local cooling allowance and escape tests distinguish equality of all six source slots from an energy-only identity.

- At [5c73158c](https://github.com/siddhartha-gadgil/PlasmaLean/blob/5c73158cb8d769a21ccdb1006407fec3ecb55bf3/PlasmaLean/Design/CircularMovingGraphRelDiagnosticVolumes.lean) the measured fast-helium inventory and neutron birth rate obey the same diagnostic on any protected positive-volume region, including mixtures of both zones.

- At [172a88a8](https://github.com/siddhartha-gadgil/PlasmaLean/blob/172a88a8501c8f09ea262dc54e33d360da4bbccc/PlasmaLean/Design/CircularMovingGraphRelDiagnosticInstruments.lean) the same reading is available from the total helium spectrum with explicit energy thresholds and instrument errors.

## Reproducibility

For the printable paper run the following in this directory with a recent TeX Live installation. The build needs no network access or Lean installation.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=/tmp/kinetic-pulse-build main.tex
pdfinfo -url /tmp/kinetic-pulse-build/main.pdf
~~~

For a local proof replay use a separate checkout at the desired revision, with the repository toolchain Lean 4.37.0 and its pinned Tau Ceti dependency. Fetch the package cache with the repository setup procedure. From the root of the checkout, the following commands check the entry points. Use the matching revision above for each later module.

~~~sh
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialCommonDevice
lake env lean scripts/circular/check_articles.lean
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionNominal
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionPulse
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingMeasured
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticSample
lake build PlasmaLean.Design.CircularMovingGraphRelDiagnosticInstruments
lake build PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyUnion
~~~

The article audit script checks selected ingredient theorems. The more extensive local audit uses the imports in [scripts/check_circular.lean](../../scripts/check_circular.lean). It is a large computation. Link checks compare cited declaration names against the imported Lean modules at the respective revisions and the actual URLs emitted into the PDF. They cannot establish the correctness of the prose or validate a constitutive law. The local first-wave energy expansion is a paper proof. The comparison with a continuously slowing population is an additional argument on the same neutron-source history. The Maxwellian reactivity is a separate scale check.
