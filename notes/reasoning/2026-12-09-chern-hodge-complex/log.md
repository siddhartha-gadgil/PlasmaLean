# Research log

9 December 2026. Three agents investigated curvature descent, finite shape control and complex-geometric fields, then independently tested the surviving Hopf and particle calculations. The [research trace](04_research_trace.md) identifies changes made during review. The [brief](05_research_brief.md) records the resulting mathematical claims.

From a checkout containing N-218 and this directory, with project Lean dependencies built, run the following commands at the repository root. The symbolic replay needs SymPy (tested with 1.14.0). The filled-wall replay uses the Python standard library.

```sh
lake env lean notes/reasoning/2026-12-09-chern-hodge-complex/lean/AngularEscape.lean
python3 -B notes/reasoning/2026-12-09-chern-hodge-complex/computations/action_curve.py
python3 -B notes/reasoning/2026-12-09-chern-hodge-complex/computations/filled_wall_screen.py
```

* The standalone Lean check printed only `propext`, `Classical.choice` and `Quot.sound` for all three theorems, including `PlasmaLean.Kinetic.AngularEscape.littlejohn_residence`. It assumes the Euclidean chart identities and the regular guiding-centre orbit. Their derivation for the holomorphic examples remains in the [mathematical note](angular-escape.md).
* The project axiom audit on the pre-existing compiled default library also passed. The standalone proof is outside its default imports.
* The exact symbolic replay reconstructs the degree-eight numerator, checks square-freeness and isolates the positive critical heights. It does not compute the Picard–Fuchs operator.
* Degree 16 and 18 Galerkin truncations gave 1.0424064 and 1.0424063 for the leading coefficient of the filled-wall winding. The signs and digits are exploratory. Proof requires uniform continuum estimates.
