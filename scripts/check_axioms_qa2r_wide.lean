module
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import all WideTube.DommaschkWideTubeRows000Band -- BATCH
/-! Axiom audit of the script-generated wide-tube modules (`generated/qa2r_wide/`, library
`QA2RWide`, note N-216). Run by `scripts/qa2r_wide/replay.py` after the build, once per batch:
the line marked `BATCH` is replaced by `import all` of the batch's modules and a plain `import` of
every other module of the manifest. A `module` file loads the `.olean` files of the exported
closure and the private parts of the `import all` modules only (a non-module file loads the
private parts of everything, Mathlib and PlasmaLean included).

Every visible declaration owned by a `WideTube` module may depend only on `propext`,
`Classical.choice` and `Quot.sound` (all declarations of the batch's modules, private ones
included; the exported ones of the others, whose axiom sets, recorded in the `.olean` files,
include the axioms of the private declarations they use); every module of the manifest is
imported; the three theorems of every slab module are named explicitly, so a missing slab fails
the audit. -/
-- The loop below is a program over all imported declarations, not a proof: no heartbeat limit.
set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : NameSet := {}
  let mut count : NameMap Nat := {}
  for m in env.allImportedModuleNames do
    if m.getRoot == `WideTube then
      modules := modules.insert m
      count := count.insert m 0
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := env.allImportedModuleNames[idx.toNat]!
      if m.getRoot == `WideTube then
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
        checked := checked + 1
        count := count.insert m (count.getD m 0 + 1)
  let mut slabs : Nat := 0
  for k in [0:332] do
    let digits := (toString (1000 + k)).drop 1
    let ns := (`PlasmaLean.Design).str s!"DommaschkWideTubeF{digits}"
    for t in ["abs_quadratic", "neg_le_quadratic", "field_bounds"] do
      unless env.contains (ns.str t) do throwError "Missing {ns.str t}"
    slabs := slabs + 1
  let expected := (← IO.FS.lines "generated/qa2r_wide/MANIFEST.sha256").size
  unless modules.size == expected do
    throwError "{modules.size} WideTube modules imported, the manifest lists {expected}"
  for (m, n) in count.toList do
    IO.println s!"module {m} {n}"
  logInfo m!"QA2R wide-tube axiom audit passed: {checked} declarations in {modules.size} \
    modules; {slabs} slabs with two-sided Jacobian bounds and field bounds."

#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Joined.steps
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Joined.field_bounds
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Joined.trajectory
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Lower.lower
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Tube.halfTube
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Tube.tube
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Tube.isOpen_region
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Tube.chain
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Tube.tube_certified
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Field.bounds
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Orbit.field_bounds
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Orbit.stays_in_tube
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Orbit.exists_orbit_stays_in_tube
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Band.band_contract
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Band.band_contract_restrict
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Band.band_contract_example
#print axioms PlasmaLean.Design.DommaschkWideTubeRows000Band.exists_seed
