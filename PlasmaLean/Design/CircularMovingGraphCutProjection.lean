/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutReadout
public import PlasmaLean.Design.CircularMovingGraphCutGauss

/-! # One electric observation and signed transport history per spatial solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

/-- Net electric charge from both fuel species, electrons and both
helium populations. The neutral products carry no charge. -/
def Thermal.charge (f : Thermal) (fast : ℝ → Space → ℝ) (t : ℝ) (z : Space) :=
  1.602176634e-19 * (f.ρ 0 t z + f.ρ 1 t z - f.ρ 2 t z + 2*(f.ρ 3 t z + fast t z))

/-- One set of observations of a solution, before assigning any history
or deciding how to represent a weak flux at exceptional times. -/
structure State where
  thermal : Thermal
  fast : ℝ → Space → ℝ
  field : ℝ → Space → Space
  signals : Signals

variable {R ε : ℝ} {bad : Set Space} {k : Finset (Fin 3 → ℤ)} {Z : Type*}

def State.charge (z : State) := z.thermal.charge z.fast

structure State.Admissible (z : State) (A O W E bad : Set Space) (R M ε : ℝ) : Prop where
  gauss : Gauss W 10 ε z.charge z.field
  data : ∃ T, ∃ hT : T ∈ Icc (15:ℝ) 15.01, ∃ x : Retain.Layer T hT 0.01,
    ∃ y : Retain.Layer T hT 0.009, SpatialData x y A O W E bad R M z.signals z.thermal

/-- Fix the projection simultaneously for a whole class of solutions Z.
The field law uses the weak normal trace of the actual electric field.
The fluxes, inventories and integrated input tests use this same output. -/
theorem Readout.project {n : Nested A O E B U} (a : Readout n k W bad R M L)
    (sub : E ⊆ W) (state : Z → State)
    (valid : ∀ z, (state z).Admissible A O W E bad R M ε)
    {p : Plant} (safe : p.Safe) :
    ∃ o : Observation U W 10 ε Z, ∀ z,
      o.solves z ∧ o.charge z = (state z).charge ∧ o.field z = (state z).field ∧
      Passed n (state z).signals (state z).thermal k L
        (electric U ε (state z).charge) (o.history z) ∧
      o.kinetics.Matches (o.history z) := by
  have g (z : Z) : ∃ h, Passed n (state z).signals (state z).thermal k L
      (electric U ε (state z).charge) h := by
    obtain ⟨T,b,x,y,data⟩ := (valid z).data
    exact a data _ safe
  choose H ok using g
  let o : Observation U W 10 ε Z := {
    solves := fun z => (state z).Admissible A O W E bad R M ε
    history := H
    charge := fun z => (state z).charge
    field := fun z => (state z).field
    law := fun z _ => (valid z).gauss
    readout := fun z _ => (ok z).electric_eq }
  exact ⟨o,fun z => ⟨valid z,rfl,rfl,ok z,o.matches_history n sub (z := z) (valid z)⟩⟩

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
