/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSix
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreSample

/-! # Direct six-population equations on the same measured Maxwell pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

variable {τ b c a ρ H h δ e Bmax η minD Z F : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    {w : Sample d x y a α draw}


open Bath.Burn.Rel.Einstein ReactionLaw

/-- The thermal and daughter equations use the measured physical
fields of this very run. Each channel is computed on the same six
distributions, at the same point, without a momentum cutoff. -/
theorem Whole.six (q : Whole w ρ H h δ e Bmax η minD Z F) (p : ∀ i, 0 ≤ α i) :
    let k := a^2
    let f := distribution k w.run.cells
    let U := region k (Dilation.back (SI.light*w.Λ) ⁻¹' d.W)
    DiluteMaxwell.Equations a w.run ∧
    Six U k d.a.p w.P f (DiluteMaxwell.electric a w.run)
      (DiluteMaxwell.magnetic a w.run) α ∧
    readings k d.a.p w.P f = ReactionLaw.power k w.run.input.powers := by
  have m := q.exterior.protected_pulse
  have pk := pow_pos m.scale 2
  have j := ReactionLaw.six w.run pk p
  obtain ⟨_,em,e,b,_⟩ := q.pulse
  rw [e,b] at j
  exact ⟨em,j,readings_eq _ _ pk _⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
