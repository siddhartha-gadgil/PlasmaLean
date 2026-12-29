/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteResidual
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStress

/-! # Small force residuals relative to the diluted pressure scale -/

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

/-- Z and F are fixed before choosing the physical size. The two
bounds include the disturbed layers at all times. The reference
pressure and the permitted force per volume both divide by a². -/
theorem Whole.balance (q : Whole w ρ H h δ e Bmax η minD Z F) :
    StressBound a w.run Z ∧ Residual a w.run F := by
  have u := q.exterior.protected_pulse
  have pk := sq_pos_of_pos u.scale
  constructor
  · intro t ht X Y hx hy
    obtain ⟨m,v⟩ := Dilute.pressure u.scale u.positive w.record.pressure t ht X Y hx hy
    exact ⟨m,v.trans (div_le_div_of_nonneg_right q.pressure.le (sq_nonneg _))⟩
  unfold Residual
  intro W t ht X hx ψ c k s b
  obtain ⟨m,v⟩ := residual u.scale u.positive w.record.force t ht X hx ψ c k s b
  exact ⟨m,v.trans (div_le_div_of_nonneg_right q.force.le pk.le)⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
