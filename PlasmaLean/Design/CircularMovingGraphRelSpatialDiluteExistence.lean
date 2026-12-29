/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteFamily

/-! # Existence with a protected magnetic ceiling chosen after the geometry -/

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


/-- The pulse length and size have no prescribed upper bound.
The field ceiling holds on the dilated protected tube. -/
theorem existence (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) (M : ℝ) :
    ∃ (d : Device τ b) (ρ : ℝ), M < d.l ∧ 0 < ρ ∧ d.Ideal ∧
      ∀ Bmax : ℝ, 0 < Bmax → Family d ρ Bmax := by
  obtain ⟨_,_,_,_,_,_,_,_,w⟩ := ten_second_bands τ b pt pb
  obtain ⟨d,_,big,_,_,_,_,_,_,_,_,_,σ,pσ,_,F,_,_,u⟩ := w 1 zero_lt_one M
  exact ⟨d,σ,big,pσ,d.ideal,fun _ p => family d (u.mono fun _ q => q.2) p⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
