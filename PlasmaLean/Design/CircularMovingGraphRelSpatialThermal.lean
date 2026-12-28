/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialSlice

/-! # Physical identification of the SI thermal slots -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- The SI thermal slots coincide with the actual phase densities and
unrestricted signed reactions after restoring density and length units. -/
structure Thermal {W : Set Space} (s : SI.System W) (b : Calibrated) (P : Parameters)
    (u : ℝ → Space → Cell) : Prop where
  density : ∀ i t x, Matches (s.u i).R i.castSucc.castSucc
    (fun y => 10^20 * u t (SI.light⁻¹ • x) y) ((s.u i).f t x)
  source : ∀ i t x, Matches (s.u i).R i.castSucc.castSucc
    (fun y => 10^20 * rawLaw b P (u t (SI.light⁻¹ • x)) y) ((s.u i).S t x)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
