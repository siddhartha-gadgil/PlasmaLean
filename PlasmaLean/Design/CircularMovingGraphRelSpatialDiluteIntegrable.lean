/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteControl

/-! # Scaling the integrated scalar stress and flux -/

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


variable {k D K : ℝ} {W : Set Space} {f : Space → ℝ}

theorem int_back (p : 0 < k) (m : MeasurableSet W) (i : IntegrableOn f W) :
    IntegrableOn (fun z => k⁻¹ * f (back k z)) (region k W) := by
  have a : IntegrableOn (f ∘ back k) (region k W) := by
    rw [region,← integrable_indicator_iff (m.preimage (back_meas k))]
    have h := ((integrable_indicator_iff m).2 i).comp_smul (inv_ne_zero p.ne')
    simpa only [show (back k ⁻¹' W).indicator (f ∘ back k) =
        (fun z => W.indicator f (k⁻¹ • z)) from funext fun _ => indicator_comp_right (back k)] using h
  exact Integrable.const_mul a k⁻¹

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
