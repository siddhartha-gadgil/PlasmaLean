/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointDuration

/-! # Source measures under momentum normalization -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


theorem weighted_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {g : X → Y} {f : Y → ℝ≥0∞} (j : Measurable g) (m : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply j hs,withDensity_apply _ (j hs),withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_map (m.indicator hs) j,← lintegral_indicator (j hs)]
  rfl

theorem map_scale (p : 0 < a) {f : Space → ℝ} (m : Measurable f) :
    ((PhaseMoment.cap R).withDensity (fun v => ENNReal.ofReal (f v))).map
      (fun v : Space => a • v) =
    (PhaseMoment.cap (a*R)).withDensity
      (fun v => ENNReal.ofReal ((a^3)⁻¹ * f (a⁻¹ • v))) := by
  let h := fun v => ENNReal.ofReal (f (a⁻¹ • v))
  have l : Measurable h := (m.comp (measurable_id.const_smul a⁻¹)).ennreal_ofReal
  have e := weighted_map (PhaseMoment.cap R)
    (g:=fun v : Space => a • v) (by fun_prop) l
  rw [cap_scale p,withDensity_smul_measure,← withDensity_smul _ l] at e
  convert e using 2
  · congr 2
    funext v
    simp [Function.comp,h,inv_smul_smul₀ p.ne']
  · funext v
    exact ENNReal.ofReal_mul (by positivity)

theorem NeutronObserver.slice {z : SI.System W} (n : NeutronObserver z u κ)
    (t : ℝ) (x : Space) :
    sourceSlice (z.u 3) t x = (sourceSlice u t x).map (fun v : Space => ratio • v) := by
  have m : Measurable (u.S t x) := u.source.comp
    (show Measurable (fun v : Space => ((t,x),v)) by fun_prop)
  unfold sourceSlice
  rw [n.radius,n.source,map_scale ratio_pos m]
  rfl

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
