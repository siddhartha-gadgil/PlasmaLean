/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTurnover

/-! # Fast-to-slow conversion on a common time, location and momentum mark -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


/-- A conversion changes momentum while fixing laboratory time and place. -/
def redraw (a : State × Space) : State := (a.1.1,a.1.2.1,a.2)

theorem redraw_meas : Measurable redraw := by unfold redraw; fun_prop

theorem redraw_map (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (e : Daughter (z.u 3) b P w 4 A κ) (D : Set Space) :
    ((slowed D z b w).prod b.ash.law).map redraw = created D y 3 := by
  ext T s
  let f := fun x : ℝ × Space => b.ash.law ((fun v => (x.1,x.2,v)) ⁻¹' T)
  have a : Measurable (fun p : (ℝ × Space) × Space => (p.1.1,p.1.2,p.2)) := by fun_prop
  have m : Measurable f := measurable_measure_prodMk_left (a s)
  rw [Measure.map_apply redraw_meas s,Measure.prod_apply (redraw_meas s),created_apply D y 3 s]
  change (∫⁻ y, f (site y) ∂slowed D z b w) = _
  rw [site_formula g e D m]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  rw [ash_slice g h,smul_apply,smul_eq_mul]

/-- A fresh, independently drawn ash momentum gives the exact law of
newborn thermal helium even when the incoming object is a full path. -/
theorem redraw_history {X : Type} [MeasurableSpace X] {ν : Measure X} {f : X → State}
    (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (e : Daughter (z.u 3) b P w 4 A κ)
    (m : Measurable f) (l : ν.map f = slowed D z b w) :
    (ν.prod b.ash.law).map (redraw ∘ Prod.map f id) = created D y 3 := by
  rw [← Measure.map_map redraw_meas (m.prodMap measurable_id),
    ← Measure.map_prod_map _ _ m measurable_id,Measure.map_id,l,redraw_map g h e]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
