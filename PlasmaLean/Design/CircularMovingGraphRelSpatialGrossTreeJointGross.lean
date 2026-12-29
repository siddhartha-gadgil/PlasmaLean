/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPositive

/-! # Restore the measured gross fast-alpha source on its cap -/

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


def gross (y : SI.System W) (i : Fin 4) (a : State → ℝ) (x : State) :=
  signed y i x + a x * plasma y i x

def injected (D : Set Space) (y : SI.System W) (i : Fin 4) (a : State → ℝ) :=
  weight (box D y i 0 10) (gross y i a)

theorem gross_meas (y : SI.System W) (i : Fin 4) (m : Measurable a) :
    Measurable (gross y i a) := (signed_meas y i).add (m.mul (plasma_meas y i))

theorem Daughter.alpha_gross
    {A : PhaseMoment.Field Space} (h : Daughter (z.u 3) b P w 4 A κ)
    (t : ℝ) (x : Space) :
    ∀ᵐ v ∂volume, (10:ℝ)^20 * (rawLaw b P (w t (Spatial.back x)) (4,v) +
      slowdown b (w t (Spatial.back x)) v) =
      (ball (0:Space) (z.u 3).R).indicator
        (fun v => gross z 3 (conversion b w) (t,x,v)) v := by
  filter_upwards [h.phase t x,h.source t x] with v f s
  rw [mul_add,s]
  have j : 10^20 * slowdown b (w t (Spatial.back x)) v =
      conversion b w (t,x,v) * (10^20 * w t (Spatial.back x) (4,v)) := by
    unfold slowdown conversion
    ring
  rw [j,f]
  by_cases k : v ∈ ball (0:Space) (z.u 3).R
  · simp only [indicator_of_mem k,gross,signed,plasma,density,part,Pi.one_apply,one_mul]
  simp only [indicator_of_notMem k,mul_zero,zero_add]

theorem Daughter.alpha_slice
    {A : PhaseMoment.Field Space} (h : Daughter (z.u 3) b P w 4 A κ)
    (t : ℝ) (x : Space) :
    birthA b P (w t (Spatial.back x)) =
      (PhaseMoment.cap (z.u 3).R).withDensity (fun v =>
        ENNReal.ofReal (gross z 3 (conversion b w) (t,x,v))) := by
  unfold birthA momentum PhaseMoment.cap
  rw [← withDensity_indicator measurableSet_ball]
  apply withDensity_congr_ae
  filter_upwards [h.alpha_gross (z:=z) t x] with v e
  rw [e]
  by_cases k : v ∈ ball (0:Space) (z.u 3).R
  · rw [indicator_of_mem k,indicator_of_mem k]
  rw [indicator_of_notMem k,indicator_of_notMem k,ENNReal.ofReal_zero]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
