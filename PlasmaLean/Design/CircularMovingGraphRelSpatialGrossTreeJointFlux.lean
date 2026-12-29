/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAshStock

/-! # The conversion measure has the same local particle count -/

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


def exitsDensity (z : SI.System W) (b : Calibrated)
    (w : ℝ → Space → Mild.Cell) (y : State) :=
  plasma z 3 y * conversion b w y

theorem exits_density_meas (g : Operation.Cells P M L w) (z : SI.System W) (b : Calibrated) :
    Measurable (exitsDensity z b w) := (plasma_meas z 3).mul (conversion_meas g b)

theorem exits_local (e : Daughter (z.u 3) b P w 4 A κ) (t : ℝ) (x : Space) :
    (∫ v, exitsDensity z b w (t,x,v) ∂PhaseMoment.cap (z.u 3).R) =
      turnover b (w t (Spatial.back x)) := by
  unfold PhaseMoment.cap
  rw [← integral_indicator measurableSet_ball,turnover,Operation.transfers,rawFast,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [e.phase t x] with v p
  have k : (ball (0:Space) (z.u 3).R).indicator
      (fun v => exitsDensity z b w (t,x,v)) v =
      ((ball (0:Space) (z.u 3).R).indicator ((z.u 3).f t x) v) * conversion b w (t,x,v) := by
    by_cases h : v ∈ ball (0:Space) (z.u 3).R
    · simp only [indicator_of_mem h,exitsDensity,plasma,density,part,Pi.one_apply,one_mul]
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [k,← p]
  unfold conversion
  ring

theorem exits_bounds (g : Operation.Cells P M L w) (z : SI.System W) (b : Calibrated)
    (t : ℝ) (x : Space) :
    ∀ᵐ v ∂PhaseMoment.cap (z.u 3).R, exitsDensity z b w (t,x,v) ∈ Icc 0 ((z.u 3).M * 3) := by
  filter_upwards [(z.u 3).bd t x] with v h
  have a := conversion_bounds g b (t,x,v)
  simp only [exitsDensity,plasma,density,part,Pi.one_apply,one_mul]
  exact ⟨mul_nonneg h.1.1 a.1,mul_le_mul h.1.2 a.2 a.1 (z.u 3).nonneg⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
