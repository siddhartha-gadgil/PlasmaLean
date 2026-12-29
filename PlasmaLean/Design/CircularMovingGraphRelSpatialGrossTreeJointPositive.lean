/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointHazard

/-! # Algebra of the common birth and conversion intensity -/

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


theorem residual_eq {f s c : ℝ} (j : 0 ≤ f) (k : 0 ≤ c) (h : 0 ≤ s + c * f) :
    f * residual f s c = f * c - max (-s) 0 := by
  have e : max (-s) 0 ≤ f * c :=
    max_le (by linarith only [h]) (mul_nonneg j k)
  rcases j.eq_or_lt with l | l
  · have u : max (-s) 0 = 0 := le_antisymm (by simpa [← l] using e) (le_max_right ..)
    rw [← l,zero_mul,zero_mul,u,sub_zero]
  have v := (div_le_iff₀ l).mpr (e.trans_eq (mul_comm _ _))
  rw [residual,max_eq_left j,max_eq_right (sub_nonneg.mpr v),mul_sub,
    mul_div_cancel₀ _ l.ne']

theorem residual_balance {f s c : ℝ} (j : 0 ≤ f) (k : 0 ≤ c) (h : 0 ≤ s + c*f) :
    ENNReal.ofReal (s + c*f) = ENNReal.ofReal s +
      ENNReal.ofReal f * ENNReal.ofReal (residual f s c) ∧
    ENNReal.ofReal f * ENNReal.ofReal c = ENNReal.ofReal (-s) +
      ENNReal.ofReal f * ENNReal.ofReal (residual f s c) := by
  have l : 0 ≤ f * residual f s c := mul_nonneg j (le_max_left ..)
  have b : s + c * f = max s 0 + f * residual f s c := by
    rw [residual_eq j k h]
    rcases le_total 0 s with u | u
    · rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u)]
      ring
    rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u)]
    ring
  have e : f*c = max (-s) 0 + f * residual f s c := by
    rw [residual_eq j k h]
    ring
  rw [← ENNReal.ofReal_mul j,← ENNReal.ofReal_mul j,b,e,
    ENNReal.ofReal_add (le_max_right ..) l,ENNReal.ofReal_add (le_max_right ..) l]
  simp [ENNReal.ofReal_max]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
