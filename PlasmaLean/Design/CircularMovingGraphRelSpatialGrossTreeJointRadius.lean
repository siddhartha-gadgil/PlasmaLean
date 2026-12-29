/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointForce

/-! # Uniform force bound for a prescribed daughter momentum cutoff -/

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

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


theorem force_radius (y : SI.System W) (i : Fin 4) {R : ℝ} (r : 0 < R) :
    ∃ T : ℝ, ∀ t x, ∀ᵐ p ∂PhaseMoment.cap R, ‖(y.u i).A t x p‖ ≤ T := by
  let c := (y.u i).R / (R + (y.u i).R)
  have pos := (y.u i).pos
  have cp : 0 < c := by unfold c; positivity
  have k : c ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left r.le)
  refine ⟨(y.u i).M + c⁻¹ * ((y.u i).M + (y.u i).M),fun t x => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  have hb : ‖c • p‖ < (y.u i).R := by
    rw [norm_smul,Real.norm_of_nonneg cp.le]
    calc
      _ < c * (R + (y.u i).R) := mul_lt_mul_of_pos_left
        ((mem_ball_zero_iff.mp hp).trans (lt_add_of_pos_right _ pos)) cp
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u,hu,s⟩ := speed_stretch i p cp k
  have z := force_on y i t x (p:=0) (by simpa using pos)
  have l := force_on y i t x hb
  rw [force_stretch y i t x p _ s]
  refine (norm_add_le _ _).trans (add_le_add z ?_)
  rw [norm_smul,Real.norm_of_nonneg hu.1]
  exact mul_le_mul hu.2 ((norm_sub_le _ _).trans (add_le_add l z))
    (norm_nonneg _) (inv_nonneg.mpr cp.le)

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
