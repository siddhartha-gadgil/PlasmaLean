/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSmall

/-! # An edge slab in the normal tube coordinates -/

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
namespace Relaxation

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

variable {R Λ e b : ℝ}

def edge (Λ b e : ℝ) := {w : Space | |Dilation.back Λ w 1 - b| ≤ e}

theorem edge_meas (Λ b e : ℝ) : MeasurableSet (edge Λ b e) := by
  refine (isClosed_le ?_ continuous_const).measurableSet
  unfold Dilation.back
  fun_prop

theorem projection (a : PhysicalFace Ψ j) (pl : 0 < Λ)
    {z : BoxPoint} (hz : z ∈ normalBox R) (l : R/Λ ≤ e) :
    |Dilation.back Λ (normalTube Ψ j Λ z) 1 - movedPoint Ψ j z.2 1| ≤ e := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le
    (Dilation.back Λ (normalTube Ψ j Λ z) - movedPoint Ψ j z.2) 1).trans ?_
  rw [normalTube,Dilation.back,smul_add,inv_smul_smul₀ pl.ne',add_sub_cancel_left,
    norm_smul,norm_smul,a.norm_out,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pl),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (abs_le.mpr hz.1) pl.le).trans l

theorem pull_edge (a : PhysicalFace Ψ j) (pl : 0 < Λ)
    {z : BoxPoint} (hz : z ∈ normalBox R) (l : R/Λ ≤ e)
    (m : normalTube Ψ j Λ z ∈ edge Λ b e) :
    |movedPoint Ψ j z.2 1-b| ≤ 2*e := by
  have p := projection a pl hz l
  rw [abs_sub_comm] at p
  change |Dilation.back Λ (normalTube Ψ j Λ z) 1 - b| ≤ e at m
  exact (abs_sub_le _ _ _).trans ((add_le_add p m).trans (two_mul e).ge)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
