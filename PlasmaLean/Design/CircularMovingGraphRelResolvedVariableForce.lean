/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableNorm

/-! # Uniform and measurable SI fields from the velocity dependence of the force -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {U V : ℝ × Space → Space}

structure FieldCap (U : ℝ × Space → Space) : Prop where
  meas : Measurable U
  bound : ∃ M : ℝ, ∀ z, ‖U z‖ ≤ M

theorem FieldCap.smul (h : FieldCap U) (a : ℝ) : FieldCap (fun z => a • U z) := by
  obtain ⟨M,b⟩ := h.bound
  refine ⟨(measurable_const (a:=a)).smul h.meas,‖a‖*M,fun z => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (b z) (norm_nonneg _)

theorem FieldCap.add (h : FieldCap U) (k : FieldCap V) : FieldCap (fun z => U z + V z) := by
  obtain ⟨M,b⟩ := h.bound
  obtain ⟨N,c⟩ := k.bound
  exact ⟨h.meas.add k.meas,M+N,fun z => (norm_add_le _ _).trans (add_le_add (b z) (c z))⟩

theorem FieldCap.sub (h : FieldCap U) (k : FieldCap V) : FieldCap (fun z => U z - V z) := by
  obtain ⟨M,b⟩ := h.bound
  obtain ⟨N,c⟩ := k.bound
  exact ⟨h.meas.sub k.meas,M+N,fun z => (norm_sub_le _ _).trans (add_le_add (b z) (c z))⟩

theorem FieldCap.rotate (h : FieldCap U) (p : Space) :
    FieldCap (fun z => cross p (U z)) := by
  obtain ⟨M,b⟩ := h.bound
  exact ⟨continuous_cross.measurable.comp (measurable_const.prodMk h.meas),
    ‖p‖*M,fun z => (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_left (b z) (norm_nonneg _))⟩

theorem probe (y : SI.System W) (i : Fin 4) (p : Space) (h : p ∈ closedBall 0 (y.u i).R) :
    FieldCap (fun z => y.E z.1 z.2 + cross (SI.speed i p) (y.B z.1 z.2)) := by
  have b : FieldCap (fun z => Gross.Tree.Kinetic.lorentz y i (z.1,z.2,p)) :=
    ⟨(lorentz_meas y i).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)),
      (y.u i).M,fun z => lorentz_bound _ _ _ _ _ h⟩
  have e (z : ℝ × Space) : Gross.Tree.Kinetic.lorentz y i (z.1,z.2,p) =
      Collar.coupling i • (y.E z.1 z.2 + cross (SI.speed i p) (y.B z.1 z.2)) := rfl
  simpa only [e,inv_smul_smul₀ (coupling_ne i)] using b.smul (Collar.coupling i)⁻¹

theorem electric (y : SI.System W) : FieldCap (fun z => y.E z.1 z.2) := by
  have k := probe y 0 0 (mem_closedBall_self (y.u 0).pos.le)
  have z (v : Space) : cross (SI.speed 0 0) v = 0 := by
    rw [SI.speed,Capped.speedField,smul_zero,smul_zero,← crossBilinear_apply,map_zero]
    rfl
  simpa only [z,add_zero] using k

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
