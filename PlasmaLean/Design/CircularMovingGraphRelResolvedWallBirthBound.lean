/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthGate

/-! # Production of charged particles bounded by the local electron density -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


/-- Number bound for every charged slot, independent of momentum,
phase density, angular rates, time, position and apparatus size. -/
def bound (P : Parameters) := (P.rate + 15 + removal P * 4) / 0.6

theorem bound_pos (P : Parameters) : 0 < bound P := by
  unfold bound removal
  have m := P.nonneg.2.2.2
  positivity

theorem signed_le (a : Calibrated) (h : Packed P C L u) (i : Fin 6) :
    (∫ p, rawLaw a P u (i,p)) ≤ P.rate+15 := by
  have e := Operation.event_bound a h
  have t := (Operation.transfers_meter a h.nonneg).bound u h
  obtain ⟨u₀,u₁,u₂,u₃,u₄,u₅⟩ := Operation.counts a h
  fin_cases i <;>
    linarith! only [u₀,u₁,u₂,u₃,u₄,u₅,e.1,e.2,t.1,t.2]

theorem production (a : Calibrated) (h : Packed P C L u) (i : Fin 6) (j : i ≠ 5) :
    (∫ p, max (rawLaw a P u (i,p)) 0) ≤ bound P * rawCount u 2 := by
  by_cases g : rawGate a u = 0
  · simp only [rawLaw,g,zero_mul,max_self,integral_zero]
    exact mul_nonneg (bound_pos P).le (count_nonneg h _)
  have q := source_integrable a h i
  have k : 0 ≤ removal P := abs_nonneg _
  have s : (∫ p, max (rawLaw a P u (i,p)) 0) ≤
      (∫ p, rawLaw a P u (i,p)+removal P*u (i,p)) := by
    apply integral_mono_ae q.pos_part (q.add ((stock_integrable u i).const_mul _))
    filter_upwards [species_ae (shifted a h) i,species_ae h.box i] with p r m
    exact max_le (le_add_of_nonneg_right (mul_nonneg k m.1)) r
  rw [integral_add q ((stock_integrable u i).const_mul _),integral_const_mul] at s
  refine (s.trans (add_le_add (signed_le a h i)
    (mul_le_mul_of_nonneg_left (gate_count a h g i j) k))).trans ?_
  have v := mul_le_mul_of_nonneg_left (gate_lower a g).le (bound_pos P).le
  exact le_trans (le_of_eq (by rw [bound,div_mul_cancel₀ _ (by norm_num : (0.6:ℝ) ≠ 0)])) v

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
