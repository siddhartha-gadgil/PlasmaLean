/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariablePhase
public import PlasmaLean.Design.CircularMovingGraphRelOperationMeter

/-! # Activation and uniform lower control of the signed collision source -/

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


theorem count_nonneg (h : Packed P C L u) (i : Fin 6) : 0 ≤ rawCount u i :=
  integral_nonneg_of_ae ((species_ae h.box i).mono (fun _ e => e.1))

theorem gate_lower (a : Calibrated) (h : rawGate a u ≠ 0) :
    0.6 < rawCount u 2 := by
  by_contra! b
  have z : (rawCount u 2 - 0.6)*(0.15)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) (by norm_num)
  exact h (by simp only [rawGate,Real.smoothTransition.zero_of_nonpos z,mul_zero,zero_mul])

theorem gate_count (a : Calibrated) (h : Packed P C L u) (g : rawGate a u ≠ 0)
    (i : Fin 6) (j : i ≠ 5) :
    rawCount u i ≤ 4 := by
  have z : rawCount u 0 + rawCount u 1 + rawCount u 2 + rawCount u 3 + rawCount u 4 ≤ 4 := by
    by_contra! b
    have n : (4-(rawCount u 0 + rawCount u 1 + rawCount u 2 + rawCount u 3 + rawCount u 4)) *
        (1.9)⁻¹ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b.le) (by norm_num)
    exact g (by simp only [rawGate,Real.smoothTransition.zero_of_nonpos n,zero_mul])
  have l := count_nonneg h
  fin_cases i <;> first | exact False.elim (j rfl) | linarith! only [z,l 0,l 1,l 2,l 3,l 4]

def removal (P : Parameters) := |P.loss + Sensors.shift P|

theorem shifted (a : Calibrated) (h : Packed P C L u) :
    ∀ᵐ z ∂Species.μ, 0 ≤ rawLaw a P u z + removal P*u z := by
  obtain ⟨J,_,b⟩ := shifted_box P
  let s := Operation.witness h.nonneg L
  let H := P.loss*C+J+(Sensors.shift P*C+Sensors.growth a P)
  have i : Box H (combined P (s.theta a) (s.gain a P) 0 u) :=
    (b (r:=1) (Or.inl rfl) (s.theta a) le_rfl 0 h.box).add ((s.term a P 0).box 0 h.box)
  have k := combined_eq P (s.theta a) (Sensors.shift P) h.fuel (s.gain a P) 0
  filter_upwards [i,h.box,k,s.law_eq a P 0 h.box,
    s.raw_eq a P h.box h.fuel rfl (Operation.cover h).full] with y q m z d l
  rw [← l,← d,← z]
  unfold removal
  linarith only [q.1,mul_le_mul_of_nonneg_right (le_abs_self (P.loss+Sensors.shift P)) m.1]

theorem source_integrable (a : Calibrated) (h : Packed P C L u) (i : Fin 6) :
    Integrable (fun p => rawLaw a P u (i,p)) := by
  simpa only [mul_one] using Operation.integrable_slot a h i (continuous_const (y:=(1:ℝ)))

theorem stock_integrable (u : Cell) (i : Fin 6) : Integrable (fun p => u (i,p)) :=
  Measure.ae_count_iff.mp (memLp_one_iff_integrable.mp (Lp.memLp u)).prod_right_ae i

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
