/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalFamily
public import PlasmaLean.Design.CircularMovingGraphAuditCircleSpace

/-! # The incident data space with the uniform norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

/-- The jet family uses only the value of an incident field. -/
def restrictJet (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) :
    loopSpan K n μ →L[ℝ] X K :=
  let r : Jet K n →L[ℝ] C(↥K,Space) :=
    ((continuousMultilinearCurryFin0 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ ↥K).comp (ContinuousLinearMap.proj (0 : Fin (n+1)))
  (r.comp (loopSpan K n μ).subtypeL).codRestrict (X K)
    fun w => ⟨loop_field w,loop_field_vacuum w,fun x => loop_field_eval w x⟩

def value (w : X K) (x : Space) : Space := if h : x ∈ K then w.val ⟨x,h⟩ else 0

omit [CompactSpace ↥K] in
theorem value_at (w : X K) (x : ↥K) : value w x = w.val x := by simp [value,x.property]

theorem value_loop (w : loopSpan K n μ) : value (restrictJet K n μ w) = loop_field w := rfl

omit [CompactSpace ↥K] in
theorem value_vacuum (w : X K) : VacuumField (interior K) (value w) := by
  obtain ⟨B,h,e⟩ := w.property
  have same : EqOn (value w) B (interior K) :=
    fun x hx => (value_at w ⟨x,interior_subset hx⟩).trans (e _).symm
  refine ⟨isOpen_interior,h.contDiffOn.congr same,fun x hx => ?_,fun x hx => ?_⟩
  · rw [fieldDiv,(same.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx)).fderiv_eq]
    exact h.div_eq_zero x hx
  · rw [fieldCurl,(same.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx)).fderiv_eq]
    exact h.curl_eq_zero x hx

def code (w : X K) : Jet K 0 := fun i => by
  obtain rfl : i = 0 := by omega
  exact ((continuousMultilinearCurryFin0 ℝ Space Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℝ ↥K) w.val

omit [CompactSpace ↥K] in
theorem code_eval (w : X K) (x : ↥K) : jetValue (code w) x = w.val x := by
  simp only [jetValue,code]
  rfl

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
