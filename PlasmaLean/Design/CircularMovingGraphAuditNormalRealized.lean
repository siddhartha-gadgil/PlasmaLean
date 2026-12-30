/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalCore
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPaths
public import PlasmaLean.Design.CircularMovingGraphAuditNormalIncident
public import PlasmaLean.Design.CircularMovingGraphAuditShapePhysical
public import PlasmaLean.Design.CircularMovingGraphLoopPressure

/-! # Three physical regions with a common normal deformation and arbitrary incident jet -/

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
open Stress Fields.CylAlgebra TraceProduct ShapeAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

def Realized (v : Values i o j) (l : ℝ) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (L : Set Space) (F G H : Space → Space) (w : (SurfacePair × ℝ) × loopSpan K n μ) :=
  let x := -w.1.1
  let z := outward i l w
  ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧ RegularMove Φ ∧
    ∃ a b c, WeakCorrection D (core i.R i.z) F x a ∧
      WeakCorrection D (core o.R o.z \ core i.R i.z) G x b ∧
      WeakCorrection D (core o.R o.z)ᶜ H x c ∧
      WeakStack Φ i o K F G H a b c ∧
      ∃ (S : Set Space) (P Q : Space → Space),
        IsCompact S ∧ L ⊆ interior S ∧ closure (Φ '' core o.R o.z) ⊆ interior S ∧ S ⊆ interior K ∧
        PhysicalRegion (Φ '' core i.R i.z) S (transported Φ (F + a.val)) P ∧
        PhysicalRegion (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) Q ∧
        (∀ r, ⟪P (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) ∧
        (∀ r, ⟪Q (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) ∧
        (∀ r, ⟪Q (movedPoint Φ o r),movedNormal Φ o r⟫ = 0) ∧
        (∀ r, tr.field r (v.A z) = P (movedPoint Φ i r)) ∧
        (∀ r, tr.field r (v.B z) = (1+w.1.2) • Q (movedPoint Φ i r)) ∧
        (∀ r, tr.field r (v.C z) = (1+w.1.2) • Q (movedPoint Φ o r)) ∧
        ExteriorTrace l w.2.val (movedPoint Φ o) (fun r => tr.field r (v.D z))

omit [CompactSpace ↥K] in
theorem add_outer {m : Map3} {h k : Jet K n} {a b : VectorModes}
    (u : ExteriorTrace l h m (fun r => tr.field r a))
    (v : ExteriorTrace l k m (fun r => tr.field r b)) :
    ExteriorTrace l (h+k) m (fun r => tr.field r (a+b)) := by
  obtain ⟨A,ma,va,ta⟩ := u
  obtain ⟨B,mb,vb,tb⟩ := v
  refine ⟨sum_harmonic A B,ma.add mb,?_,?_⟩
  · intro r h'
    change (jetValue h ⟨_,h'⟩ + jetValue k ⟨_,h'⟩) + (A.Y _ + B.Y _) = _
    rw [add_add_add_comm,va r h',vb r h']
    simp only [map_add,smul_add]
  · intro r
    obtain ⟨s,hs⟩ := ta r
    obtain ⟨t,ht⟩ := tb r
    exact ⟨s+t,by rw [map_add,hs,ht]; simp only [map_add,smul_add]⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
