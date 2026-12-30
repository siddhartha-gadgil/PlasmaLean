/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalReference
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPlasma

/-! # The three actual fields on the moved plasma cells and exterior collar -/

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

variable {h : X K}

/-- The functions P and Q are the physical plasma fields. The exterior
field is defined on the part of the exterior where the incident field
is available. Its harmonic correction is defined on the full exterior. -/
def Data.Solution (d : Data i o h) (D : SurfacePair →ₗ[ℝ] (Space → Space)) (l : ℝ)
    (w : Parameter K) (Φ : Space ≃ₜ Space) (P Q : Space → Space) :=
  let A := Φ '' core i.R i.z
  let B := Φ '' core o.R o.z
  let M := Φ '' (core o.R o.z \ core i.R i.z)
  (∀ y, Φ y = y + D (-w.1.1) y) ∧ RegularMove Φ ∧ closure B ⊆ interior K ∧
  ContDiff ℝ 1 P ∧ ContDiff ℝ 1 Q ∧
  VacuumField A P ∧ VacuumField (interior M) Q ∧
  Neumann A (l • i.X) P ∧ Neumann M ((1+w.1.2) • l • i.Y) Q ∧
  (∀ r, P (movedPoint Φ i r) = l • tr.field r (d.A w)) ∧
  (∀ r, Q (movedPoint Φ i r) = l • tr.field r (d.B w)) ∧
  (∀ r, Q (movedPoint Φ o r) = l • tr.field r (d.C w)) ∧
  (∀ r, ⟪P (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) ∧
  (∀ r, ⟪Q (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) ∧
  (∀ r, ⟪Q (movedPoint Φ o r),movedNormal Φ o r⟫ = 0) ∧
  ∃ b : HarmonicSide Bᶜ, MemLp b.Y 2 (volume.restrict Bᶜ) ∧
    ContDiffOn ℝ 1 (value w.2 + b.Y) (interior K) ∧
    (∀ r, (value w.2 + b.Y) (movedPoint Φ o r) = l • tr.field r (d.E w)) ∧
    ∀ r, ∃ u, fderiv ℝ (movedPoint Φ o) r u = (value w.2 + b.Y) (movedPoint Φ o r)

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
