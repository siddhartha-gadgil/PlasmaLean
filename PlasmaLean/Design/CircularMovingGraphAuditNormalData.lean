/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalSpace

/-! # The four traces and the physical residual on all continuous incident fields -/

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

abbrev Parameter (K : Set Space) [CompactSpace ↥K] := (Pair × ℝ) × X K

def embed (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) :
    (Pair × ℝ) × loopSpan K n μ →L[ℝ] Parameter K :=
  (ContinuousLinearMap.id ℝ (Pair × ℝ)).prodMap (restrictJet K n μ)

structure Data (i o : CurvedFace) (h : X K) where
  A : Parameter K → VectorModes
  B : Parameter K → VectorModes
  C : Parameter K → VectorModes
  E : Parameter K → VectorModes
  a : ContDiffAt ℝ 1 A (0,h)
  b : ContDiffAt ℝ 1 B (0,h)
  c : ContDiffAt ℝ 1 C (0,h)
  e : ContDiffAt ℝ 1 E (0,h)
  inner : tr.Reference i A B (0,h)
  outer : tr.Reference o C E (0,h)

variable {h : X K}

def Data.pressure (d : Data i o h) (l μ p q : ℝ) (w : Parameter K) : Pair :=
  (-(l^2/μ)) • (tr.residual (μ*(p-q)/l^2) d.A d.B w,tr.residual (μ*(q-0)/l^2) d.C d.E w)

theorem Data.smooth (d : Data i o h) (l μ p q : ℝ) :
    ContDiffAt ℝ 1 (d.pressure l μ p q) (0,h) :=
  ((tr.smooth (μ*(p-q)/l^2) d.a d.b).prodMk (tr.smooth (μ*(q-0)/l^2) d.c d.e)).const_smul
    (-(l^2/μ))

def Data.models {h : X K} (v : Data i o h) (l : ℝ) (D : SurfacePair →ₗ[ℝ] (Space → Space))
    (L : Set Space) (F G H : Space → Space) (w : Parameter K) :=
  let x := -w.1.1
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
        (∀ r, tr.field r (v.A w) = P (movedPoint Φ i r)) ∧
        (∀ r, tr.field r (v.B w) = (1+w.1.2) • Q (movedPoint Φ i r)) ∧
        (∀ r, tr.field r (v.C w) = (1+w.1.2) • Q (movedPoint Φ o r)) ∧
        ExteriorTrace l (code w.2) (movedPoint Φ o) (fun r => tr.field r (v.E w))

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
