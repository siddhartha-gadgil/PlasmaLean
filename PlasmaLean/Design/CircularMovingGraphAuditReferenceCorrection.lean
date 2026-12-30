/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarCoils

/-! # The normal-graph and fixed-wall constructions share both reference faces -/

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

open ReferenceAudit

variable {i o : CurvedFace} {l μ p q τ I₀ κ η₀ : ℝ} {P : Poly} {R z : ℝ → ℝ → ℝ}
    {Ω V O N K : Set Space} {I : Space → Space} {a : HarmonicSide (core o.R o.z)ᶜ}

/-- The incident field, approximation region and normal-graph correction
for these particular reference faces. No identification between the two
corrected solutions of the free-boundary problem is imposed. -/
def NormalFamily (i o : CurvedFace) (l μ p q τ I₀ : ℝ) (O : Set Space) : Prop :=
    ∃ (N : Set Space) (I : Space → Space) (a : HarmonicSide (core o.R o.z)ᶜ),
      IncidentAudit.Germ o O N I a ∧ IncidentAudit.WeakNeumann o I a.Y ∧
      ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
        let K := closure (core A c)
        ∃ cp : IsCompact K, closure (core o.R o.z) ⊆ interior K ∧
          (∀ x ∈ K, infDist x mirrorAxis < 1) ∧
          letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
          Correction i o l μ p q τ I₀ I a K

theorem normal_family (base : Basis P R z κ η₀)
    (fi : Inner P R z κ l μ p q τ I₀ i Ω)
    (fo : Outer l μ p q τ I₀ i o Ω V O) (hp : 0 < μ)
    {σ : ℝ} (budget : CoerciveShells i p q μ l o O σ) :
    NormalFamily i o l μ p q τ I₀ O :=
  reference_coils base fi fo hp budget

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
