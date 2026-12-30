/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditNormalGround
public import PlasmaLean.Design.CircularMovingGraphAuditShapePhysical

/-! # A normal graph stress criterion on two moved cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open AmbientShift TraceAudit

def field (A B : Set Space) (P Q Y : Space → Space) : Space → Space :=
  A.piecewise P (B.piecewise Q Y)

def pres (A B : Set Space) (p q : ℝ) : Space → ℝ :=
  A.piecewise (fun _ => p) (B.piecewise (fun _ => q) (fun _ => 0))

def Balance (i o : CurvedFace) (μ p q : ℝ) : Prop :=
  ∀ (Φ : Space ≃ₜ Space), RegularMove Φ →
    ∀ (Ω : Set Space) (P Q Y : Space → Space),
    let A := Φ '' core i.R i.z
    let B := Φ '' core o.R o.z
    closure B ⊆ Ω →
    SideVacuum univ A P →
    SideVacuum univ (B \ closure A) Q →
    SideVacuum Ω (Ω \ closure B) Y →
    (∀ r, ⟪P (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) →
    (∀ r, ⟪Q (movedPoint Φ i r),movedNormal Φ i r⟫ = 0) →
    (∀ r, ⟪Q (movedPoint Φ o r),movedNormal Φ o r⟫ = 0) →
    (∀ r, ∃ e, fderiv ℝ (movedPoint Φ o) r e = Y (movedPoint Φ o r)) →
    (∀ r, p-q + (‖P (movedPoint Φ i r)‖^2-‖Q (movedPoint Φ i r)‖^2)/(2*μ) = 0) →
    (∀ r, q + (‖Q (movedPoint Φ o r)‖^2-‖Y (movedPoint Φ o r)‖^2)/(2*μ) = 0) →
    Equilibrium Ω μ (pres A B p q) (field A B P Q Y)
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
