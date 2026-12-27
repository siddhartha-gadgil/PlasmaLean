/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilResponse

/-! # Admissible motions for the displaced ideal energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank
variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}



abbrev MotionData := Label × Label × (Space → Space) × (Space → Space) × (Space → Space)

structure Admissible (v : TraceVacuum l j A B D E) (H : Space → Space)
    (N M : Map3) (u : MotionData) : Prop where
  ch : ContDiff ℝ 1 u.1
  ph : Periodic u.1
  ck : ContDiff ℝ 1 u.2.1
  pk : Periodic u.2.1
  cv : ContDiff ℝ 1 u.2.2.1
  cw : ContDiff ℝ 1 u.2.2.2.1
  pi : ∀ r, ⟪u.2.2.1 (Forms.torusMap v.R v.z r),N r⟫ = u.1 r
  pw : ∀ r, ⟪u.2.2.2.1 (Forms.torusMap v.R v.z r),N r⟫ = u.1 r
  po : ∀ r, ⟪u.2.2.2.1 (Forms.torusMap v.S v.w r),M r⟫ = u.2.1 r
  ext : ExteriorTest v H u.2.1 u.2.2.2.2

def action (v : TraceVacuum l j A B D E) (H : Space → Space)
    (N M : Map3) (μ γ p q : ℝ) (u : MotionData) :=
  movedQuadratic v H N M u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 μ γ p q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
