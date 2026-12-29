/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayAverage
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceEstimates

/-! # Geometric estimates used for the stress near the edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

/-- The first half of every joining segment lies in the region of full
gas fraction. Integrating from the other end uses estimates along the
line from a fixed interior point through the observation point. -/
structure Along (ψ θ : Space → ℝ) (f : Space → Space) (r C : ℝ) : Prop where
  full : ∀ b ∈ tsupport ψ, ∀ y ∈ tsupport f, ∀ t ∈ times, θ (t • b + (1-t) • y) = 1
  value : ∀ b ∈ tsupport ψ, ∀ z, (∫ t in times, ‖f (base t z b)‖) ≤ C * r * θ z
  derivative : ∀ b ∈ tsupport ψ, ∀ z, (∫ t in times, ‖fderiv ℝ f (base t z b)‖) ≤ C

variable {O : Set Space}

/-- The common domain U for transferring moments lies strictly on the
gas side. W may be a thin, fixed neighbourhood of the interface. -/
structure Collar (b : Surface O) (W U : Set Space) : Prop where
  op : IsOpen U
  connected : IsConnected U
  inside : U ⊆ W
  full : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ x ∈ U, fraction r O x = 1
  localize : ∀ a ∈ frontier O, ∃ (V : Set Space) (ψ : Space → ℝ),
    IsOpen V ∧ a ∈ V ∧ Anchor ψ ∧ tsupport ψ ⊆ U ∧ region (tsupport ψ) V ⊆ W ∧
    ∀ M : ℝ, 0 < M → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      ∀ f : Space → Space, Estimates b r M f → tsupport f ⊆ V →
        Along ψ (fraction r O) f r C

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
