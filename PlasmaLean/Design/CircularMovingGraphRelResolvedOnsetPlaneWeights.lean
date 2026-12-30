/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTransverse

/-! # Cold-weight hypotheses for the supporting-plane test -/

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
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

/-- We can divide by the angular coefficient on the positive part of
the gas. Its reciprocal may have a singular derivative at vacuum. -/
structure Weights (h g : ℝ → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  hcont : ContinuousOn h (Icc 0 η)
  gcont : ContinuousOn g (Icc 0 η)
  hpos : ∀ t ∈ Ioc 0 η, 0 < h t
  hsmooth : ∀ t ∈ Ioc 0 η, ContDiffAt ℝ 1 h t
  gsmooth : ∀ t ∈ Ioc 0 η, ContDiffAt ℝ 1 g t
  hlim : Tendsto (fun t => t * deriv h t / h t) (𝓝[>] 0) (𝓝 0)
  glim : Tendsto (fun t => t * deriv g t / h t) (𝓝[>] 0) (𝓝 0)

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
