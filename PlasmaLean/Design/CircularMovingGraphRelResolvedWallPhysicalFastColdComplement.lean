/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdVariance

/-! # An identical derivative estimate from the complement -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {O : Set Space} {g : ℝ → ℝ}

theorem grad_other (b : Bornology.IsBounded O) (m : MeasurableSet O) (p : 0 < r)
    (z : Space) :
    r * ‖gradient (fraction r O) z‖ ≤ 21 * Real.sqrt (1 - fraction r O z) := by
  let U := O ∪ ball z (2*r)
  let V := U \ O
  have d : Bornology.IsBounded V := (b.union isBounded_ball).subset sdiff_subset
  have e : fraction r V =ᶠ[𝓝 z] fun y => 1 - fraction r O y := by
    filter_upwards [ball_mem_nhds z p] with y hy
    have a : ball y r ⊆ U := by
      intro w hw
      exact Or.inr ((dist_triangle w y z).trans_lt (by
        linarith only [mem_ball.mp hw,mem_ball.mp hy]))
    have h := setIntegral_sdiff m ((Mollifier.shift p y).integrableOn (s:=U))
      (show O ⊆ U from subset_union_left)
    exact h.trans (congrArg (fun t => t - fraction r O y) (fraction_inside p a))
  have l := grad_half d p z
  have q := ((smooth_fraction b p).differentiable (by simp) z).hasFDerivAt.const_sub 1
  rwa [e.eq_of_nhds,gradient,e.fderiv_eq,q.fderiv,map_neg,norm_neg] at l

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
