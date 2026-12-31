/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeMiddle

/-! # A lower gradient price when the transition fraction exceeds one percent -/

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
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

namespace EdgePrice

theorem middle (s : Secants O f K) (l : Level b f)
    (a : VectorGauss b f) (d : 0 < r) (k : K*r ≤ 0.001)
    (h : p ∈ frontier O) (i : p ∈ ball z₀ r) (q : 0.01 ≤ fraction r O z₀) :
    cold (fraction r O z₀) * (r * ‖gradient (fraction r O) z₀‖) ≤
      15 * fraction r O z₀ := by
  have v := Mollifier.range d O z₀
  have w := cold_range v
  rcases le_or_gt (1/4) (fraction r O z₀) with j|j
  · refine (mul_le_of_le_one_left (mul_nonneg d.le (norm_nonneg _)) w.2).trans
      ((warm d b.regular.bd b.regular.op.measurableSet z₀).trans ?_)
    linarith only [j]
  have u : z₀ ∉ O := fun e => by linarith only [s.full l d k h i e,j]
  obtain ⟨y,n,t,g⟩ := s.exterior l u d k h i
  refine (mul_le_mul_of_nonneg_left (gradient_cost g l a) w.1.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ v.1
  have z := depth_pos g.depth
  rcases le_total (Cap.depth t) 1.6 with m|m
  · refine (mul_le_of_le_one_left (envelope_pos z).le w.2).trans ?_
    unfold envelope
    nlinarith only [z,m]
  rw [cold_low j.le,show 1-1/30 * Real.log (fraction r O z₀) =
    (30-Real.log (fraction r O z₀))/30 from by ring]
  have y := log_floor g b.regular.op.measurableSet (by linarith only [q]) m
  exact middle_cost (by linarith only [Real.log_nonpos v.1 v.2]) m y (moderate ⟨q,v.2⟩)

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
