/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeSegments

/-! # Sampled lower bounds for the shifted Gaussian estimate -/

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

open Real

theorem knots : 32.004 ≤ EdgePrice.floor 1.6 ∧ 36.468 ≤ EdgePrice.floor 3 ∧ 42.164 ≤ EdgePrice.floor 6 ∧
    45.252 ≤ EdgePrice.floor 8 ∧ 48.097 ≤ EdgePrice.floor 10 ∧ 52.096 ≤ EdgePrice.floor 13 ∧ 55.891 ≤ EdgePrice.floor 16 := by
  have a : log 4 = log 2 + log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have b : log 8 = log 2 + log 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have c : log 10 = log 2 + log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have d : log 12 = log 3 + log 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e : log 15 = log 3 + log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have f : log 18 = log 2 + (log 3 + log 3) := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have g : log (18/5) = log 18 - log 5 := Real.log_div (by norm_num) (by norm_num)
  unfold EdgePrice.floor
  norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [a,b,c,d,e,f,g,Real.log_two_gt_d9,Real.log_two_lt_d9,
      Real.log_three_gt_d9,Real.log_five_gt_d9,Real.log_five_lt_d9]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
