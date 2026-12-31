/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapCubic

/-! # The effective gradient on a cold exterior cap -/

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

/-- A finite-radius cap estimate. It uses the actual mass of this
mollifier and applies to any cooling scale below the mild profile. -/
theorem Geometry.cooled_cost (g : Geometry O f z₀ p n r t L) (l : Level b f)
    (j : VectorGauss b f) (p₀ : fraction r O z₀ ∈ Ioc (0:ℝ) 1)
    (a : ξ ∈ Icc (0:ℝ) 1)
    (c : ξ ≤ ((1-Real.log (fraction r O z₀)/30)⁻¹)^6) :
    ξ * (r * ‖gradient (fraction r O) z₀‖) ≤ 17.53 * fraction r O z₀ := by
  have e := g.gradient_cost l j
  refine (mul_le_mul_of_nonneg_left e a.1).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p₀.1.le
  have d := depth_pos g.depth
  rcases le_total (Cap.depth t) 1.5 with m|m
  · have u : 0 ≤ 2*(Cap.depth t)^2+8.05*Cap.depth t := by positivity
    refine (mul_le_of_le_one_left u a.2).trans ?_
    nlinarith only [d,m]
  have h := g.log_price b.regular.op.measurableSet p₀.1 m
  have w := Real.log_nonpos p₀.1.le p₀.2
  refine le_trans (mul_le_mul_of_nonneg_right c (by positivity)) ?_
  rw [show 1-Real.log (fraction r O z₀)/30 =
    (30-Real.log (fraction r O z₀))/30 from by ring]
  exact cooled (by linarith only [w]) m h

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
