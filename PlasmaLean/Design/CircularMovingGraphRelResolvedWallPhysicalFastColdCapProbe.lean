/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapPower

/-! # The cap multiplier as a divergence test -/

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

def probe (z p n : Space) (r L : ℝ) (y : Space) :=
  Mollifier.density r (z-y) • vector p n L y

theorem probe_regular (z p n : Space) (r L : ℝ) :
    ContDiff ℝ 1 (probe z p n r L) := by
  have h : ContDiff ℝ 1 (Mollifier.density r) := (Mollifier.smooth r).of_le (by simp)
  exact (h.comp (contDiff_const.sub contDiff_id)).smul (vector_regular p n L)

theorem probe_div (z p n : Space) (r L : ℝ) (y : Space) :
    fieldDiv (probe z p n r L) y =
      -fderiv ℝ (Mollifier.density r) (z-y) (vector p n L y) +
      Mollifier.density r (z-y) * fieldDiv (vector p n L) y := by
  have q := ((Mollifier.smooth r).differentiable (by simp) (z-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).const_sub z)
  unfold probe
  erw [fieldDiv_smul q.differentiableAt
    ((vector_regular p n L).differentiable (by norm_num) y)]
  unfold QSRank.along
  rw [q.fderiv]
  simp

theorem Geometry.probe_cost (g : Geometry O f z₀ p n r t L) (e : y₀ ∈ O) :
    r * ‖fderiv ℝ (Mollifier.density r) (z₀-y₀)‖ +
      multiplier t * fieldDiv (probe z₀ p n r L) y₀ ≤
      (2*(Cap.depth t)^2 + 8.05 * Cap.depth t) * Mollifier.density r (z₀-y₀) := by
  rw [probe_div]
  by_cases j : y₀ ∈ ball z₀ r
  · have a := g.power e j
    have i := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.div_bound j) (Mollifier.nonneg g.radius (z₀-y₀)))
      (multiplier_pos g.depth).le
    have n := mul_nonneg (depth_pos g.depth).le (Mollifier.nonneg g.radius (z₀-y₀))
    unfold multiplier at *
    linarith only [a,i,n]
  have h : r ≤ ‖z₀-y₀‖ := by rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j
  simp [kernel_jet_zero g.radius h,Mollifier.zero g.radius h]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
