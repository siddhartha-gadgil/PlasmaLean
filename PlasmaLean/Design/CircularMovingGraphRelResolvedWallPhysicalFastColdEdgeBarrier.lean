/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapNecessary

/-! # A shifted Gaussian bound at depth h+2 -/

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

/-- The natural tangent point for integrating the reciprocal distance
is shifted inward by the scale of the cap's first radial moment. -/
theorem barrier {u A H : ℝ} (a : t ∈ Ico (0:ℝ) 1)
    (q : 0 < H) (h : H = 1 - (t^2 + 2*t*u + A)) (b : 0 ≤ A-u^2) :
    Cap.depth t - 4*(1-t^2) + 0.998*(Cap.depth t+2)^2*(A-u^2) +
      (2*t*(Cap.depth t+2)^2)*(u + 0.001*(A-u^2)) ≤ H⁻¹ := by
  let d := Cap.depth t
  have m : d * (1-t^2) = 1 := inv_mul_cancel₀ (inv_pos.mp (depth_pos a)).ne'
  have w : d - 4*(1-t^2) + (d+2)^2*(2*t*u+A) = 2*(d+2)-(d+2)^2*H := by
    rw [h]; linarith only [m,congrArg (fun x => d*x) m]
  have l : 2*(d+2)-(d+2)^2*H ≤ H⁻¹ := by
    rw [← one_div,le_div_iff₀ q]
    linarith only [sq_nonneg (1-(d+2)*H)]
  refine le_trans ?_ (w.trans_le l)
  have c := mul_le_of_le_one_left b a.2.le
  change d - 4*(1-t^2) + 0.998*(d+2)^2*(A-u^2) + 2*t*(d+2)^2*(u+0.001*(A-u^2)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg (d+2)),
    mul_nonneg (sq_nonneg (d+2)) (sq_nonneg u)]

theorem Geometry.shifted (g : Geometry O f z₀ p n r t L) (y : Space) (e : y ∈ O) :
    Mollifier.density r (z₀-y) ≤
      (Mollifier.factor/r^3 * Real.exp (-(Cap.depth t - 4*(1-t^2)))) *
      cover n (2*t*(Cap.depth t + 2)^2) (0.998*(Cap.depth t + 2)^2) (r⁻¹ • (y-p)) := by
  by_cases i : y ∈ ball z₀ r
  · have q : 0 < height r (z₀-y) := (height_pos g.radius).mpr (by
      rw [← dist_eq_norm,dist_comm]; exact mem_ball.mp i)
    obtain ⟨u,m,h⟩ := g.normalized y e i
    have c := barrier g.depth q (by rw [height,h]) u
    rw [Mollifier.density,expNegInvGlue,ite_eq_right (not_le.mpr q),cover,halfline,
      indicator_of_mem (mem_Ici.mpr m)]
    rw [mul_assoc,← Real.exp_add,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [c]))
      (div_nonneg factor_pos.le (pow_pos g.radius 3).le)
  rw [Mollifier.zero g.radius (show r ≤ ‖z₀-y‖ from by
    rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt i)]
  exact mul_nonneg
    (mul_nonneg (div_nonneg factor_pos.le (pow_pos g.radius 3).le) (Real.exp_pos _).le)
      (cover_nonneg _ _ _ _)

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
