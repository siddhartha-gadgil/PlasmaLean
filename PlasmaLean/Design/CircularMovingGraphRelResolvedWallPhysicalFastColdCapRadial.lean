/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapGeometry

/-! # The anisotropic dilation controls the radial increase -/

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

theorem Geometry.radial (g : Geometry O f z₀ p n r t L) (a : y₀ ∈ O)
    (i : y₀ ∈ ball z₀ r) :
    0.999 * ‖y₀-p‖^2 ≤ ‖z₀-y₀‖^2 - (r*t)^2 := by
  have b : y₀-z₀ = (y₀-p) + (r*t) • n := by rw [← g.centre]; abel
  rw [norm_sub_rev z₀ y₀,b,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg (mul_nonneg g.radius.le g.depth.1),g.unit,mul_one]
  have q := mul_le_of_le_one_right (mul_nonneg g.slope g.radius.le) g.depth.2.le
  have e := mul_le_mul_of_nonneg_left (g.plasma y₀ a i) (mul_nonneg g.radius.le g.depth.1)
  linarith only [e,mul_le_mul_of_nonneg_right (q.trans g.cost) (sq_nonneg ‖y₀-p‖)]

theorem Geometry.direction (g : Geometry O f z₀ p n r t L) (a : y₀ ∈ O)
    (i : y₀ ∈ ball z₀ r) :
    0.997 * (‖z₀-y₀‖^2 - (r*t)^2) ≤ 2 * ⟪y₀-z₀,vector p n L y₀⟫ := by
  have b : y₀-z₀ = (y₀-p) + (r*t) • n := by rw [← g.centre]; abel
  have w := real_inner_le_norm (y₀-z₀) n
  rw [g.unit,mul_one,← dist_eq_norm] at w
  have m := (mul_le_mul_of_nonneg_left (w.trans (mem_ball.mp i).le) g.slope).trans g.cost
  have q : -2*L*‖y₀-p‖^2 * ⟪y₀-z₀,n⟫ + ⟪y₀-p,n⟫^2 + (‖z₀-y₀‖^2 - (r*t)^2) =
      2 * ⟪y₀-z₀,vector p n L y₀⟫ := by
    rw [vector,speed,inner_add_right,real_inner_smul_right,real_inner_smul_right,← neg_sub y₀ p,
      inner_neg_right,norm_sub_rev z₀ y₀,b,norm_add_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_of_nonneg (mul_nonneg g.radius.le g.depth.1),g.unit,mul_one]
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,g.unit,
      real_inner_comm n (y₀-p)]
    ring
  rw [← q]
  linarith only [g.radial a i,mul_le_mul_of_nonneg_right m (sq_nonneg ‖y₀-p‖),
    sq_nonneg ⟪y₀-p,n⟫,sq_nonneg ‖y₀-p‖]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
