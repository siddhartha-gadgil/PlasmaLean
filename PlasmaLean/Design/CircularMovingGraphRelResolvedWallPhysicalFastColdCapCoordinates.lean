/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapRotate

/-! # Parabolic cap coordinates -/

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

theorem Geometry.normalized (g : Geometry O f z₀ p n r t L) (y : Space)
    (e : y ∈ O) (i : y ∈ ball z₀ r) :
    let X := r⁻¹ • (y-p)
    0 ≤ ‖X‖^2-⟪X,n⟫^2 ∧
    0 ≤ ⟪X,n⟫ + 0.001*(‖X‖^2-⟪X,n⟫^2) ∧
    (‖z₀-y‖/r)^2 = t^2 + 2*t*⟪X,n⟫ + ‖X‖^2 := by
  intro X
  have j : r • X = y-p := smul_inv_smul₀ g.radius.ne' _
  have h : y-z₀ = r • (X + t • n) := by rw [smul_add,j,smul_smul,← g.centre]; abel
  have k : ‖X + t • n‖ < 1 := by
    have q := mem_ball.mp i
    rw [dist_eq_norm,h,norm_smul,Real.norm_of_nonneg g.radius.le] at q
    exact (mul_lt_mul_iff_right₀ g.radius).mp (by rwa [mul_one])
  have u : ‖X‖ ≤ 2 := by
    have m := norm_sub_le (X+t • n) (t • n)
    rw [add_sub_cancel_right,norm_smul t n,Real.norm_of_nonneg g.depth.1,g.unit,mul_one] at m
    linarith only [m,k,g.depth.2]
  have w := g.plasma y e i
  rw [← j,norm_smul,Real.norm_of_nonneg g.radius.le,real_inner_smul_left] at w
  have v : -0.0005*‖X‖^2 ≤ ⟪X,n⟫ := by
    apply (mul_le_mul_iff_right₀ g.radius).mp
    linarith only [w,mul_le_mul_of_nonneg_right g.cost
      (mul_nonneg g.radius.le (sq_nonneg ‖X‖))]
  have c := abs_real_inner_le_norm X n
  rw [g.unit,mul_one,abs_le] at c
  have s : 0 ≤ ‖X‖^2-⟪X,n⟫^2 := by nlinarith only [c.1,c.2]
  refine ⟨s,?_,?_⟩
  · rcases le_total 0 ⟪X,n⟫ with a | a
    · linarith only [s,a]
    have m : -2 ≤ ⟪X,n⟫ := by linarith only [u,c.1]
    nlinarith only [v,m,a]
  rw [norm_sub_rev z₀ y,h,norm_smul,Real.norm_of_nonneg g.radius.le,
    mul_div_cancel_left₀ _ g.radius.ne',norm_add_sq_real,real_inner_smul_right,
    norm_smul t n,Real.norm_of_nonneg g.depth.1,g.unit,mul_one]
  ring

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
