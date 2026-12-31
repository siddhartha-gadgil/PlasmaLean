/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapReflect

/-! # Uniform interior fullness by a small normal displacement -/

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

theorem Secants.inward_half (s : Secants O f K) (l : Level b f)
    (d : 0 < r) (k : K*r ≤ 0.001) (h : p ∈ frontier O) (i : p ∈ ball z₀ r)
    (e : z₀ ∈ O) (v : Space) (hv : ‖v‖ < r) (c : ⟪v,gradient f p⟫ ≤ 0) :
    z₀ + (0.01*r) • gradient f p - v ∈ O := by
  have q : ‖z₀-p‖ ≤ r := by rw [norm_sub_rev,← dist_eq_norm]; exact (mem_ball.mp i).le
  let X := z₀ + (0.01*r) • gradient f p - v - p
  have a : X = (z₀-p)+(0.01*r) • gradient f p-v := by unfold X; abel
  have u := s.pos
  have m : ‖X‖ ≤ 3*r := by
    rw [a]
    have w := norm_add_le (z₀-p) ((0.01*r) • gradient f p)
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 0.01*r),sheet_unit l h] at w
    linarith only [w,q,hv,d,norm_sub_le (z₀-p+(0.01*r) • gradient f p) v]
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) q 2) u.le
  have g : K * ‖X‖^2 < 2*⟪X,gradient f p⟫ := by
    have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 2) u.le
    rw [a] at j ⊢
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sheet_unit l h]
    linarith only [s.plasma l h _ e,b,j,c,d,mul_le_mul_of_nonneg_right k d.le]
  apply (s.balls l h).1
  rw [mem_ball,dist_eq_norm,← sub_sub]
  change ‖X-K⁻¹ • gradient f p‖ < K⁻¹
  apply lt_of_pow_lt_pow_left₀ 2 (inv_pos.mpr u).le
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr u).le,
    sheet_unit l h,mul_one]
  linarith only [show ‖X‖^2 < K⁻¹ * (2 * ⟪X,gradient f p⟫) from (lt_inv_mul_iff₀ u).mpr g]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
