/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThermalConstruction

/-! # Distance from a cylindrical launch to the circular axis -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

theorem axis_dist_sq (t u : ℝ) (z : Plane) :
    dist (position t z.1 z.2) (circle u) ^ 2 =
      z.1^2 + z.2^2 + 2*(1+z.1)*(1-cos (t-u)) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three,position,circle,coordVec,cos_sub]
  linear_combination (1+z.1)^2 * sin_sq_add_cos_sq t + sin_sq_add_cos_sq u

theorem axis_distance (t : ℝ) (z : Plane) (h : 0 < 1+z.1) :
    Metric.infDist (position t z.1 z.2) mirrorAxis = √(z.1^2+z.2^2) := by
  apply le_antisymm
  · have ht : circle t ∈ mirrorAxis := by
      rw [← bandAxis_range]
      exact ⟨t/(2*π),by rw [bandAxis,mul_div_cancel₀ _ two_pi_pos.ne']⟩
    apply (Metric.infDist_le_dist_of_mem ht).trans
    apply Real.le_sqrt_of_sq_le
    simp [axis_dist_sq]
  · apply (Metric.le_infDist mirrorAxis_nonempty).mpr
    rintro _ ⟨u,_,rfl⟩
    rw [Real.sqrt_le_iff,axis_dist_sq]
    exact ⟨dist_nonneg,le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (cos_le_one _)))⟩

theorem plane_le_radius (t : ℝ) (z : Plane) (h : 0 < 1+z.1) :
    ‖z‖ ≤ Metric.infDist (position t z.1 z.2) mirrorAxis := by
  rw [axis_distance t z h,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [sq_abs] <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

end PlasmaLean.Circular.Construction.Flow.PhaseData
