/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelRolling

/-! # Normal rays and distance to the exterior of the smoothed gas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}
variable {R : ℝ} {y n : Space}

theorem axial (k : ‖n‖ = 1) (y : Space) (t u : ℝ) :
    dist (y+t • n) (y+u • n) = |t-u| := by
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,k,mul_one,Real.norm_eq_abs]

/-- Any nearest point at positive distance puts the exterior point
on the outward normal. No regularity of the nearest point map is needed. -/
theorem exterior (a : Rolling O R) (p : 0 < infDist x O) :
    ∃ y n : Space, ‖n‖ = 1 ∧ x = y + infDist x O • n ∧ ball (y + R • n) R ⊆ Oᶜ := by
  obtain ⟨y,f,e⟩ := front a (fun b => p.ne' (infDist_zero_of_mem b))
  obtain ⟨n,k,b,c⟩ := a.normal y f
  have l := (disjoint_ball_ball_iff p a.positive).mp
    (disjoint_ball_infDist.mono_right b)
  rw [e,dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub,add_sub_right_comm] at l
  have m : ‖R • n‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos a.positive,k,mul_one]
  have h := norm_add_eq_iff_real.mp (le_antisymm (norm_add_le (x-y) (R • n))
    (by rwa [m]))
  rw [m,← dist_eq_norm,← e,smul_comm] at h
  refine ⟨y,n,k,?_,c⟩
  have u : x-y = infDist x O • n := smul_right_injective Space a.positive.ne' h
  exact sub_eq_iff_eq_add'.mp u

theorem ray_distance (a : Rolling O R) (k : ‖n‖ = 1) (c : ball (y + R • n) R ⊆ Oᶜ)
    {t : ℝ} (m : t ≤ R) : t ≤ infDist (y+t • n) O := by
  apply (le_infDist a.nonempty).mpr
  intro z hz
  have l : R ≤ dist z (y+R • n) := le_of_not_gt (fun e => c (mem_ball.mpr e) hz)
  have b := dist_triangle z (y+t • n) (y+R • n)
  rw [axial k,abs_of_nonpos (sub_nonpos.mpr m),dist_comm z (y+t • n)] at b
  linarith

theorem depth_distance (a : Rolling O R) (u : r ≤ R)
    (p : 0 < infDist x O) (b : infDist x O ≤ r) :
    infDist x (thickening r O)ᶜ ≤ r - infDist x O := by
  obtain ⟨y,n,k,e,c⟩ := exterior a p
  have l : y+r • n ∈ (thickening r O)ᶜ := fun j =>
    (ray_distance a k c u).not_gt ((mem_thickening_iff_infDist_lt a.nonempty).mp j)
  apply (infDist_le_dist_of_mem l).trans_eq
  conv_lhs => rw [e]
  rw [axial k,abs_of_nonpos (sub_nonpos.mpr b),neg_sub]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
