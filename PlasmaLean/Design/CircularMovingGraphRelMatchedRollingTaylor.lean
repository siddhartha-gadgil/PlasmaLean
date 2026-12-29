/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRealize
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxDevice
public import PlasmaLean.Design.CircularMovingGraphMovedTrace

/-! # Quadratic tangency at the transported torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}

theorem bounded_slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (c : ContDiff ℝ 1 f) (k : HasCompactSupport f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Space, ‖f y - f x‖ ≤ K * ‖y-x‖ := by
  have w : Continuous (fderiv ℝ f) := c.continuous_fderiv one_ne_zero
  obtain ⟨C,h⟩ := w.bounded_above_of_compact_support (k.fderiv ℝ)
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (s:=univ) (f:=f)
  · exact fun a _ => c.differentiable one_ne_zero a
  · exact fun a _ => (h a).trans (le_max_right _ _)
  · exact convex_univ
  · exact mem_univ _
  · exact mem_univ _

theorem taylor (c : ContDiff ℝ 8 d) (k : HasCompactSupport d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Space, d x = 0 → d y = 0 →
      |⟪gradient d x,y-x⟫| ≤ K * ‖y-x‖^2 := by
  have b : ContDiff ℝ 1 (fderiv ℝ d) := c.fderiv_right (by norm_num)
  obtain ⟨M,p,h⟩ := bounded_slope b (k.fderiv ℝ)
  refine ⟨M,p,?_⟩
  intro x y e u
  have l (z : Space) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ d z - fderiv ℝ d x‖ ≤ M * ‖y-x‖ :=
    (h x z).trans (mul_le_mul_of_nonneg_left ((dist_eq_norm z x).symm.le.trans
      (mem_closedBall.mp hz)) p.le)
  have a := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (𝕜:=ℝ) (x:=x) (y:=y) (f:=d) (φ:=fderiv ℝ d x)
    (fun z _ => c.differentiable (by norm_num) z) l
    (convex_closedBall x ‖y-x‖)
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm y x).le)
  rw [inner_gradient_left]
  rw [u,e,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs,mul_assoc,← sq] at a
  exact a

theorem tangent_ball (p : 0 < R) (m : 2*R*K ≤ 1) (a : ‖n‖ = 1)
    (e : |⟪n,y-x⟫| ≤ K * ‖y-x‖^2) : y ∉ ball (x+R • n) R := by
  intro h
  have b := mem_ball.mp h
  rw [dist_eq_norm,← sub_sub] at b
  have v := pow_lt_pow_left₀ b (norm_nonneg _) (show 2 ≠ 0 by norm_num)
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm n _,
    norm_smul,Real.norm_eq_abs,abs_of_pos p,a,mul_one] at v
  nlinarith only [v,mul_le_mul_of_nonneg_right m (sq_nonneg ‖y-x‖),
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans e) p.le]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
