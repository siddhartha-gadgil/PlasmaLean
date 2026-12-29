/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceRemainder
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceTail

/-! # Uniform control of the force at neighbouring launch coordinates -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}
variable {a : Face b d g A B p}


def constant (K : ℝ) := kernelSlope*coefficient K + kernelTop*variation K

theorem constant_pos (k : 0 < K) : 0 < constant K :=
  add_pos (mul_pos slope_pos (coefficient_pos k)) (mul_pos top_pos (variation_pos k))

theorem Face.continuous (a : Face b d g A B p) (r : ℝ) (x : Space) :
    Continuous (mismatch O d g A B r x) := by
  have j := jump_continuous a.level a.left.continuous a.right.continuous
  have h : Continuous (discrepancy O A B r x) :=
    continuous_const.sub (a.right.continuous.add
      ((a.left.continuous.sub a.right.continuous).const_smul (fraction r O x)))
  exact ((continuous_const.mul (continuous_const.sub a.squared.smooth.continuous)
    ).smul a.level.normal_continuous).sub
    ((crossBilinear.continuous.comp j).clm_apply h)

theorem Control.term_delta (c : Control a K) (h : 0 < r)
    (e : ‖x-z‖ ≤ r) (m : y ∈ frontier O) (d₀ : ‖x-y‖ ≤ 2*r) :
    ‖density r (x-y) • mismatch O d g A B r x y -
      density r (z-y) • mismatch O d g A B r z y‖ ≤ constant K/r^3 * ‖x-z‖ := by
  have eq (s t : ℝ) (X Y : Space) : s • X-t • Y = (s-t) • X+t • (X-Y) := by module
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (nonneg h _)]
  have i := density_delta h x z y
  have j := density_cap h (z-y)
  refine (add_le_add
    (mul_le_mul i (c.value h m d₀) (norm_nonneg _) ((norm_nonneg _).trans i))
    (mul_le_mul j (c.delta h m d₀ z e) (norm_nonneg _) ((nonneg h _).trans j))).trans_eq ?_
  unfold constant
  field_simp

theorem Control.change (c : Control a K) (h : 0 < r) (e : ‖x-z‖ ≤ r)
    (t : (areaMeasure b).real (closedBall x (2*r)) ≤ M * (2*r)^2) :
    ‖force b d g A B p r x - force b d g A B p r z‖ ≤
      (4*M*constant K+2*K*kernelL1)/r * ‖x-z‖ := by
  let F (x y : Space) := density r (x-y) • mismatch O d g A B r x y
  have i (w) : Integrable (F w) (areaMeasure b) := weighed h (a.continuous r w) w
  have f : ∀ y ∉ closedBall x (2*r), F x y - F z y = 0 := by
    intro y hy
    obtain ⟨l,j⟩ := region_two h e hy
    simp [F,l,j]
  have j : ∀ᵐ y ∂(areaMeasure b).restrict (closedBall x (2*r)),
      ‖F x y-F z y‖ ≤ constant K/r^3 * ‖x-z‖ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae a.level.support] with y hy m
    exact c.term_delta h e m (by rwa [mem_closedBall,dist_comm,dist_eq_norm] at hy)
  have u := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero f,integral_sub (i x) (i z)] at u
  have v := u.trans (mul_le_mul_of_nonneg_left t
    (mul_nonneg (div_nonneg (constant_pos c.pos).le (by positivity)) (norm_nonneg _)))
  rw [a.integrated h,a.integrated h,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add v (c.tail_delta h e))).trans_eq (by field_simp; ring)

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
