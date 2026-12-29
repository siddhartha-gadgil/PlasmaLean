/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceRemainder
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceTail

/-! # A relative force bound and the surface mass estimate -/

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


theorem mass_nonneg (h : 0 < r) (μ : Measure Space) (x : Space) :
    0 ≤ mass r μ x := integral_nonneg fun _ => nonneg h _

theorem mass_bound [IsFiniteMeasure μ] (h : 0 < r)
    (b : μ.real (closedBall x r) ≤ M*r^2) :
    mass r μ x ≤ kernelTop*M / r := by
  let f (y : Space) := density r (x-y)
  have a : ∀ y ∉ closedBall x r, f y = 0 := by
    intro y hy
    exact zero h (le_of_not_ge fun t => hy (by rwa [mem_closedBall,dist_comm,dist_eq_norm]))
  have j : ∀ᵐ y ∂μ.restrict (closedBall x r), ‖f y‖ ≤ kernelTop/r^3 :=
    Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (nonneg h _)]
      exact density_cap h _
  have u := norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero a] at u
  apply (le_abs_self _).trans
  exact (u.trans (mul_le_mul_of_nonneg_left b
    (div_nonneg top_pos.le (by positivity)))).trans_eq (by field_simp)

theorem Control.size (c : Control a K) (h : 0 < r) (x : Space) :
    ‖force b d g A B p r x‖ ≤ coefficient K * (r * mass r (areaMeasure b) x) +
      K * fraction r O x := by
  have u : ∀ᵐ y ∂areaMeasure b, ‖density r (x-y) • mismatch O d g A B r x y‖ ≤
      density r (x-y) * (coefficient K*r) := by
    filter_upwards [a.level.support] with y hy
    rcases lt_or_ge ‖x-y‖ r with e|e
    · rw [norm_smul,Real.norm_of_nonneg (nonneg h _)]
      exact mul_le_mul_of_nonneg_left (c.value h hy (by linarith)) (nonneg h _)
    simp [zero h e]
  have t := norm_integral_le_of_norm_le
    ((integrable_shift (smooth r).continuous (compact h) x).mul_const _) u
  rw [integral_mul_const] at t
  rw [a.integrated h]
  exact (norm_add_le _ _).trans (add_le_add (t.trans_eq (by unfold mass average; ring))
    (c.tail_value h x))

theorem Control.relative (c : Control a K) (h : 0 < r)
    (j : coefficient K ≤ M) (k : K ≤ M) (x : Space) :
    ‖force b d g A B p r x‖ ≤ M * (r * mass r (areaMeasure b) x + fraction r O x) := by
  rw [mul_add]
  exact (c.size h x).trans (add_le_add
    (mul_le_mul_of_nonneg_right j (mul_nonneg h.le (mass_nonneg h _ _)))
    (mul_le_mul_of_nonneg_right k (range h O x).1))

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
