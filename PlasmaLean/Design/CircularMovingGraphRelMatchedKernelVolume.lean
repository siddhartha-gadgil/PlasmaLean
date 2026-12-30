/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelTail

/-! # Scale-independent upper mass bound for the mollified gas -/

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

def fraction (r : ℝ) (O : Set Space) : Space → ℝ := mass r (volume.restrict O)
def upper := volume.real (ball (0:Space) 1) * factor
def lower := (upper / 16^3) * Real.exp (-1)

theorem upper_pos : 0 < upper :=
  mul_pos (ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne) factor_pos

theorem lower_pos : 0 < lower :=
  mul_pos (div_pos upper_pos (by norm_num)) (Real.exp_pos _)

theorem shift (p : 0 < r) (x : Space) :
    Integrable (fun y => density r (x-y)) :=
  ((smooth r).continuous.integrable_of_hasCompactSupport (compact p)).comp_sub_left x

theorem range (p : 0 < r) (O : Set Space) (x : Space) : fraction r O x ∈ Icc (0:ℝ) 1 := by
  have t := setIntegral_le_integral (s:=O) (shift p x) (Eventually.of_forall
    fun y => nonneg p (x-y))
  rw [integral_sub_left_eq_self _ volume,probability p] at t
  exact ⟨integral_nonneg (fun _ => nonneg p _),t⟩

theorem mass_upper (p : 0 < r) (h : s ∈ Ioc (0:ℝ) 1) (m : MeasurableSet O)
    (e : ∀ y ∈ O, r*(1-s) ≤ ‖x-y‖) :
    fraction r O x ≤ upper * tail s := by
  let f := (closedBall x r).indicator (fun _ => factor/r^3 * tail s)
  have j : Integrable f :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have g : ∀ y, 0 ≤ f y := by
    intro y
    refine indicator_nonneg (fun _ _ => ?_) _
    exact mul_nonneg (div_nonneg factor_pos.le (by positivity)) (tail_pos s).le
  have b : ∀ y ∈ O, density r (x-y) ≤ f y := by
    intro y hy
    by_cases l : y ∈ closedBall x r
    · rw [show f y = factor/r^3 * tail s from indicator_of_mem l _]
      exact density_upper p h (e y hy)
    rw [zero p (le_of_not_ge (fun d => l (by rwa [mem_closedBall,dist_comm,dist_eq_norm])))]
    exact g y
  apply (setIntegral_mono_on (shift p x).integrableOn j.integrableOn m b).trans
  apply (setIntegral_le_integral j (Eventually.of_forall g)).trans
  unfold f
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,
    volume.addHaar_real_closedBall x p.le,dimension,smul_eq_mul,upper]
  field_simp
  exact le_rfl

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
