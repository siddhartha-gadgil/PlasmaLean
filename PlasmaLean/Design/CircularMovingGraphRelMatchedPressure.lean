/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedTrial

/-! # Uniform pressure comparisons with the normalized volume fraction -/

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
variable {M : ℝ} {V : Space → Space}
variable {I : Set Space} {f g : Space → ℝ} {a b : ℝ}

theorem fraction_le (i : I ⊆ O) (p : 0 < r) (x : Space) : fraction r I x ≤ fraction r O x :=
  setIntegral_mono_set (shift p x).integrableOn (Eventually.of_forall
    fun y => nonneg p (x-y)) (Eventually.of_forall (fun _ => @i _))

theorem transition_bound (u : Extension M f) (p : 0 < r) (i : I ⊆ O) (x : Space) :
    transition r I f x ∈ Icc (0:ℝ) (M * fraction r O x) := by
  have z := range p I x
  have v := u.bounds p x
  have h := sub_nonneg.mpr z.2
  refine ⟨mul_nonneg (mul_nonneg z.1 h) v.1,?_⟩
  rw [mul_comm M]
  exact mul_le_mul ((mul_le_of_le_one_right z.1 (sub_le_self _ z.1)).trans
    (fraction_le i p x)) v.2 v.1 (range p O x).1

theorem trial_bound (i : I ⊆ O) (u : Extension M f) (v : Extension M g) (p : 0 < r) (x : Space) :
    trial r I O a b f g x ∈
      Icc (min a b * fraction r O x) ((max a b + M) * fraction r O x) := by
  obtain ⟨j,k⟩ := transition_bound u p i x
  obtain ⟨l,m⟩ := transition_bound v p (Set.Subset.refl O) x
  have d := (range p I x).1
  have e := sub_nonneg.mpr (fraction_le i p x)
  unfold trial
  constructor
  · linarith only [j,l,mul_le_mul_of_nonneg_right (min_le_left a b) d,
      mul_le_mul_of_nonneg_right (min_le_right a b) e]
  linarith only [k,m,mul_le_mul_of_nonneg_right (le_max_left a b) d,
    mul_le_mul_of_nonneg_right (le_max_right a b) e]

theorem fraction_inside (p : 0 < r) (e : ball x r ⊆ O) : fraction r O x = 1 := by
  change ∫ y in O, density r (x-y) = 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_sub_left_eq_self,probability p]
  intro y hy
  exact zero p (le_of_not_gt fun b => hy (e (by rwa [mem_ball,dist_comm,dist_eq_norm])))

theorem fraction_outside (p : 0 < r) (m : MeasurableSet O)
    (e : ball x r ⊆ Oᶜ) : fraction r O x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem m] with y hy
  exact zero p (le_of_not_gt fun b => e (by rwa [mem_ball,dist_comm,dist_eq_norm]) hy)

theorem trial_core (p : 0 < r) (i : I ⊆ O) (e : ball x r ⊆ I) :
    fraction r O x = 1 ∧ trial r I O a b f g x = a := by
  have j := fraction_inside p (e.trans i)
  exact ⟨j,by simp [trial,transition,j,fraction_inside p e]⟩

theorem trial_shell (p : 0 < r) (m : MeasurableSet I) (e : ball x r ⊆ O \ I) :
    fraction r O x = 1 ∧ trial r I O a b f g x = b := by
  have j := fraction_inside p (e.trans sdiff_subset)
  have t := fraction_outside p m (fun y z => (e z).2)
  exact ⟨j,by simp [trial,transition,j,t]⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
