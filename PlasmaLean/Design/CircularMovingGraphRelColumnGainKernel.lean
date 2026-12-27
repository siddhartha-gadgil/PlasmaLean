/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainFuel

/-! # A common kernel for the momentum error and the derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {η C B : ℝ} {f : Space → ℝ}

/-- The same translation integral controls both terms of the regularization. -/
def cost (η : ℝ) (h : Space) := bump η h + η * ‖fderiv ℝ (bump η) h‖

theorem cost_cont (η : ℝ) : Continuous (cost η) :=
  (bump_smooth η).continuous.add (continuous_const.mul
    ((bump_smooth η).continuous_fderiv (by simp)).norm)

theorem cost_nonneg (p : 0 < η) (h : Space) : 0 ≤ cost η h :=
  add_nonneg (bump_nonneg p _) (mul_nonneg p.le (norm_nonneg _))

theorem cost_off (p : 0 < η) (h : Space) (a : η < ‖h‖) : cost η h = 0 := by
  have m : h ∉ tsupport (bump η) := by
    have j : Function.support (bump η : Space → ℝ) ⊆ closedBall 0 η := by
      intro y hy
      exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun k => hy (bump_off p k.le))
    exact fun e => a.not_ge (mem_closedBall_zero_iff.mp (closure_minimal j isClosed_closedBall e))
  rw [cost,bump_off p a.le,fderiv_of_notMem_tsupport ℝ m,norm_zero,mul_zero,zero_add]

theorem cost_int (p : 0 < η) : Integrable (cost η) :=
  (cost_cont η).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 η)
      fun x hx => cost_off p x (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)))

theorem cost_mass :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η > 0, (∫ h, cost η h) ≤ D := by
  obtain ⟨R,r,b⟩ := bump_bounds (X:=Space)
  refine ⟨volume.real (ball (0:Space) 1) * (R+R),
    mul_nonneg measureReal_nonneg (add_nonneg r.le r.le),?_⟩
  intro η p
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=closedBall (0:Space) η) (fun x h => cost_off p x
      (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr h)))]
  have j : IntegrableOn (fun _ : Space => (R+R)/η^3) (closedBall 0 η) :=
    integrableOn_const measure_closedBall_lt_top.ne
  apply le_trans (integral_mono (cost_int p).integrableOn j ?_)
  · rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_closedBall _ _ p.le,
      show Module.finrank ℝ Space = 3 by simp [Space]]
    exact le_of_eq (by field_simp)
  intro x
  obtain ⟨d,t⟩ := b η p x
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at d t
  exact (add_le_add d (mul_le_mul_of_nonneg_left t p.le)).trans_eq (by field_simp; ring)

def difference (η : ℝ) (f : Space → ℝ) (x h : Space) :=
  cost η h * ‖f (x-h)-f x‖

theorem diff_nonneg (p : 0 < η) (f : Space → ℝ) (x h : Space) :
    0 ≤ difference η f x h :=
  mul_nonneg (cost_nonneg p _) (norm_nonneg _)

theorem Fuel.smear_cost (a : Fuel C B f) (p : 0 < η) (x : Space)
    (j : Integrable (difference η f x)) :
    ‖f x - smear η f x‖ ≤ (∫ h, difference η f x h) ∧
    η * ‖fderiv ℝ (smear η f) x‖ ≤ (∫ h, difference η f x h) := by
  constructor
  · rw [norm_sub_rev,← congrFun (a.centered p (f x)) x,smear]
    apply le_trans (norm_integral_le_integral_norm _)
    rw [← integral_sub_left_eq_self _ volume x]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) j ?_
    filter_upwards with y
    rw [sub_sub_cancel,norm_mul,Real.norm_of_nonneg (bump_nonneg p _),mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg p.le (norm_nonneg _))) (norm_nonneg _)
  rw [a.smear_derivative p]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) p.le)
  rw [← integral_const_mul,← integral_sub_left_eq_self _ volume x]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg p.le (norm_nonneg _)) j ?_
  filter_upwards with y
  rw [sub_sub_cancel,norm_smul,mul_comm ‖f (x-y) - f x‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (bump_nonneg p _)) (norm_nonneg _)

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
