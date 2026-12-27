/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Integral.SegmentTranslation
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainCells

/-! # Translations controlled by the integrated physical gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {f g : Space → ℝ}

theorem gradient_segment (c : ContDiff ℝ 1 f) (x s : Space) :
    ‖f (x+s) - f x‖ ≤ ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ f (x + t • s)‖ * ‖s‖ := by
  have m : Continuous (fun t : ℝ => fderiv ℝ f (x + t • s)) :=
    (c.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t • s))
      (fderiv ℝ f (x + t • s) s) t := by
    have h := ((hasDerivAt_id' t).smul_const s).const_add x
    rw [one_smul] at h
    exact ((c.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt _ h
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => d t) ((m.clm_apply continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero] at u
  rw [← u]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (m.norm.mul continuous_const).integrableOn_Ioc
      (ae_of_all _ fun _ => ContinuousLinearMap.le_opNorm _ _))

/-- The physical momentum translation inequality on all of space. Joint
integrability along the unit segment uses Tau Ceti's segment theorem. -/
theorem smooth_shift (c : ContDiff ℝ 1 f)
    (i : Integrable (fun x => ‖fderiv ℝ f x‖)) (s : Space) :
    (∫ x, ‖f (x+s)-f x‖) ≤ (∫ x, ‖fderiv ℝ f x‖) * ‖s‖ := by
  have a := (i.comp_add_smul_prod s).mul_const ‖s‖
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    a.integral_prod_left (ae_of_all _ fun x => gradient_segment c x s))
  let F (x : Space) (t : ℝ) := ‖fderiv ℝ f (x+t • s)‖ * ‖s‖
  change (∫ x, ∫ t in Ioc (0:ℝ) 1, F x t) ≤ _
  rw [integral_integral_swap (f:=F) a]
  have e (t : ℝ) : (∫ x, F x t) = (∫ x, ‖fderiv ℝ f x‖) * ‖s‖ := by
    unfold F
    rw [integral_mul_const,integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖)]
  simp only [e,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul,
    le_refl]

theorem comparison_shift (i : Integrable f) (j : Integrable g) (s : Space) :
    (∫ x, ‖f (x+s)-f x‖) ≤ 2 * normOne volume (f-g) + ∫ x, ‖g (x+s)-g x‖ := by
  have a := (i.sub j).norm
  have b := a.comp_add_right s
  have c := ((j.comp_add_right s).sub j).norm
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((b.add a).add c) ?_)
  · rw [integral_add' (b.add a) c,integral_add' b a,integral_add_right_eq_self (fun x => ‖(f-g) x‖),two_mul,normOne]
    exact le_rfl
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply]
  have u := norm_sub_le (f (x+s)-g (x+s)) (f x-g x)
  have v := norm_add_le (f (x+s)-g (x+s)-(f x-g x)) (g (x+s)-g x)
  rw [show f (x+s)-g (x+s)-(f x-g x)+(g (x+s)-g x) = f (x+s)-f x by abel] at v
  exact v.trans (add_le_add u le_rfl)

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
