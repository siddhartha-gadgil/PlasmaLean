/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinLineShift

/-! # A uniform spectral estimate on a single Doppler slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Doppler

/-- Bounded, measurable incident brightness with finite total stock.
The bound on its height is *not* used in the final inequality. -/
structure Occupation (θ : ℝ → ℝ) : Prop where
  nonneg : ∀ ν, 0 ≤ θ ν
  measurable : Measurable θ
  bounded : ∃ K : ℝ, ∀ ν, ‖θ ν‖ ≤ K
  finite : Integrable (fun ν => modeDensity ν * θ ν)

variable {s : Shift} {θ : ℝ → ℝ}

theorem modes_nonneg (ν : ℝ) : 0 ≤ modeDensity ν := by
  have := light_pos
  unfold modeDensity
  positivity

theorem Occupation.stock_nonneg (c : Occupation θ) : 0 ≤ stock θ :=
  integral_nonneg fun ν => mul_nonneg (modes_nonneg ν) (c.nonneg ν)

theorem freq_order (a : allowed s) : freq s 55 ≤ freq s 0 := by
  have d := denominator a (show (0:ℝ) ∈ Icc 0 55 by norm_num)
  have m := mass_pos
  have g := gyro_pos
  have j := zero_le_one.trans a.1
  exact div_le_div_of_nonneg_left (by positivity) d.1 (by unfold denom; linarith)

theorem transform (a : allowed s) (f : ℝ → ℝ) :
    (∫ k in Ioc (0:ℝ) 55, f (freq s k) * jac s k) =
      ∫ ν in Ioc (freq s 55) (freq s 0), f ν := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f:=freq s) (f':=fun k => -jac s k) (a:=(0:ℝ)) (b:=55) (g:=f)
  have le : (0:ℝ) ≤ 55 := by norm_num
  rw [uIcc_of_le le,min_eq_left le,max_eq_right le] at h
  specialize h (fun _ hk => (change a hk).continuousAt.continuousWithinAt)
    (fun _ hk => change a (Ioo_subset_Icc_self hk)) (fun _ hk => ?_)
  · have j := (bounds a (Ioo_subset_Icc_self hk)).2
    linarith only [j]
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_ge (freq_order a)] at h
  simpa only [Function.comp_apply,mul_neg,integral_neg,neg_inj] using h

private theorem integrable (a : allowed s) (c : Occupation θ) :
    IntegrableOn (fun k => (modeDensity (freq s k) * θ (freq s k)) * jac s k)
      (Ioc (0:ℝ) 55) := by
  obtain ⟨K,b⟩ := c.bounded
  have cf : ContinuousOn (freq s) (Icc 0 55) :=
    fun _ h => (change a h).continuousAt.continuousWithinAt
  have cj : ContinuousOn (jac s) (Icc 0 55) := by
    apply continuousOn_const.div (show ContinuousOn (fun k => (denom s k)^2) _ by
      unfold denom; fun_prop)
    exact fun _ h => pow_ne_zero _ (denominator a h).1.ne'
  have g := (((show Continuous modeDensity by unfold modeDensity; fun_prop).comp_continuousOn cf).norm.mul (continuousOn_const (c:=K))).mul cj.norm
  have f : Measurable (freq s) := by unfold freq denom; fun_prop
  have j : Measurable (jac s) := by unfold jac denom; fun_prop
  refine ((g.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).mono'
    (((((show Measurable modeDensity by unfold modeDensity; fun_prop).comp f).mul
      (c.measurable.comp f)).mul j).aestronglyMeasurable) ?_
  filter_upwards with k
  simp only [norm_mul,Function.comp_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
    (norm_nonneg _)

theorem Occupation.slice (c : Occupation θ) (a : allowed s) :
    (∫ k in Ioc (0:ℝ) 55, θ (freq s k)) ≤ 2e16 * stock θ := by
  have j := c.finite
  have n : 0 ≤ᵐ[volume] (fun ν => modeDensity ν * θ ν) :=
    ae_of_all _ fun ν => mul_nonneg (modes_nonneg _) (c.nonneg ν)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s:=Ioc (freq s 55) (freq s 0)) j n) (by norm_num : (0:ℝ) ≤ 2e16))
  rw [← transform a,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => c.nonneg _) ((integrable a c).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  have b := mul_le_mul_of_nonneg_right (jacobian a (Ioc_subset_Icc_self hk)) (c.nonneg (freq s k))
  linarith only [b]

end Doppler

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
