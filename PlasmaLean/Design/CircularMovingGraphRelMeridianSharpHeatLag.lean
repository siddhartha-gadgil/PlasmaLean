/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatReaction

/-! # Integration up to the terminal time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {T D E : ℝ}

def inverseRoot (T t : ℝ) := (T-t) ^ (-(1/2):ℝ)

theorem inverseRoot_eq (h : t ≤ T) : inverseRoot T t = (√(T-t))⁻¹ := by
  rw [inverseRoot,rpow_neg (sub_nonneg.mpr h),sqrt_eq_rpow]

theorem inverseRoot_int (T t : ℝ) : IntegrableOn (inverseRoot T) (Ioc t T) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a:=T-t) (b:=0)
    (by norm_num : (-1:ℝ) < -(1/2))).comp_sub_left T
  rw [sub_zero,sub_sub_cancel] at h
  exact h.1

theorem inverseRoot_integral (h : t ≤ T) :
    (∫ s in Ioc t T, inverseRoot T s) = 2 * √(T-t) := by
  rw [← intervalIntegral.integral_of_le h]
  have k := intervalIntegral.integral_comp_sub_left (a:=t) (b:=T)
    (fun s : ℝ => s ^ (-(1/2):ℝ)) T
  unfold inverseRoot
  rw [k,sub_self,integral_rpow (Or.inl (by norm_num)),
    show (-(1/2):ℝ)+1 = 1/2 by norm_num,zero_rpow (by norm_num),sqrt_eq_rpow]
  ring

theorem on_window {F : ℝ → ℝ} (h : t ≤ T) (h₁ : T-t ≤ 1) (p : 0 ≤ D)
    (k : ∀ᵐ s ∂volume.restrict (Ioo t T), ‖F s‖ ≤ D + E / √(T-s)) :
    |∫ s in Ioc t T, F s| ≤ (D + 2*E) * √(T-t) := by
  have a : IntegrableOn (fun s => D + E * inverseRoot T s) (Ioc t T) :=
    (integrable_const D).add ((inverseRoot_int T t).const_mul E)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le a ?_).trans ?_
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [k,ae_restrict_mem measurableSet_Ioo] with s hs h₀
    rw [inverseRoot_eq h₀.2.le,←div_eq_mul_inv]
    exact hs
  rw [integral_add (integrable_const D) ((inverseRoot_int T t).const_mul E),
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,
    integral_const_mul,inverseRoot_integral h]
  have c : T-t ≤ √(T-t) := le_sqrt_of_sq_le (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left c p]

theorem time_sub {f G : ℝ → ℝ} {B : ℝ} (g : IntegrableOn G (Ioc 0 10))
    (e : ∀ t ∈ Icc (0:ℝ) 10, f t = B + ∫ s in Ioc 0 t, G s)
    (ht : t ∈ Icc (0:ℝ) 10) (hT : T ∈ Icc (0:ℝ) 10) (l : t ≤ T) :
    f T - f t = ∫ s in Ioc t T, G s := by
  have a := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (g.mono_set (Ioc_subset_Ioc_right ht.2))
  have b := (intervalIntegrable_iff_integrableOn_Ioc_of_le l).mpr
    (g.mono_set (Ioc_subset_Ioc ht.1 hT.2))
  have k := intervalIntegral.integral_add_adjacent_intervals a b
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le l,
    intervalIntegral.integral_of_le hT.1] at k
  rw [e t ht,e T hT,← k]
  ring

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
