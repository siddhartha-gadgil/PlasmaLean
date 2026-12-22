/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLineRate

/-! # First variation of a scalar integral over a moving normal layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem scalar_layer_rate {δ : ℝ} (pd : 0 < δ) {F : BoxPoint → ℝ}
    (cf : ContinuousOn F (Icc (-δ) δ ×ˢ angularCell)) {h : Plane → ℝ → ℝ}
    (ch : ContDiff ℝ 1 (Function.uncurry h)) (zero : ∀ q, h q 0 = 0)
    {a : Label} (ca : Continuous a) :
    Tendsto (fun s => (∫ q, a q * (∫ r in (0:ℝ)..h q s, F (r,q)) ∂cellMeasure) / s)
      (𝓝[≠] 0) (𝓝 (∫ q, a q * (F (0,q) * graphRate h q) ∂cellMeasure)) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,bd⟩ := (isCompact_Icc.prod cp).exists_bound_of_continuousOn cf
  obtain ⟨_,C,near⟩ := graph_speed ch zero pd
  have op : MeasurableSet angularOpen := measurableSet_Ioo.prod measurableSet_Ioo
  have inc : angularOpen ⊆ angularCell := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  simp_rw [← integral_div,mul_div_assoc]
  apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖a q‖ * (|M| * C))
  · filter_upwards [near] with s hs
    have cs : Continuous (fun q => h q s) := ch.continuous.comp (continuous_id.prodMk continuous_const)
    have cc := slab_continuous pd cf cs (fun q hq => (hs q hq).1)
    rw [← angularOpen_volume]
    exact (ca.continuousOn.mul ((cc.mono inc).div_const _)).aestronglyMeasurable op
  · filter_upwards [near,self_mem_nhdsWithin] with s hs ne
    rw [← angularOpen_volume]
    filter_upwards [ae_restrict_mem op] with q hq
    obtain ⟨sm,lip⟩ := hs q (inc hq)
    rw [norm_mul,norm_div,Real.norm_eq_abs s]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [div_le_iff₀ (abs_pos.mpr (show s ≠ 0 from ne)),mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left lip (abs_nonneg M))
    have b : ‖∫ r in (0:ℝ)..h q s, F (r,q)‖ ≤ |M| * |h q s - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have t := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-δ) δ from
        ⟨neg_nonpos.mpr pd.le,pd.le⟩) (abs_le.mp sm) (uIoc_subset_uIcc hr)
      exact (bd (r,q) ⟨t,inc hq⟩).trans (le_abs_self M)
    simpa using b
  · exact cell_integrable (ca.norm.mul continuous_const)
  · rw [← angularOpen_volume]
    filter_upwards [ae_restrict_mem op] with q hq
    have d : ContDiff ℝ 1 (h q) := ch.comp (contDiff_const.prodMk contDiff_id)
    exact (line_rate pd (f := fun r => F (r,q)) (cf.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ e => ⟨e,inc hq⟩))
      (zero q) (d.differentiable one_ne_zero 0)).const_mul (a q)

end Persist

end PlasmaLean.Circular.Construction.Flow
