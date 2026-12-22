/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphSpeed

/-! # Constructing the pressure work of a moving normal graph -/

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

namespace CurvedFace

theorem motion (i : CurvedFace) {t : ℝ} (b : i.Balanced t)
    {h : Plane → ℝ → ℝ} (ch : ContDiff ℝ 1 (Function.uncurry h)) (zero : ∀ q, h q 0 = 0) :
    ∃ m : i.Motion, m.t = t ∧ m.h = h ∧ m.f = graphRate h ∧
      ∀ q r, m.a q r = i.factorAt (r,q) := by
  obtain ⟨δ,M,pd,pm,cf,bd⟩ := i.difference_bound b
  obtain ⟨c,C,near⟩ := graph_speed ch zero pd
  let a := fun q r => i.factorAt (r,q)
  let bound := fun q => 2 * ‖i.area q‖ * (M * C^2)
  have ca : Continuous i.area := jac_cont i.toClockFace
  have op : MeasurableSet angularOpen := measurableSet_Ioo.prod measurableSet_Ioo
  have inc : angularOpen ⊆ angularCell := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨⟨t,b,a,h,graphRate h,c,?_,?_,bound,?_,cell_integrable (by unfold bound; fun_prop)⟩,
    rfl,rfl,rfl,fun _ _ => rfl⟩
  · apply Eventually.of_forall
    intro q
    have d : ContDiff ℝ 1 (h q) := ch.comp (contDiff_const.prodMk contDiff_id)
    exact ⟨i.factor_zero q,Eventually.of_forall fun r =>
      (i.factor_cont.comp (continuous_id.prodMk continuous_const)).continuousAt,
      zero q,(d.differentiable one_ne_zero 0).hasDerivAt⟩
  · filter_upwards [near] with s hs
    have cs : Continuous (fun q => h q s) := ch.continuous.comp (continuous_id.prodMk continuous_const)
    have cc := slab_continuous pd cf cs (fun q hq => (hs q hq).1)
    rw [← angularOpen_volume]
    exact ((continuousOn_const.mul (ca.continuousOn.mul (cc.mono inc))).div_const _).aestronglyMeasurable op
  · filter_upwards [near,self_mem_nhdsWithin] with s hs ns
    rw [← angularOpen_volume]
    filter_upwards [ae_restrict_mem op] with q hq
    obtain ⟨sm,lip⟩ := hs q (inc hq)
    have est := slab_norm pm (bd q (inc hq)) sm
    have pos : 0 < s^2 := sq_pos_of_ne_zero (show s ≠ 0 from ns)
    unfold slab bound a
    rw [norm_div,norm_mul,norm_mul,Real.norm_of_nonneg pos.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      div_le_iff₀ pos,mul_assoc]
    have e := est.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) lip 2) pm.le)
    rw [mul_pow,sq_abs] at e
    nlinarith [mul_le_mul_of_nonneg_left e (norm_nonneg (i.area q))]

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
