/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallScalarLayerRate

/-! # First variation of the signed change of a graph domain -/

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

theorem change_rate (i : CurvedFace) {Ω : Set Space} (op : IsOpen Ω)
    (sub : range i.toTestFace.map ⊆ Ω) {P : Space → ℝ} (cp : ContinuousOn P Ω)
    {h : Plane → ℝ → ℝ} (ch : GraphHeight i h) :
    Tendsto (fun s => i.change (fun q => h q s) P / s) (𝓝[≠] 0)
      (𝓝 (∫ q, i.area q * (P (i.toTestFace.map q) * graphRate h q) ∂cellMeasure)) := by
  obtain ⟨r,pr,inc⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open
    op sub
  obtain ⟨δ,pδ,inj⟩ := i.tube_injective
  let d := min δ r
  have pd : 0 < d := lt_min pδ pr
  have jd : InjOn i.tube (Ioo (-d) d ×ˢ angularOpen) :=
    inj.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
      (min_le_left _ _)) Subset.rfl)
  have maps : MapsTo i.tube (Icc (-d) d ×ˢ univ) Ω := by
    intro p hp
    apply inc
    apply mem_cthickening_of_dist_le _ (i.toTestFace.map p.2) _ _ (mem_range_self _)
    simp only [tube,ray,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_neg,i.unit,mul_one,
      Real.norm_eq_abs]
    exact (abs_le.mpr hp.1).trans (min_le_right _ _)
  have c := cp.comp (i.tube_analytic i.normal_analytic).continuous.continuousOn maps
  have cf := (c.mul i.factor_cont.continuousOn).mono
    (Set.prod_mono Subset.rfl (subset_univ angularCell))
  have lim := scalar_layer_rate pd cf ch.smooth ch.start (jac_cont i.toClockFace)
  simp only [Pi.mul_apply,Function.comp_apply,i.factor_zero,mul_one] at lim
  have zero (q) : i.tube (0,q) = i.toTestFace.map q := by simp [tube,ray]
  simp only [zero] at lim
  apply lim.congr'
  filter_upwards [i.graph_small ch.smooth ch.start ch.per pd] with s hs
  have cs : Continuous (fun q => h q s) :=
    ch.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  rw [(i.signed_tube pd jd cs hs c).1]
  rfl

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
