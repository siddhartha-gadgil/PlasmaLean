/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTubeInjective

/-! # Integrals over a layer between two continuous graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


def layer (u v : Label) : Set BoxPoint :=
  {p | p.2 ∈ angularOpen ∧ p.1 ∈ Ioc (u p.2) (v p.2)}

theorem measurable_layer {u v : Label} (cu : Continuous u) (cv : Continuous v) :
    MeasurableSet (layer u v) :=
  ((measurableSet_Ioo.prod measurableSet_Ioo).preimage measurable_snd).inter
    ((measurableSet_lt (cu.measurable.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (cv.measurable.comp measurable_snd)))

theorem layer_integrable {u v : Label} (cu : Continuous u) (cv : Continuous v)
    {F : BoxPoint → ℝ} (cf : Continuous F) : IntegrableOn F (layer u v) := by
  have cp : IsCompact (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨a,la⟩ := cp.bddBelow_image cu.continuousOn
  obtain ⟨b,ub⟩ := cp.bddAbove_image cv.continuousOn
  apply (cf.continuousOn.integrableOn_compact ((isCompact_Icc (a := a) (b := b)).prod cp)).mono_set
  intro p hp
  have hz : p.2 ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π) :=
    ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩
  exact ⟨⟨(la (mem_image_of_mem u hz)).trans hp.2.1.le,
    hp.2.2.trans (ub (mem_image_of_mem v hz))⟩,hz⟩

theorem angularOpen_volume : volume.restrict angularOpen = cellMeasure := by
  rw [angularOpen,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

theorem layer_integral {u v : Label} (cu : Continuous u) (cv : Continuous v)
    {F : BoxPoint → ℝ} (cf : Continuous F) :
    (∫ p in layer u v, F p) = ∫ z, ∫ r in Ioc (u z) (v z), F (r,z) ∂volume ∂cellMeasure := by
  have m := measurable_layer cu cv
  have i := (integrable_indicator_iff m).mpr (layer_integrable cu cv cf)
  rw [← integral_indicator m, Measure.volume_eq_prod ℝ Plane,
    integral_prod_symm _ i, ← angularOpen_volume,
    ← integral_indicator (show MeasurableSet angularOpen from measurableSet_Ioo.prod measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ angularOpen
  · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    simp [Set.indicator,layer,hz]
  · rw [indicator_of_notMem hz]
    simp [Set.indicator,layer,hz]

theorem layer_slice_integrable {u v : Label} (cu : Continuous u) (cv : Continuous v)
    {F : BoxPoint → ℝ} (cf : Continuous F) :
    Integrable (fun z => ∫ r in Ioc (u z) (v z), F (r,z)) cellMeasure := by
  have i := (integrable_indicator_iff (measurable_layer cu cv)).mpr (layer_integrable cu cv cf)
  rw [Measure.volume_eq_prod ℝ Plane] at i
  rw [← angularOpen_volume]
  refine i.integral_prod_right.restrict.congr ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet angularOpen from
    measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with r
  simp [Set.indicator,layer,hz]

theorem signed_integrable {v : Label} (cv : Continuous v) {F : BoxPoint → ℝ} (cf : Continuous F) :
    Integrable (fun z => ∫ r in (0:ℝ)..v z, F (r,z)) cellMeasure :=
  (layer_slice_integrable (continuous_const (y := (0:ℝ))) cv cf).sub
    (layer_slice_integrable cv (continuous_const (y := (0:ℝ))) cf)

theorem signed_layer {v : Label} (cv : Continuous v) {F : BoxPoint → ℝ} (cf : Continuous F) :
    (∫ p in layer (fun _ => 0) v, F p) - (∫ p in layer v (fun _ => 0), F p) =
      ∫ z, (∫ r in (0:ℝ)..v z, F (r,z)) ∂cellMeasure := by
  rw [layer_integral continuous_const cv cf, layer_integral cv continuous_const cf]
  exact (integral_sub (layer_slice_integrable (continuous_const (y := (0:ℝ))) cv cf)
    (layer_slice_integrable cv (continuous_const (y := (0:ℝ))) cf)).symm

end PlasmaLean.Circular.Construction.Flow.Persist
