/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarRecover

/-! # Identifying the meridional current on almost every time slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {F : ℝ → ℝ → ℝ}

/-- Each angular section regularizes in time even when its pointwise
representative has been changed on a time-null set. -/
def sectionRegular (F : ℝ → ℝ → ℝ) :=
  ∀ s ∈ Icc 0 (2*π), ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 10) ∧
    F s =ᵐ[volume.restrict (Ioc 0 10)] g

private theorem measured_read {G : ℝ × ℝ → ℝ} (m : Measurable G) (δ : ℝ) :
    Measurable (fun z : ℝ × ℝ => readAt (fun u => G (z.1,u)) z.2 δ) := by
  let K := {y : (ℝ × ℝ) × ℝ | y.2 ∈ Ioc y.1.2 (min (y.1.2 + δ) 10)}
  have p : MeasurableSet K :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.snd.add_const δ |>.min measurable_const))
  let H (y : (ℝ × ℝ) × ℝ) := G (y.1.1,y.2)
  have q : Measurable H := m.comp (measurable_fst.fst.prodMk measurable_snd)
  have eq : (fun z : ℝ × ℝ => readAt (fun u => G (z.1,u)) z.2 δ) =
      (fun z => δ⁻¹ * ∫ u, K.indicator H (z,u)) := by
    funext z
    rw [readAt,← integral_indicator measurableSet_Ioc]
    rfl
  rw [eq]
  exact measurable_const.mul ((q.indicator p).stronglyMeasurable.integral_prod_right').measurable

private theorem ae_inner : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), t ∈ Ioo 0 10 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem measurableCut.recover (m : measurableCut F) (k : sectionRegular F) :
    measurableCut (fun s => recovered (F s)) := by
  unfold measurableCut at m ⊢
  have : SFinite angles := by unfold angles; infer_instance
  let G := m.mk (Function.uncurry F)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ))
    (f:=fun δ z => readAt (fun u => G (z.1,u)) z.2 δ)
  · exact fun δ => (measured_read m.stronglyMeasurable_mk.measurable δ).aestronglyMeasurable
  have p : ∀ᵐ s ∂angles, s ∈ Ioc 0 (2*π) := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae p,
    Measure.quasiMeasurePreserving_snd.ae ae_inner,
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod m.ae_eq_mk)]
    with z hz ht eq
  obtain ⟨g,c,a⟩ := k _ (Ioc_subset_Icc_self hz)
  have v := read_limit c a ht
  change Tendsto _ _ (𝓝 (recovered (F z.1) z.2))
  rw [recovered,v.limUnder_eq]
  exact read_limit c ((EventuallyEq.symm eq).trans a) ht

theorem section_equality (m : measurableCut F) (k : sectionRegular F) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      (fun s => F s t) =ᵐ[angles] (fun s => recovered (F s) t) := by
  have v := m.recover k
  unfold measurableCut at m v
  have : SFinite angles := by unfold angles; infer_instance
  have a : Function.uncurry F =ᵐ[angles.prod (volume.restrict (Ioc (0:ℝ) 10))]
      Function.uncurry (fun s => recovered (F s)) := by
    refine m.ae_eq_mk.trans (EventuallyEq.trans ?_ v.ae_eq_mk.symm)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      m.stronglyMeasurable_mk.measurable v.stronglyMeasurable_mk.measurable)).mpr
    have p : ∀ᵐ s ∂angles, s ∈ Ioc 0 (2*π) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [p,Measure.ae_ae_of_ae_prod m.ae_eq_mk,
      Measure.ae_ae_of_ae_prod v.ae_eq_mk] with s hs hf hg
    obtain ⟨g,c,b⟩ := k _ (Ioc_subset_Icc_self hs)
    filter_upwards [hf,hg,ae_inner,b] with t u w ht eq
    exact u.symm.trans ((eq.trans (read_limit c b ht).limUnder_eq.symm).trans w)
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae a)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
