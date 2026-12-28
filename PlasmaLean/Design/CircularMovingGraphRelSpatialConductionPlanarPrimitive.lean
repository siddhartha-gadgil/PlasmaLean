/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarLocal

/-! # The primitive of the transverse current on the physical fan -/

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

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem local_integral (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) (i : Fin 6) (ht : h ∈ Icc 0 T) :
    let g := linePhase r.b r.g
    prefixIntegral (sectionMean (speedTerm r i)) h =
      (∫ z in front h, generator e L angle H g i z) +
        (∫ z in front h, reagent d par L g i z) := by
  intro g
  let f := generator e L angle H g i
  let k := reagent d par L g i
  have q : Planar.slab h ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) le_rfl
  have j := (speed_law r a b i).source.mono_measure q
  have e := local_speed r v ht.2 pulse i
  have p : Integrable (fun z => f z + k z) (volume.restrict (front h)) := by
    rw [← slab_front]
    exact (integrable_indicator_iff (front_meas h)).mp (j.congr e)
  have u : Integrable f (volume.restrict (front h)) := (generator_front r i ht.1).1
  have w : Integrable k (volume.restrict (front h)) := by
    apply (p.sub u).congr
    filter_upwards with z
    simp
  change (∫ t in Ioc 0 h, ∫ x, speedTerm r i (t,x)) = _
  erw [← integral_prod _ j,integral_congr_ae e,integral_indicator (front_meas h),slab_front]
  exact integral_add u w

theorem trace_integral (a : Launch l L) (b : Launch r₀ L) (v : Untouched r)
    (pulse : T ≤ 10) (i : Fin 6) :
    let g := linePhase r.b r.g
    ∀ᵐ h ∂volume.restrict (Ioc 0 T),
      IntegrableOn (fun y => integralTest (input L i) (cellsOf L g (h,y))) (Ioo (-h) h) ∧
      (∫ y in Ioo (-h) h, integralTest (input L i) (cellsOf L g (h,y))) =
        (∫ z in front h, generator e L angle H g i z) +
          (∫ z in front h, reagent d par L g i z) := by
  intro g
  have m := speed_law r a b i
  filter_upwards [m.law,m.values.prod_right_ae,
    Measure.ae_ae_of_ae_prod (local_state r v pulse i),ae_restrict_mem measurableSet_Ioc]
    with t j u y ht
  have w : (fun x => Change.state L g (input L i) instrument (t,x)) =ᵐ[volume]
      (Ioo (-t) t).indicator (fun x => integralTest (input L i) (cellsOf L g (t,x))) := y
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp (u.congr w),?_⟩
  rw [← integral_indicator measurableSet_Ioo,← integral_congr_ae w]
  rw [representative,zero_add] at j
  exact j.trans (local_integral r a b v pulse i (Ioc_subset_Icc_self ht))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
