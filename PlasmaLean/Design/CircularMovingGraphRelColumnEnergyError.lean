/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergySpatial

/-! # Integrability of the smoothing errors on every compact region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Confined

variable {T : ℝ} {F : ℝ → Y → ℝ} {V : ℝ → Y → Y} {k : Y → ℝ}

theorem drift (u : Confined T F) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (v : Confined T V) :
    Confined T (fun t => driftError (F t) k (V t)) := by
  have m := (show Continuous (fun z : Y × Y => z.1-z.2) by fun_prop)
  have a := ((v.pull continuous_fst).pair (v.pull m)).through
    (show Continuous (fun z : Y × Y => z.1-z.2) by fun_prop)
  have b := (u.pull m).sub (u.pull continuous_fst)
  have p := (spatial ((c.continuous_fderiv (by simp)).comp continuous_snd)).pair a
  have j := p.through (show Continuous (fun z : (Y →L[ℝ] ℝ) × Y => z.1 z.2) by fun_prop)
  exact (j.mul b).marginal (s.fderiv ℝ).isCompact fun t _ x y h => by
    simp [Function.comp_apply,image_eq_zero_of_notMem_tsupport h]

variable {K : Set Y}

theorem restricted (h : Confined T F) (k : IsCompact K) {t : ℝ} (u : t ∈ Icc 0 T) :
    IntegrableOn (F t) K := by
  obtain ⟨M,_,d⟩ := h.bound k
  exact IntegrableOn.of_bound k.measure_lt_top
    h.meas.of_uncurry_left.aestronglyMeasurable M
    ((ae_restrict_mem k.measurableSet).mono (d t u))

theorem time_integral (h : Confined T F) (k : IsCompact K) :
    IntegrableOn (fun t => ∫ x in K, F t x) (Ioc 0 T) := by
  obtain ⟨B,_,d⟩ := h.bound k
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  have i : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict K)) := by
    refine Integrable.of_bound h.meas.aestronglyMeasurable B ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)] with z a b
    exact d _ (Ioc_subset_Icc_self a) _ b
  exact i.integral_prod_left

end Confined

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
