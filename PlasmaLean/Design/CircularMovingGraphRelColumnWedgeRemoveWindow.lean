/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveLift

/-! # Joint momentum gradient estimate for the physical wedge probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T C R : ℝ} {K : Set Space}

private theorem integrate_fibers {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]
    {f : X × Y → ℝ} (m : Measurable f)
    (h : ∀ x, Integrable (fun y => f (x,y)) ν ∧ (∫ y, ‖f (x,y)‖ ∂ν) ≤ C) :
    Integrable f (μ.prod ν) ∧ (∫ z, ‖f z‖ ∂μ.prod ν) ≤ μ.real univ * C := by
  have i := (integrable_const (μ := μ) C).mono'
    (m.norm.aestronglyMeasurable.integral_prod_right' (ν := ν))
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (h x).2)
  have j := (integrable_prod_iff m.aestronglyMeasurable).2
    ⟨ae_of_all _ fun x => (h x).1,i⟩
  refine ⟨j,?_⟩
  rw [integral_prod _ j.norm]
  exact (integral_mono i (integrable_const C) fun x => (h x).2).trans_eq
    (by rw [integral_const,smul_eq_mul])

theorem integrate_region {f : Domain → ℝ} (m : Measurable f) (k : IsCompact K)
    (h : ∀ t x, Integrable (fun y => f (t,x,y)) ∧ (∫ y, ‖f (t,x,y)‖) ≤ C) :
    Integrable f (region T K) ∧ (∫ z, ‖f z‖ ∂region T K) ≤
      volume.real (Ioc 0 T) * (volume.real K * C) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 k.measure_ne_top
  have v (t : ℝ) := integrate_fibers (μ := volume.restrict K)
    (m.comp (measurable_const.prodMk measurable_id)) (h t)
  simpa only [region,Measure.real,Measure.restrict_apply_univ] using
    integrate_fibers (μ := volume.restrict (Ioc 0 T)) m v

def window (R : ℝ) (f : Domain → ℝ) (z : Domain) :=
  (ball (0:Space) R).indicator (sliceP f z) z.2.2

theorem window_measurable {f : Domain → ℝ} (m : Measurable f) (R : ℝ) :
    Measurable (window R f) := by
  have j : window R f = (proj ⁻¹' ball (0:Space) R).indicator f := by
    funext z
    by_cases a : z.2.2 ∈ ball (0:Space) R
    · exact (indicator_of_mem a (sliceP f z)).trans
        (indicator_of_mem (show z ∈ proj ⁻¹' ball (0:Space) R from a) f).symm
    · exact (indicator_of_notMem a (sliceP f z)).trans
        (indicator_of_notMem (show z ∉ proj ⁻¹' ball (0:Space) R from a) f).symm
  rw [j]
  exact m.indicator (measurableSet_ball.preimage proj.continuous.measurable)

theorem integrate_window {f : Domain → ℝ} (m : Measurable f) (k : IsCompact K)
    (h : ∀ t x, IntegrableOn (fun y => f (t,x,y)) (ball 0 R) ∧
      (∫ y in ball (0:Space) R, ‖f (t,x,y)‖) ≤ C) :
    Integrable (window R f) (region T K) ∧ (∫ z, ‖window R f z‖ ∂region T K) ≤
      volume.real (Ioc 0 T) * (volume.real K * C) := by
  refine integrate_region (window_measurable m R) k fun t x => ?_
  have e : (fun y => window R f (t,x,y)) =
      (ball (0:Space) R).indicator (fun y => f (t,x,y)) := by
    funext y
    unfold window sliceP
    rfl
  refine ⟨e.symm ▸ (integrable_indicator_iff measurableSet_ball).2 (h t x).1,?_⟩
  simp_rw [show ∀ y, window R f (t,x,y) =
    (ball (0:Space) R).indicator (fun y => f (t,x,y)) y from congrFun e]
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_ball]
  exact (h t x).2

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
