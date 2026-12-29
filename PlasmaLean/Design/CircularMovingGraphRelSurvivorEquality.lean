/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorEnvelope

/-! # Equality requires a constant conditional reactivity on all survivors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

include d

theorem constant_of_zero (h : t ∈ Icc 0 S) (e : variance μ ν k u v t = 0) :
    ∀ᵐ x ∂μ, marginal ν k v t x = mean μ ν k u v t * mass μ u t := by
  have f := (integral_eq_zero_iff_of_nonneg (residual_nonneg d h)
    (variance_formula d h).1).mp e
  filter_upwards [f] with x i
  have a : 0 < u t x := lt_of_lt_of_le (by norm_num) (d.fraction h x).1
  have j := (mul_eq_zero.mp (show residual μ ν k u v t x = 0 from i)).resolve_left
    (div_pos a (mass_pos d h)).ne'
  exact (div_eq_iff (mass_pos d h).ne').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp j))

theorem conditional_continuous [TopologicalSpace X] [FirstCountableTopology X]
    (h : t ∈ Icc 0 S) (c : ∀ y, Continuous (fun x => k (x,y))) :
    Continuous (marginal ν k v t) := by
  apply continuous_of_dominated (F:=fun x y => k (x,y) * v t y) _
    _ (integrable_const (16.9:ℝ)) (ae_of_all _ fun y => (c y).mul continuous_const)
  · exact fun x => (((d.kernel.comp
      (show Measurable (fun y => (x,y)) from measurable_const.prodMk measurable_id)).mul
      (d.dv t h).1)).aestronglyMeasurable
  intro x
  filter_upwards with y
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (d.flip.survivor_norm h y)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (d.range _).1]
  exact (d.range _).2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
