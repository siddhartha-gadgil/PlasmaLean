/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorFan

/-! # Linear-in-time bound for the actual planar normal signal -/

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


variable (u : Realization T e M P D Z L d par angle H l r₀)

theorem normal_signal_bound (b : CurrentBox C (normalCurrent u)) {t : ℝ} (ht : 0 ≤ t) :
    ‖normalSignal e L (linePhase u.b u.g) t‖ ≤ C*(2*t) := by
  unfold normalSignal
  apply (norm_setIntegral_le_of_norm_le_const (by finiteness) (C:=C)
    (fun x _ => (PiLp.norm_apply_le _ 2).trans (b.bound (t,x)))).trans
  rw [Real.volume_real_Ioo,sub_neg_eq_add,← two_mul,max_eq_left (by positivity)]

theorem normal_signal_integrable :
    IntegrableOn (normalSignal e L (linePhase u.b u.g)) (Ioc 0 T) := by
  have b := current_box u.solution.bounds.phase e L
  have m : Measurable (fun z : ℝ × ℝ => normalCurrent u z 2) :=
    (PiLp.continuous_apply 2 _ 2).measurable.comp b.meas
  have h : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioo (-z.1) z.1} :=
    (measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have em : Measurable (normalSignal e L (linePhase u.b u.g)) := by
    let f (t x : ℝ) := (Ioo (-t) t).indicator (fun y => normalCurrent u (t,y) 2) x
    have z : Measurable (Function.uncurry f) := m.indicator h
    have i : Measurable (fun t => ∫ x, f t x) := z.stronglyMeasurable.integral_prod_right.measurable
    rw [show normalSignal e L (linePhase u.b u.g) = (fun t => ∫ x, f t x) by
      funext t
      unfold f
      rw [integral_indicator measurableSet_Ioo]
      rfl]
    exact i
  refine Integrable.of_bound em.aestronglyMeasurable (currentCeiling e u.C L * (2*T)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (normal_signal_bound u b ht.1.le).trans
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) b.pos)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
