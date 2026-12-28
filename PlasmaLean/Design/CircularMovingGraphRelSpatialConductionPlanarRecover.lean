/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarAngular

/-! # Angular measurability of the canonical current trace -/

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

def readAt (f : ℝ → ℝ) (t δ : ℝ) :=
  δ⁻¹ * (∫ u in Ioc t (min (t+δ) 10), f u)

/-- Reconstruct the current at an interior time from the raw current
section. No particular representative is prescribed as input. -/
def recovered (f : ℝ → ℝ) (t : ℝ) :=
  limUnder (𝓝[>] 0) (readAt f t)

theorem read_limit {f g : ℝ → ℝ} {t : ℝ}
    (c : ContinuousOn g (Icc 0 10)) (same : f =ᵐ[volume.restrict (Ioc 0 10)] g)
    (p : t ∈ Ioo 0 10) :
    Tendsto (readAt f t) (𝓝[>] 0) (𝓝 (g t)) := by
  have d := c.continuousAt (Icc_mem_nhds p.1 p.2)
  have m : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ⟨Icc 0 10,Icc_mem_nhds p.1 p.2,c.aestronglyMeasurable measurableSet_Icc⟩
  have k := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable g volume t t by simp) m d
  apply k.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr p.2))] with δ hp hd
  change 0 < δ at hp
  change δ < 10-t at hd
  have le : t+δ ≤ 10 := by linarith
  rw [readAt,min_eq_left le,smul_eq_mul,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hp.le)]
  exact congrArg (δ⁻¹ * ·) (integral_congr_ae
    (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc p.1.le le)) same)).symm

theorem recovered_meas {F : ℝ → ℝ → ℝ} (m : measurableCut F) {t : ℝ}
    (p : t ∈ Ioo 0 10)
    (regular : ∀ s ∈ Icc 0 (2*π), ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 10) ∧
      F s =ᵐ[volume.restrict (Ioc 0 10)] g) :
    AEStronglyMeasurable (fun s => recovered (F s) t) angles := by
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ))
    (f:=fun δ s => readAt (F s) t δ)
  · intro δ
    exact (m.interval p.1.le (min_le_right (t+δ) _)).const_mul _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨g,c,a⟩ := regular s (Ioc_subset_Icc_self hs)
  have v := read_limit c a p
  rw [recovered,v.limUnder_eq]
  exact v

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
