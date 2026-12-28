/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarAngularSum

/-! # The instantaneous limit of an integrated angular observation -/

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

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance

variable {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}
    {J K : ℝ}

namespace AngularFamily
variable (f : AngularFamily T J K A B F G)
include f

theorem slice_meas (t : ℝ) :
    Measurable (fun s => clamped T (G s) t) :=
  (reading_joint f.read f.meas f.time).comp
    (show Measurable (fun s : ℝ => (s,t)) by fun_prop)

theorem continuous :
    Continuous (angularSum fun s => clamped T (G s)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_norm_le_const
    (F := fun t s => clamped T (G s) t) (f := fun s => clamped T (G s) t)
    (μ := angles) (l := 𝓝 t) (.of_forall fun t => (f.slice_meas t).aestronglyMeasurable)
    ⟨K*T^2,.of_forall fun y => ?_⟩ (.of_forall fun s => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact f.clamped_bound s (Ioc_subset_Icc_self hs) y
  exact (clamped_cont f.time.le (f.read s).continuous).continuousAt.tendsto

theorem initial :
    Tendsto (fun t => angularSum (fun s => clamped T (G s)) t / t^2)
      (𝓝[>] 0) (𝓝 (∫ s, B s ∂angles)) := by
  simp only [angularSum,← integral_div]
  refine tendsto_integral_filter_of_norm_le_const
    (F := fun t s => clamped T (G s) t / t^2) (f := B)
    (μ := angles) (l := 𝓝[>] (0:ℝ))
    (.of_forall fun t => ((f.slice_meas t).div_const _).aestronglyMeasurable)
    ⟨K,?_⟩ (.of_forall fun s => ?_)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds f.time)] with t ht le
    have time : t ∈ Icc 0 T := ⟨(show 0 < t from ht).le,(show t < T from le).le⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs,clamped_eq _ time,abs_div,abs_of_nonneg (sq_nonneg t),
      div_le_iff₀ (sq_pos_of_pos (show 0 < t from ht))]
    exact ((f.read s).bound _ time).trans
      (mul_le_mul_of_nonneg_right (f.last s (Ioc_subset_Icc_self hs)) (sq_nonneg _))
  · apply (f.read s).coefficient.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds f.time)] with t ht le
    rw [clamped_eq _ ⟨(show 0 < t from ht).le,(show t < T from le).le⟩]

/-- The integrated current has a continuous temporal limit, and the
opening coefficient is precisely the integral of the individual
coefficients. -/
theorem integrated :
    Reading T (K * angles.real univ) (∫ s, B s ∂angles)
      (fun n => angularSum (F n)) (angularSum fun s => clamped T (G s)) := by
  refine ⟨f.summed_integrable,f.continuous.continuousOn,?_,f.convergence,f.initial⟩
  intro t ht
  rw [← Real.norm_eq_abs,mul_right_comm]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,clamped_eq _ ht]
  exact ((f.read s).bound _ ht).trans
    (mul_le_mul_of_nonneg_right (f.last s (Ioc_subset_Icc_self hs)) (sq_nonneg _))

end AngularFamily

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
