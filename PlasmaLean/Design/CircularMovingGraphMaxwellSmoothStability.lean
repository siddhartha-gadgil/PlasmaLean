/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothRestrict
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Quantitative local continuity of the driven Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



variable {T t R : ℝ} {a : Space} {u v : State} {g j : ℝ → State}

theorem forced_difference (i : IntervalIntegrable g volume 0 t)
    (b : IntervalIntegrable j volume 0 t) :
    forced u g t - forced v j t = forced (u-v) (fun s => g s - j s) t := by
  unfold forced interaction
  rw [← map_sub]
  congr 1
  simp only [map_sub]
  rw [intervalIntegral.integral_sub (back_int i) (back_int b)]
  abel

theorem local_stability (a : Space) (R : ℝ) (ht : t ∈ Icc 0 T)
    (i : IntervalIntegrable g volume 0 T) (b : IntervalIntegrable j volume 0 T) :
    ‖localization a R (forced u g t - forced v j t)‖ ≤
      ‖localization a (R+T) (u-v)‖ +
      ∫ s in (0:ℝ)..T, ‖localization a (R+T) (g s - j s)‖ := by
  have y : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have l := i.mono_set y
  have m := b.mono_set y
  have d : IntervalIntegrable (fun s => ‖localization a (R+T) (g s - j s)‖) volume 0 T :=
    intervalIntegrable_iff.mpr
      ((localization a (R+T)).integrable_comp (intervalIntegrable_iff.mp (i.sub b))).norm
  rw [forced_difference l m]
  refine (WaveZone.smaller a (by linarith [ht.2] : R ≤ R+T-t) _).trans ?_
  refine (forced_cone a (R+T) (u-v) ht.1 (l.sub m) (d.mono_set y) ?_).trans ?_

  · exact ae_of_all _ (fun _ h => WaveZone.smaller a (sub_le_self _ h.1.le) _)
  refine add_le_add le_rfl ?_
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le (ht.1.trans ht.2)]
  exact integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
    (ae_of_all _ fun _ => norm_nonneg _) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (ht.1.trans ht.2)).mp d)

/-- Homogeneous and forced parts converge together. On the right, only the
data on the backward enlargement of the observation ball are used. -/
theorem local_history_limit {ι : Type*} {l : Filter ι}
    {U : ι → State} {G : ι → ℝ → State}
    (c : ∀ n, IntervalIntegrable (G n) volume 0 T) (b : IntervalIntegrable j volume 0 T)
    (hv : Tendsto (fun n => localization a (R+T) (U n)) l (𝓝 (localization a (R+T) v)))
    (hf : Tendsto (fun n => ∫ s in (0:ℝ)..T,
      ‖localization a (R+T) (G n s - j s)‖) l (𝓝 0)) :
    TendstoUniformlyOn (fun n t => localization a R (forced (U n) (G n) t))
      (fun t => localization a R (forced v j t)) l (Icc 0 T) := by
  have d := (hv.dist (tendsto_const_nhds (x:=localization a (R+T) v))).add hf
  rw [dist_self,zero_add] at d
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε pe
  filter_upwards [d.eventually (gt_mem_nhds pe)] with n e t ht
  rw [dist_comm, dist_eq_norm, ← map_sub]
  refine (local_stability a R ht (c n) b).trans_lt ?_
  simpa only [dist_eq_norm,map_sub,Set.mem_Iio] using e

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
