/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorLeak

/-! # Uniform-in-time primitive control from vanishing integrated excess -/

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


variable {B K : ℝ} {f k : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

namespace LinearEnvelope

theorem uniform (a : LinearEnvelope T B f) (b : ∀ n, IntegrableOn (k n) (Ioc 0 T))
    (small : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |k n t - f n t| < δ) :
    LinearEnvelope T B k := by
  let d (n : ℕ) (t : ℝ) := k n t - f n t
  have i (n) : IntegrableOn (d n) (Ioc 0 T) := (b n).sub (a.finite n)
  have e : LinearEnvelope T 0 d := by
    refine linear_envelope (g := fun _ => 0) i (integrable_const _) (by simp) ?_
    simp only [sub_zero]
    have z : (∫ _ in Ioc 0 T, (0:ℝ)) = 0 := integral_zero _ _
    conv_rhs => rw [← z]
    refine tendsto_integral_filter_of_norm_le_const (F := fun n t => |d n t|)
      (f := fun _ => (0:ℝ)) (μ := volume.restrict (Ioc 0 T))
      (.of_forall fun n => (i n).abs.aestronglyMeasurable) ⟨1,?_⟩ ?_
    · filter_upwards [small 1 one_pos] with n h
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs,abs_abs]
      exact (h _ (Ioc_subset_Icc_self ht)).le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply Metric.tendsto_nhds.mpr
    intro δ h
    filter_upwards [small δ h] with n e
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact e t (Ioc_subset_Icc_self ht)
  simpa only [d,zero_add,sub_add_cancel] using e.add a

theorem primitive (a : LinearEnvelope T B f) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h ∈ Icc (0:ℝ) T, |∫ t in Ioc 0 h, f n t| < B*h^2/2 + δ := by
  filter_upwards [a.excess.eventually_lt_const p] with n b h ht
  have j : IntegrableOn (fun t => B*t) (Ioc (0:ℝ) h) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have e := excess_int (a.finite n) B
  have d := e.mono_set (Ioc_subset_Ioc_right ht.2)
  have u := setIntegral_mono_set e (.of_forall fun _ => excess_nonneg _ _ _)
    (show Ioc (0:ℝ) h ≤ᵐ[volume] Ioc 0 T from .of_forall (Ioc_subset_Ioc_right ht.2))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (j.add d).integrable
    (.of_forall fun t => (Real.norm_eq_abs _).trans_le (excess_covers B t (f n t)))).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add j d,integral_const_mul,← intervalIntegral.integral_of_le ht.1,
    integral_id]
  linarith

end LinearEnvelope

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
