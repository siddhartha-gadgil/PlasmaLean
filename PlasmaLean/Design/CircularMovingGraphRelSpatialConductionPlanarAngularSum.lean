/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarReadingJoint

/-! # Integrating time-dependent physical readings over a meridian -/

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

def angularSum (F : ℝ → ℝ → ℝ) (t : ℝ) := ∫ s, F s t ∂angles

private theorem bounded_integrable {A : ℝ} {F : ℝ → ℝ → ℝ}
    (f : Measurable (Function.uncurry F))
    (b : ∀ s ∈ Icc 0 (2*π), ∀ t ∈ Icc 0 T, |F s t| ≤ A) :
    Integrable (Function.uncurry F) (angles.prod (volume.restrict (Ioc 0 T))) := by
  refine Integrable.of_bound f.aestronglyMeasurable A ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with y hs ht
  exact (Real.norm_eq_abs _).trans_le (b _ (Ioc_subset_Icc_self hs) _ (Ioc_subset_Icc_self ht))

private theorem sum_error {F G : ℝ → ℝ → ℝ}
    (f : Integrable (Function.uncurry F) (angles.prod (volume.restrict (Ioc 0 T))))
    (g : Integrable (Function.uncurry G) (angles.prod (volume.restrict (Ioc 0 T)))) :
    (∫ t in Ioc 0 T, |angularSum F t - angularSum G t|) ≤
    ∫ s, (∫ t in Ioc 0 T, |F s t - G s t|) ∂angles := by
  have i : Integrable (Function.uncurry (fun s t => |F s t - G s t|))
      (angles.prod (volume.restrict (Ioc 0 T))) := (f.sub g).abs
  rw [integral_integral_swap i]
  apply integral_mono_ae (f.integral_prod_right.sub g.integral_prod_right).abs
    i.integral_prod_right
  filter_upwards [f.prod_left_ae,g.prod_left_ae] with t a b
  simp only [Function.uncurry,Pi.sub_apply] at a b ⊢
  rw [← integral_sub a b,← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := angles) (fun s => F s t - G s t))

variable {F : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {A B : ℝ → ℝ}
    {J K : ℝ}

/-- Bounds on a family before and after the angular limit. Neither a
pointwise-in-time limit of the physical currents nor measurable selection
of the columns is assumed. -/
structure AngularFamily (T J K : ℝ) (A B : ℝ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  time : 0 < T
  nonneg : 0 ≤ K
  read : ∀ s, Reading T (A s) (B s) (fun n => F n s) (G s)
  meas : ∀ n, Measurable (Function.uncurry (F n))
  first : ∀ n, ∀ s ∈ Icc 0 (2*π), ∀ t ∈ Icc 0 T, |F n s t| ≤ J
  last : ∀ s ∈ Icc 0 (2*π), A s ≤ K

namespace AngularFamily

variable (f : AngularFamily T J K A B F G)
include f

theorem clamped_bound (s : ℝ) (hs : s ∈ Icc 0 (2*π)) (t : ℝ) :
    |clamped T (G s) t| ≤ K*T^2 := by
  have p := f.time
  have h : max 0 (min t T) ∈ Icc 0 T := ⟨le_max_left ..,max_le p.le (min_le_right ..)⟩
  exact ((f.read s).bound _ h).trans (mul_le_mul (f.last s hs)
    (pow_le_pow_left₀ h.1 h.2 _) (sq_nonneg _) f.nonneg)

theorem summed_integrable (n : ℕ) : IntegrableOn (angularSum (F n)) (Ioc 0 T) :=
  (bounded_integrable (f.meas n) (f.first n)).integral_prod_right

theorem convergence :
    Tendsto (fun n => ∫ t in Ioc 0 T,
      |angularSum (F n) t - angularSum (fun s => clamped T (G s)) t|) atTop (𝓝 0) := by
  let Y := fun s => clamped T (G s)
  have g := bounded_integrable (reading_joint f.read f.meas f.time) (T := T)
    (fun s h t _ => f.clamped_bound s h t)
  have j (n) := bounded_integrable (f.meas n) (f.first n)
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _)
    (fun n => sum_error (j n) g) ?_
  have z : (∫ _ : ℝ, (0:ℝ) ∂angles) = 0 := integral_zero _ _
  conv_rhs => rw [← z]
  refine tendsto_integral_filter_of_norm_le_const
    (μ := angles) (l := atTop) (F := fun n s => ∫ t in Ioc 0 T, |F n s t - Y s t|)
    (f := fun _ => (0:ℝ)) ?_ ?_ ?_
  · exact .of_forall fun n => ((j n).sub g).abs.integral_prod_left.aestronglyMeasurable
  · refine ⟨(J+K*T^2) * (volume.restrict (Ioc 0 T)).real univ,.of_forall fun n => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add
      (f.first n s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht))
      (f.clamped_bound s (Ioc_subset_Icc_self hs) t))
  · refine .of_forall fun s => (f.read s).limit.congr' (.of_forall fun n => ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold Y
    rw [clamped_eq _ (Ioc_subset_Icc_self ht)]

end AngularFamily

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
