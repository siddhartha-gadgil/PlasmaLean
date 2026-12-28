/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpObservation

/-! # Coarea for signed currents dominated by the entire slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

theorem aperture_meas (z b : ℝ) : MeasurableSet (aperture z b) := measurableSet_Ioo

theorem aperture_width (z : ℝ) (pb : 0 < b) : volume.real (aperture z b) = 2*SI.light*b := by
  have l := light_pos
  rw [aperture,Real.volume_real_Ioo,max_eq_left (by linarith [mul_pos l pb])]
  ring

theorem sliced_norm {F : Space → ℝ} (i : Integrable F) (J : Set ℝ) (m : MeasurableSet J) :
    (∫ y in J, ‖plane F y‖) ≤ ∫ x, J.indicator (fun _ => (1:ℝ)) (x 1) * ‖F x‖ := by
  let g := J.indicator (fun _ => (1:ℝ))
  have s : Measurable g := measurable_const.indicator m
  have b (z) : ‖g z‖ ≤ 1 := by
    by_cases h : z ∈ J <;> simp [g,h]
  have j := plane_int i.norm
  have d : (fun y => g y * plane (fun z => ‖F z‖) y) = J.indicator (plane (fun z => ‖F z‖)) := by
    funext y
    by_cases h : y ∈ J <;> simp [g,h]
  rw [plane_weight i.norm s b,d,integral_indicator m]
  exact integral_mono (plane_int i).norm.restrict j.restrict (fun _ => norm_integral_le_integral_norm _)

theorem in_model {x : Space} (m : (SI.light • x) 1 ∈ aperture z b) :
    x ∈ bandBox z b := by
  have g := light_pos
  rw [aperture,PiLp.smul_apply,smul_eq_mul,mem_Ioo,←mul_sub,←mul_add] at m
  have p := (mul_lt_mul_iff_right₀ g).mp m.1
  have q := (mul_lt_mul_iff_right₀ g).mp m.2
  change |x 1-z| ≤ b
  rw [abs_le]
  constructor <;> linarith

theorem slab_si (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc 0 10) (z b : ℝ) :
    (∫ y in aperture z b, ‖amperes r t y‖) ≤
      SI.light^3 * ∫ x in bandBox z b, observation r t x := by
  let g (x : Space) := (aperture z b).indicator (fun _ => (1:ℝ)) (x 1) * ‖flow r t x‖
  have l := light_pos
  have sc : (∫ x, g (SI.light • x)) = (SI.light^3)⁻¹ * ∫ x, g x := by
    rw [Measure.integral_comp_smul_of_nonneg volume g SI.light (hR:=l.le)]
    simp [Space]
  refine (sliced_norm (flow_slice r he pl ht).1 _ (aperture_meas z b)).trans ?_
  apply (inv_mul_le_iff₀ (pow_pos l 3)).mp
  rw [←sc,←integral_indicator (bandBox_meas z b)]
  refine integral_mono_of_nonneg ?_ ((obs_int he t).indicator (bandBox_meas z b)) ?_
  · exact ae_of_all _ (fun _ => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (norm_nonneg _))
  filter_upwards with x
  by_cases h : (SI.light • x) 1 ∈ aperture z b
  · unfold g
    rw [indicator_of_mem h,one_mul,indicator_of_mem (in_model h),flow,observation]
    split
    · exact (Real.norm_eq_abs _).le
    rw [norm_zero]
    exact abs_nonneg _
  unfold g
  rw [indicator_of_notMem h,zero_mul]
  exact indicator_nonneg (fun _ _ => abs_nonneg _) _

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
