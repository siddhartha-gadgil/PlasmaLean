/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceGauss

/-! # Weak identification of a zero-width Gaussian trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {g F : ℝ → ℝ}

theorem blur_joint (j : Integrable F) (k : Integrable g) (pb : 0 < b) :
    Integrable (fun y : ℝ × ℝ => g y.1 * F y.2 * bell (b^2) (y.2 - y.1))
      (volume.prod volume) := by
  have l : Continuous (fun y : ℝ × ℝ => bell (b^2) (y.2-y.1)) := by unfold bell; fun_prop
  refine (k.mul_prod j).mul_bdd (c:=b⁻¹) l.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => bell_bound pb _ _

theorem blur_pair (j : Integrable F) (k : Integrable g) (pb : 0 < b) :
    (∫ z, g z * blur F b z) = ∫ x, averageTest g b x * F x := by
  have m := blur_joint j k pb
  have e := (integral_prod _ m).symm.trans (integral_prod_symm _ m)
  simp only at e
  calc
    _ = ∫ z, ∫ x, g z * F x * bell (b^2) (x-z) := by
      simp only [blur,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = _ := e.trans (by
      apply integral_congr_ae
      filter_upwards with x
      rw [←average_eq g pb x,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      ring)

theorem blur_meas (j : Integrable F) (k : Integrable g) (pb : 0 < b) :
    Integrable (fun z => g z * blur F b z) := by
  apply (blur_joint j k pb).integral_prod_left.congr
  filter_upwards with z
  rw [blur,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem average_meas (j : Integrable F) (k : Integrable g) (pb : 0 < b) :
    Integrable (fun x => averageTest g b x * F x) := by
  apply (blur_joint j k pb).integral_prod_right.congr
  filter_upwards with x
  rw [←average_eq g pb x,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem blur_weak (j : Integrable F) (c : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun b => ∫ z, g z * blur F b z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, g x * (normalization * F x))) := by
  have int := c.integrable_of_hasCompactSupport (μ:=volume) k
  obtain ⟨K,r⟩ := k.exists_bound_of_continuous c
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  have l : Tendsto (fun b => ∫ x, averageTest g b x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, g x * (normalization * F x))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => normalization*K * ‖F x‖) _ _ (j.norm.const_mul _)
    · filter_upwards with x
      have s := (average_limit c r x).mul_const (F x)
      simpa only [mul_assoc,mul_left_comm normalization] using s
    · exact pos.mono (fun _ pb => (average_meas j int pb).aestronglyMeasurable)
    filter_upwards with b
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (average_bound r b x) (norm_nonneg _)
  exact l.congr' (pos.mono fun _ pb => (blur_pair j int pb).symm)


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
