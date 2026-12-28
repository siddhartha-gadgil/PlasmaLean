/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformHigh
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffPolar

/-! # A radial expression for the unweighted lateral mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {t B : ℝ} {F : Space × ℝ → ℝ}

theorem polar (x : Space) (ht : 0 ≤ t)
    (i : IntegrableOn (fun y => F (y,t-‖y-x‖)) (ball x t)) :
    (∫ w : Ray, ∫ s in (0:ℝ)..t, (t-s)^2 * F (x+(t-s) • (w:Space),s) ∂volume ∂sphereLaw)
      = Lateral.discrepancy F (x,t) := by
  let G := (ball x t).indicator (fun y : Space => F (y,t-‖y-x‖))
  have m : Integrable G := (integrable_indicator_iff measurableSet_ball).mpr i
  have j := (measurePreserving_add_left volume x).integrable_comp_of_integrable m
  change _ = ∫ y in ball x t, F (y,t-‖y-x‖)
  rw [← integral_indicator measurableSet_ball,← integral_add_left_eq_self G x,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi (fun y => G (x+y)) j]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let f := fun r : ℝ => r^2 * F (x+r • (w:Space),t-r)
  have z := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) f t
  rw [sub_self,sub_zero] at z
  simp only [f,sub_sub_cancel] at z
  simp only
  rw [z,intervalIntegral.integral_of_le ht,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have e : Ioo 0 t = Ioi (0:ℝ) ∩ Iio t := rfl
  rw [e,← setIntegral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have p : 0 < r := hr
  have h : ‖x+r • (w:Space)-x‖ = r := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg p.le]
    simp
  have d : x+r • (w:Space) ∈ ball x t ↔ r < t := by rw [mem_ball,dist_eq_norm,h]
  simp only [G,indicator,mem_Iio,d,h,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  split <;> simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Tail
