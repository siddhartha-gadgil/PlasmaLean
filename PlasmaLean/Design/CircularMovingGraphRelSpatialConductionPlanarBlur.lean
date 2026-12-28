/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarFanSupport

/-! # Unit mass spatial averaging at a fixed physical scale -/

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


def ballWindow : ContDiffBump (0:Space) := ⟨1/2,1,by norm_num,by norm_num⟩

def weights := ballWindow.normed volume

theorem weights_nonneg (x : Space) : 0 ≤ weights x := ballWindow.nonneg_normed x

theorem weights_integrable : Integrable weights := ballWindow.integrable_normed

theorem weights_mass : ∫ x, weights x = 1 := ballWindow.integral_normed

theorem weights_cont : Continuous weights :=
  (ballWindow.contDiff_normed (n:=1)).continuous

theorem weights_inside {x : Space} (hx : weights x ≠ 0) : ‖x‖ ≤ 1 := by
  have h : x ∈ Function.support (ballWindow.normed volume) := hx
  rw [ballWindow.support_normed_eq,mem_ball_zero_iff] at h
  exact h.le

theorem weights_bound : ∃ A ≥ 0, ∀ x, weights x ≤ A := by
  obtain ⟨C,bd⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn
    weights_cont.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases h : weights x = 0
  · rw [h]
    exact le_max_right _ _
  exact (le_abs_self _).trans ((bd x (mem_closedBall_zero_iff.mpr
    (weights_inside h))).trans (le_max_left _ _))

/-- A normalized ambient convolution. The spatial averaging scale is
fixed as the device is enlarged. -/
def blur (F : Space → Space) (p : Space) := ∫ y, weights y • F (y+p)

theorem blur_meas {ι : Type*} [MeasurableSpace ι] {F : ι → Space → Space}
    (a : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun i => blur (F i)) := by
  let f (z : ι × Space) (y : Space) := weights y • F z.1 (y+z.2)
  have m : Measurable (Function.uncurry f) :=
    (weights_cont.measurable.comp measurable_snd).smul (a.comp
      (show Measurable (fun z : (ι × Space) × Space => (z.1.1,z.2+z.1.2)) by fun_prop))
  exact m.stronglyMeasurable.integral_prod_right.measurable

variable {F : Space → Space} {u n p : Space}

theorem blur_bound (h : ∀ x, ‖F x‖ ≤ C) (p : Space) : ‖blur F p‖ ≤ C := by
  have m : (∫ y, weights y * C) = C := by rw [integral_mul_const,weights_mass,one_mul]
  refine (norm_integral_le_of_norm_le (weights_integrable.mul_const C) ?_).trans_eq m
  filter_upwards with y
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weights_nonneg y)]
  exact mul_le_mul_of_nonneg_left (h _) (weights_nonneg y)

theorem blur_scalar (m : Measurable F) (h : ∀ x, ‖F x‖ ≤ C) (p u : Space) :
    ⟪blur F p,u⟫ = ∫ y, weights y * ⟪F (y+p),u⟫ := by
  have fin : Integrable (fun y => weights y • F (y+p)) :=
    weights_integrable.smul_bdd C
      (m.comp (show Measurable (fun y : Space => y+p) by fun_prop)).aestronglyMeasurable
      (.of_forall fun _ => h _)
  rw [real_inner_comm,blur,← integral_inner fin]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [real_inner_smul_right,real_inner_comm])

/-- One scalar observation of the averaged three-dimensional field
integrated on the closed segment of normal radius R. -/
def columnTest (R : ℝ) (F : Space → Space) (p u n : Space) :=
  ∫ r in Icc (-R) R, ⟪blur F (p + r • n),u⟫

theorem columnTest_bound (h : ∀ x, ‖F x‖ ≤ C) (R : ℝ) (p u n : Space) :
    ‖columnTest R F p u n‖ ≤ (C * ‖u‖) * volume.real (Icc (-R) R) := by
  have a := (norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (-R) R))
    (f := fun r => ⟪blur F (p + r • n),u⟫)
    (show ∀ᵐ r ∂volume.restrict (Icc (-R) R), ‖⟪blur F (p + r • n),u⟫‖ ≤ C * ‖u‖ from
      .of_forall fun r => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (blur_bound h _) (norm_nonneg _))))
  rwa [Measure.real,Measure.restrict_apply_univ] at a

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
