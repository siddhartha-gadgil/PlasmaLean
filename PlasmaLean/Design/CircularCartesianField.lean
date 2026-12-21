/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianTransfer

/-! # Weak conservation and the Cartesian Biot–Savart integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Metric

def currentKernel (x y j : Space) := (‖x-y‖^3)⁻¹ • cross j (x-y)

def volumeField (μ : ℝ) (J : Space → Space) (x : Space) :=
  (μ/(4*π)) • ∫ y, currentKernel x y (J y)

namespace Mount
variable (m : Mount) {ρ : ℝ}

theorem path_cont : Continuous (fun q : DiskPoint × ℝ => m.path q.1 q.2) := by
  unfold path bundlePath ringPath
  fun_prop

theorem current_cont (h : ρ < m.R) (I : ℝ) :
    ContinuousOn (fun q : DiskPoint × ℝ => m.current ρ I q.1 q.2)
      (closedBall 0 ρ ×ˢ Icc 0 (2*π)) := by
  unfold current density
  refine ContinuousOn.smul (f := fun q : DiskPoint × ℝ => I / diskMass m.R ρ / (m.R + q.1 0))
    (g := fun q => (-sin q.2) • m.u + cos q.2 • m.v) ?_ ?_
  · exact continuousOn_const.div (by fun_prop) (fun q hq => (disk_radius_pos h hq.1).ne')
  · fun_prop

theorem current_integrable (h : ρ < m.R) (I : ℝ) : Integrable (m.volumeCurrent ρ I) :=
  (m.transfer h I (fun _ j => j) (fun _ => rfl) (m.current_cont h I)).1

theorem cartesian_weak (h : ρ < m.R) (I : ℝ) {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun x => fderiv ℝ φ x (m.volumeCurrent ρ I x)) ∧
    (∫ x, fderiv ℝ φ x (m.volumeCurrent ρ I x)) = 0 := by
  have c := ((hφ.continuous_fderiv one_ne_zero).comp m.path_cont).continuousOn.clm_apply
    (m.current_cont h I)
  obtain ⟨i,e⟩ := m.transfer h I (fun x j => fderiv ℝ φ x j) (fun _ => map_zero _) c
  exact ⟨i,e.trans (m.winding_weak ρ I hφ)⟩

theorem cartesian_field (h : ρ < m.R) (μ I : ℝ) {x : Space} (hx : x ∉ m.tube ρ) :
    Integrable (fun y => currentKernel x y (m.volumeCurrent ρ I y)) ∧
    volumeField μ (m.volumeCurrent ρ I) x = m.winding μ ρ I x := by
  have ct : ContinuousOn (fun q : DiskPoint × ℝ =>
      currentKernel x (m.path q.1 q.2) (m.current ρ I q.1 q.2))
      (closedBall 0 ρ ×ˢ Icc 0 (2*π)) := by
    have d := (continuous_const (y := x)).sub m.path_cont
    have c := continuous_cross.comp_continuousOn ((m.current_cont h I).prodMk d.continuousOn)
    exact ((Continuous.continuousOn (s := closedBall 0 ρ ×ˢ Icc 0 (2*π)) (d.norm.pow 3)).inv₀ (fun q hq =>
      pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e =>
        hx ((show m.path q.1 q.2 = x from e.symm) ▸ m.inside hq.1 q.2))))).smul c
  obtain ⟨i,e⟩ := m.transfer h I (currentKernel x)
    (fun y => by simp [currentKernel,← crossBilinear_apply]) ct
  refine ⟨i,?_⟩
  rw [volumeField,e,← integral_smul]
  rfl

end Mount

end PlasmaLean.Circular.CoilControl
