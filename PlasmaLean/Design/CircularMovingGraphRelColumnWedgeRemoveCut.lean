/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialSlope

/-! # Radial punctures in the physical three-dimensional momentum variable -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {b C : ℝ} {p : Space}

def χ (b : ℝ) (p : Space) := 1 - Radial.scaled b ‖p‖

theorem range (b : ℝ) (p : Space) : χ b p ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Radial.range_scaled _ _).2,sub_le_self _ (Radial.range_scaled _ _).1⟩

theorem norm_le (b : ℝ) (p : Space) : ‖χ b p‖ ≤ 1 :=
  (Real.norm_of_nonneg (range b p).1).le.trans (range b p).2

theorem vanish (l : 0 < b) (u : ‖p‖ ≤ b) : χ b p = 0 := by
  rw [χ,Radial.one l (by rwa [abs_norm]),sub_self]

theorem identity (l : 0 < b) (u : 2*b ≤ ‖p‖) : χ b p = 1 := by
  rw [χ,Radial.zero l (by rwa [abs_norm]),sub_zero]

theorem smooth (l : 0 < b) : ContDiff ℝ ∞ (χ b) :=
  by
    let i := fun y : Space => ((0:ℝ),y)
    change ContDiff ℝ ∞ (fun x => (1:ℝ) - (Radial.rad b ∘ i) x)
    exact contDiff_const.sub ((Radial.rad_smooth l).comp
      (show ContDiff ℝ ∞ i by unfold i; fun_prop))

theorem pointwise (d : p ≠ 0) : Tendsto (fun b => χ b p) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos (norm_pos_iff.mpr d)))] with b l u
  exact (identity l (by change b < ‖p‖/2 at u; linarith)).symm

theorem slope (j : 0 ≤ C) (d : ∀ s : ℝ, 0 < s → ∀ r, |deriv (Radial.scaled s) r| ≤ C/s)
    (l : 0 < b) (p : Space) : ‖fderiv ℝ (χ b) p‖ ≤ C/b := by
  let i := fun x : Space => ((0:ℝ),x)
  have k := ((Radial.rad_smooth l).differentiable (by simp) (i p)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right (0:ℝ) p)
  change ‖fderiv ℝ (fun x => 1 - (Radial.rad b ∘ i) x) p‖ ≤ C/b
  rw [fderiv_const_sub,norm_neg,k.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg j l.le)
  intro v
  change ‖fderiv ℝ (Radial.rad b) (i p) (0,v)‖ ≤ C/b * ‖v‖
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs]
    using Radial.radial_slope l j (d _ l) (i p) (0,v)

theorem slope_off (l : 0 < b) (u : 2*b < ‖p‖) : fderiv ℝ (χ b) p = 0 := by
  have h : χ b =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds u)] with y j
    exact identity l (le_of_lt j)
  rw [h.fderiv_eq]
  simp

theorem rotated (b t : ℝ) (k : Turn) (p : Space) :
    χ b (Bath.turn t k p) = χ b p := by
  unfold χ
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq t k p)]

/-- Exact commutation holds at every jump scale, with arbitrary angular rate. -/
theorem jump (b : ℝ) (f : Space → ℝ) (p : Space) (ν δ : ℝ) :
    AngleTest.operator (fun x => χ b x * f x) p ν δ =
      χ b p * AngleTest.operator f p ν δ := by
  unfold AngleTest.operator
  simp_rw [rotated,← Finset.mul_sum]
  ring

/-- Commutation with the spherical Laplacian requires no regularity of f. -/
theorem lap (b : ℝ) (f : Space → ℝ) (p : Space) :
    AngleTest.lap (fun x => χ b x * f x) p = χ b p * AngleTest.lap f p := by
  have e (i : Fin 3) : AngleTest.curve (fun x => χ b x * f x) i p =
      fun t => χ b p * AngleTest.curve f i p t := by
    funext t
    simp only [AngleTest.curve,Function.comp_apply,AngleTest.orbit,rotated]
  simp only [AngleTest.lap,e,deriv_const_mul_field',Finset.mul_sum]

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
