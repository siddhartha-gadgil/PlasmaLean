/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteKirchhoff
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGauss

/-! # Smooth launch estimate at a fixed aperture -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval


open MaxwellGroup.Kirchhoff Stress Real
namespace FixedWave

variable {τ β C₀ w Λ T : ℝ} {v : Device τ β}

open Mollifier

theorem step_bound (bd : LaunchCap.Bounds v.v v.H C₀) (x : Space) :
    ‖selfField v x‖ ≤ C₀ := by
  have h : ‖magnetic (selfField v x)‖ ≤ C₀ := bd.step x
  have e : ‖magnetic (selfField v x)‖^2 = ‖selfField v x‖^2 := by
    simp [MaxwellGroup.magnetic,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp e] at h

theorem amplitude (bd : LaunchCap.Bounds v.v v.H C₀) (pw : 0 < w) (pl : 0 < Λ) (x : Space) :
    ‖Traces.physical v w Λ x‖ ≤ C₀ := by
  let k := Mollifier.kernel pw
  rw [physical_convolution v pl,smoothField]
  have i := ((integrable_comp_sub_left (fun z => ‖k.f z‖) x).mpr (CapLocal.kernel_int k)).mul_const C₀
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (step_bound bd _) (norm_nonneg _)
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖k.f z‖),
    (show (∫ y, ‖k.f y‖) = 1 from (unit_kernel pw).l1),one_mul]

/-- Only the physical smoothing width enters the derivative bound. -/
theorem slope (bd : LaunchCap.Bounds v.v v.H C₀) (pw : 0 < w) (pl : 0 < Λ) (x : Space) :
    ‖fderiv ℝ (Traces.physical v w Λ) x‖ ≤
      (∫ z, ‖fderiv ℝ (Mollifier.kernel pw).f z‖) * C₀ := by
  let k := Mollifier.kernel pw
  let H := selfField v ∘ Dilation.back Λ
  have h : LocallyIntegrable H volume := (stepped_mem v pl).locallyIntegrable (by norm_num)
  have a := k.compact.hasFDerivAt_convolution_right RelBackground.multiply h
    (k.smooth.of_le (by simp)) x
  have eq : Traces.physical v w Λ = convolution H k.f RelBackground.multiply volume :=
    funext (physical_convolution v pl)
  rw [eq,a.fderiv,convolution]
  have i : Integrable (fun y => ‖fderiv ℝ k.f (x-y)‖ * C₀) volume :=
    ((integrable_comp_sub_left (fun z => ‖fderiv ℝ k.f z‖) x).mpr
    ((k.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      (k.compact.fderiv ℝ)).norm).mul_const C₀
  refine (norm_integral_le_of_norm_le i ?_).trans ?_
  · filter_upwards with y
    change ‖(fderiv ℝ k.f (x-y)).smulRight (H y)‖ ≤ ‖fderiv ℝ k.f (x-y)‖ * C₀
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (step_bound bd _) (norm_nonneg _)
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖fderiv ℝ k.f z‖)]

/-- A finite cost at every positive width, independent of spatial dilation. -/
def price (C₀ T : ℝ) {w : ℝ} (pw : 0 < w) : ℝ :=
  C₀ + T * (1 + ‖curlCLM‖) * ((∫ z, ‖fderiv ℝ (Mollifier.kernel pw).f z‖) * C₀)

end FixedWave

/-- The smoothing is already sufficient to control the free Maxwell field.
The detection aperture and the geometric dilation are unrestricted. -/
theorem fixed_free {τ β C₀ w Λ T : ℝ} {v : Device τ β}
    (bd : LaunchCap.Bounds v.v v.H C₀) (pw : 0 < w) (pl : 0 < Λ) (pt : 0 ≤ T) :
    LaunchCap.FreeEstimate (FixedWave.price C₀ T pw) T (field v pw pl) :=
  FixedWave.free_bound ((Mollifier.physical_smooth v pw pl).of_le (by simp))
    (field_ae v pw pl) (field_weak v pw pl)
    (FixedWave.amplitude bd pw pl) (FixedWave.slope bd pw pl) pt

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
