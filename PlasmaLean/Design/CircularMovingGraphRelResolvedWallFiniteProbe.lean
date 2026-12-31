/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteTransfer

/-! # Pointwise probes of weak Kirchhoff averages -/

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

variable {A B : Space → Space} {C D t T : ℝ} {U : MaxwellGroup.State}

/-- A scalar probability probe along a translated test field. -/
theorem average {k : MaxwellGroup.Kernel} {h : ℝ} (m : k.UnitAt h)
    {e : Space} (n : ‖e‖ = 1) (z y : Space) (b : ∀ x, ‖B x‖ ≤ C) :
    ‖∫ x, ⟪B x,k.f (x-z-y) • e⟫‖ ≤ C := by
  have j : Integrable (fun x => k.f (x-(z+y))) volume :=
    (k.smooth.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (k.compact.comp_homeomorph (Homeomorph.subRight (z+y)))
  simp only [sub_sub]
  refine (norm_integral_le_of_norm_le (j.const_mul C) ?_).trans ?_
  · filter_upwards with x
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul,n,mul_one,Real.norm_of_nonneg (m.pos _)]
    exact mul_le_mul_of_nonneg_right (b x) (m.pos _)
  rw [integral_const_mul,integral_sub_right_eq_self, m.mass,mul_one]

theorem gradient_shift (a : ContDiff ℝ 1 A) (z x : Space) :
    fderiv ℝ (fun y => A (y-z)) x = fderiv ℝ A (x-z) :=
  ((a.differentiable one_ne_zero (x-z)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const z)).fderiv

/-- The reciprocal area factor removes the whole solid-angle integral. -/
theorem sphere {f : Ray → ℝ} (h : ∀ θ, ‖f θ‖ ≤ C) :
    ‖(1/(4*π)) * ∫ θ, f θ ∂sphereLaw‖ ≤ C := by
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(4*π))]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const
    (ae_of_all _ h)) (by positivity : 0 ≤ 1/(4*π))).trans ?_
  rw [Prompt.sphere_area]
  exact le_of_eq (by field_simp)

theorem from_unit {v : Space} (p : 0 ≤ C)
    (f : ∀ e : Space, ‖e‖ = 1 → ‖⟪v,e⟫‖ ≤ C) : ‖v‖ ≤ C := by
  by_cases h : v = 0
  · rwa [h,norm_zero]
  have u := f (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜:=ℝ) h)
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h),norm_norm] at u

end FixedWave
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
