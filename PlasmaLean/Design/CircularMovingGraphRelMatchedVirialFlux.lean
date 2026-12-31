/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialVolume

/-! # A pointwise divergence estimate detecting the cold edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

variable {O : Set Space}

theorem probe_div (p : 0 < r) (h : Bornology.IsBounded O) (x : Space) :
    fieldDiv (probe r O) x = weight (fraction r O x) * fderiv ℝ (fraction r O) x x +
      3 * detect (fraction r O x) := by
  let : IsFiniteMeasure (volume.restrict O) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top⟩
  have f : ContDiff ℝ 1 (fraction r O) := (smooth_mass p).of_le (by simp)
  have g := (detect_deriv (fraction r O x)).comp_hasFDerivAt x
    (f.differentiable one_ne_zero x).hasFDerivAt
  change fieldDiv (fun y => (detect ∘ fraction r O) y • id y) x = _
  rw [fieldDiv_smul g.differentiableAt (differentiableAt_id (x:=x)),QSRank.along,g.fderiv,
    fieldDiv,fderiv_id]
  simp [smul_eq_mul,divOp,coordVec]
  ring

theorem gradient_estimate (p : 0 < r) (h : Bornology.IsBounded O) (x : Space) :
    r * ‖fderiv ℝ (fraction r O) x‖ ≤ 22.5 * fraction r O x + 4.5 := by
  have j := Resolved.WallPhysical.Width.gradient_major h p (by norm_num : (2:ℝ) ≤ 4.5) x
  rw [gradient,LinearIsometryEquiv.norm_map] at j
  linarith only [j,Resolved.WallPhysical.Width.upper_warm]

/-- The cutoff derivative vanishes at volume fractions above one
quarter. Below that threshold use the improved small-fraction slope. -/
theorem flux_bound (p : 0 < r) (h : Bornology.IsBounded O) (x : Space)
    (m : fraction r O x ≤ 1/4) :
    r * |weight (fraction r O x) * fderiv ℝ (fraction r O) x x| ≤
      441 * fraction r O x * ‖x‖ := by
  let s := fraction r O x
  have j : 0 ≤ s := (Mollifier.range p O x).1
  have b : 0 ≤ 1-4*s := by change s ≤ _ at m; linarith only [m]
  have z : 0 ≤ 96*s*(1-4*s) := mul_nonneg (by positivity) b
  have c : 96*s*(1-4*s)*(22.5*s+4.5) ≤ 441*s := by
    have w : 96 * (1-4*s)*(22.5*s+4.5) ≤ 441 := by
      linarith only [sq_nonneg (40*s-1)]
    linarith only [mul_le_mul_of_nonneg_right w j]
  change r * |weight s * _| ≤ 441 * s * ‖x‖
  rw [abs_mul,weight,max_eq_left b,abs_of_nonneg z,← Real.norm_eq_abs]
  calc
    _ ≤ r * (96*s*(1-4*s)*(‖fderiv ℝ (fraction r O) x‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) z) p.le
    _ = 96*s*(1-4*s)*(r * ‖fderiv ℝ (fraction r O) x‖) * ‖x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (gradient_estimate p h x) z).trans c) (norm_nonneg x)

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
