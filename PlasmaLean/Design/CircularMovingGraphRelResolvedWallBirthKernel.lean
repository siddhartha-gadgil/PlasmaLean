/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthBarrier
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPressure

/-! # Scale-invariant L¹ bounds on first and second kernel derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Matched
namespace Resolved
namespace WallBirth


open Mollifier
variable {f : Space → ℝ} {K U : Set Space} {M R r : ℝ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescale (r : ℝ) (n : ℕ) (f : Space → E) (x : Space) := r⁻¹^n • f (r⁻¹ • x)

theorem rescale_derivative (r : ℝ) (n : ℕ) {v : Space → E} (h : Differentiable ℝ v) :
    fderiv ℝ (rescale r n v) = rescale r (n+1) (fderiv ℝ v) := by
  funext x
  have a : HasFDerivAt (fun y : Space => r⁻¹ • y)
      (r⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul (r⁻¹)
  have b := ((h _).hasFDerivAt.comp x a).const_smul (r⁻¹^n)
  change fderiv ℝ (r⁻¹^n • (v ∘ fun y : Space => r⁻¹ • y)) x = _
  rw [b.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  simp [rescale,pow_succ,smul_smul]

theorem rescale_norm (p : 0 < r) (n : ℕ) (v : Space → E) :
    (∫ x, ‖rescale r n v x‖) = r⁻¹^n * (r^3*(∫ x, ‖v x‖)) := by
  simp only [rescale,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹^n),
    integral_const_mul,volume.integral_comp_inv_smul (fun x => ‖v x‖),Mollifier.dimension,
    abs_of_pos (pow_pos p 3),smul_eq_mul]

theorem density_rescale (p : 0 < r) : Mollifier.density r = rescale r 3 (Mollifier.density 1) := by
  funext x
  simp only [rescale,Mollifier.density,Mollifier.height,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
    div_one,one_pow,smul_eq_mul]
  rw [inv_mul_eq_div,inv_pow]
  ring

def kernel₁ := ∫ x, ‖fderiv ℝ (Mollifier.density 1) x‖
def kernel₂ := ∫ x, ‖fderiv ℝ (fderiv ℝ (Mollifier.density 1)) x‖

theorem kernel₁_nonneg : 0 ≤ kernel₁ := integral_nonneg fun _ => norm_nonneg _
theorem kernel₂_nonneg : 0 ≤ kernel₂ := integral_nonneg fun x =>
  norm_nonneg (fderiv ℝ (fderiv ℝ (Mollifier.density 1)) x)

theorem first_norm (p : 0 < r) :
    (∫ x, ‖fderiv ℝ (Mollifier.density r) x‖) = kernel₁/r := by
  rw [density_rescale p,rescale_derivative _ _ (contDiff_infty_iff_fderiv.mp (Mollifier.smooth 1)).1,
    rescale_norm p]
  unfold kernel₁
  rw [show (3:ℕ)+1=4 by rfl]
  field_simp

theorem second_norm (p : 0 < r) :
    (∫ x, ‖fderiv ℝ (fderiv ℝ (Mollifier.density r)) x‖) = kernel₂/r^2 := by
  have h := contDiff_infty_iff_fderiv.mp (Mollifier.smooth 1)
  rw [density_rescale p,rescale_derivative _ _ h.1,
    rescale_derivative _ _ (contDiff_infty_iff_fderiv.mp h.2).1,rescale_norm p]
  unfold kernel₂
  rw [show (3:ℕ)+1+1=5 by rfl]
  field_simp

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
