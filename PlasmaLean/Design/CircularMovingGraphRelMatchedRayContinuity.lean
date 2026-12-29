/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayInterchange
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayCancellation

/-! # Change of segment time as a spatial divergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {s : ℝ}

theorem inv_deriv (h : s < 1) :
    HasDerivAt (fun t => (1-t)⁻¹) ((1-s)⁻¹ ^ 2) s := by
  simpa [one_div] using! ((hasDerivAt_id' s).const_sub 1).inv (sub_pos.mpr h).ne'

theorem base_deriv (h : s < 1) (z y : Space) :
    HasDerivAt (fun t => base (1-t) z y)
      (-(1-s)⁻¹ • (y-base (1-s) z y)) s := by
  have r := (inv_deriv h).smul (((hasDerivAt_id' s).smul_const y).const_sub z)
  have e : HasDerivAt (fun t => base (1-t) z y)
      ((1-s)⁻¹ • (-((1:ℝ) • y)) + ((1-s)⁻¹ ^ 2) • (z - s • y)) s := by
    simpa only [base,sub_sub_cancel] using! r
  convert e using 1
  simp only [base,sub_sub_cancel,one_smul,neg_smul,smul_sub,smul_neg,smul_smul,sq]
  module

theorem base_space (s : ℝ) (z y : Space) :
    HasFDerivAt (fun x => base (1-s) x y)
      ((1-s)⁻¹ • ContinuousLinearMap.id ℝ Space) z :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const _).fun_const_smul _

theorem base_div {G : Space → Space} (d : Differentiable ℝ G)
    (s : ℝ) (z y : Space) :
    fieldDiv (fun x => ((1-s)⁻¹)^3 • G (base (1-s) x y)) z =
      ((1-s)⁻¹)^4 * fieldDiv G (base (1-s) z y) := by
  have a := ((d _).hasFDerivAt.comp z (base_space s z y)).fun_const_smul ((1-s)⁻¹ ^ 3)
  rw [fieldDiv, show (fun x => ((1-s)⁻¹)^3 • G (base (1-s) x y)) =
    (fun x => ((1-s)⁻¹)^3 • (G ∘ fun x => base (1-s) x y) x) from rfl,a.fderiv]
  simp [fieldDiv,divOp,Finset.mul_sum,pow_succ _ 3,mul_assoc]

/-- Before integration, the dilation term contributes precisely the
dimension and the derivative along the segment contributes the other term. -/
theorem base_continuity {G : Space → Space} {H : Space → ℝ}
    (d : Differentiable ℝ G) (e : Differentiable ℝ H) (y : Space)
    (eq : ∀ b, fieldDiv G b = 3 * H b - fderiv ℝ H b (y-b)) (h : s < 1) (z : Space) :
    HasDerivAt (fun t => ((1-t)⁻¹)^3 • H (base (1-t) z y))
      (fieldDiv (fun x => ((1-s)⁻¹)^3 • G (base (1-s) x y)) z) s := by
  have a := ((inv_deriv h).pow 3).mul
    ((e _).hasFDerivAt.comp_hasDerivAt s (base_deriv h z y))
  rw [base_div d,eq]
  convert a using 1
  · rfl
  simp only [Pi.pow_apply,Function.comp_apply,map_smul,smul_eq_mul]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
