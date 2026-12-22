/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTrialShellEndpoints
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Orthogonality to compactly supported curl tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter Topology
open scoped RealInnerProductSpace

theorem curl_test {D U : Set Space} {Y : Space → Space} {φ : Space → ℝ}
    (op : IsOpen U) (sub : D ⊆ U) (cy : ContDiffOn ℝ 1 Y U)
    (symm : ∀ x ∈ U, curlOp (fderiv ℝ Y x) = 0) (cf : ContDiff ℝ 1 φ)
    (cp : HasCompactSupport φ) (supp : tsupport φ ⊆ D) (i j : Fin 3) :
    (∫ x in D, fderiv ℝ φ x (coordVec i) * Y x j - fderiv ℝ φ x (coordVec j) * Y x i) = 0 := by
  let g (k : Fin 3) (x : Space) := Y x k
  let v (a b : Fin 3) (x : Space) := fderiv ℝ φ x (coordVec a) * g b x
  have cg (k : Fin 3) : ContDiffOn ℝ 1 (g k) U :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn cy
  have sm (k : Fin 3) (x : Space) (hx : x ∈ tsupport φ) : ContDiffAt ℝ 1 (g k) x :=
    (cg k).contDiffAt (op.mem_nhds (sub (supp hx)))
  have iv (a b : Fin 3) : Integrable (v a b) := by
    have c : ContinuousOn (v a b) (tsupport φ) :=
      ((cf.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul
        ((cg b).continuousOn.mono (supp.trans sub))
    exact (c.integrableOn_compact cp.isCompact).integrable_of_forall_notMem_eq_zero
      fun x hx => by simp [v,fderiv_of_notMem_tsupport ℝ hx]
  have ibp (a b : Fin 3) : (∫ x, φ x * fderiv ℝ (g b) x (coordVec a)) =
      - ∫ x, v a b x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (iv a b)
    · have c : ContinuousOn (fderiv ℝ (g b)) (tsupport φ) :=
        fun x hx => ((sm b x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
      exact ((cf.continuous.continuousOn.mul (c.clm_apply continuousOn_const)).integrableOn_compact
        cp.isCompact).integrable_of_forall_notMem_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
    · exact ((cf.continuous.continuousOn.mul ((cg b).continuousOn.mono (supp.trans sub))).integrableOn_compact
        cp.isCompact).integrable_of_forall_notMem_eq_zero fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
    · exact fun x _ => cf.differentiable one_ne_zero x
    · exact fun x hx => (sm b x hx).differentiableAt one_ne_zero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun m => hx (supp m))])]
  change (∫ x, v i j x - v j i x) = 0
  rw [integral_sub (iv i j) (iv j i), sub_eq_zero, ← neg_inj, ← ibp, ← ibp]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · have m := sub (supp hx)
    have der (a b : Fin 3) : fderiv ℝ (g b) x (coordVec a) = fderiv ℝ Y x (coordVec a) b := by
      have e := (EuclideanSpace.proj b : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        ((cy.contDiffAt (op.mem_nhds m)).differentiableAt one_ne_zero).hasFDerivAt
      exact DFunLike.congr_fun e.fderiv (coordVec a)
    rw [der,der]
    congr 1
    simpa [coordVec,EuclideanSpace.inner_single_right] using
      inner_apply_symm_of_curlOp_eq_zero (symm x m) (coordVec i) (coordVec j)
  · simp [image_eq_zero_of_notMem_tsupport hx]

end Persist

end PlasmaLean.Circular.Construction.Flow
