/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJetTrace

/-! # Compact signed defining function with unit conormal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open Metric
open scoped ContDiff


open scoped RealInnerProductSpace


/-- A defining function near the face, with the chosen inward normal as gradient. -/
theorem signed_defining (i : CurvedFace) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ d : Space → ℝ, ContDiff ℝ 8 d ∧ HasCompactSupport d ∧ Disjoint K (tsupport d) ∧
      ∀ q, d (i.toTestFace.map q) = 0 ∧ gradient d (i.toTestFace.map q) = i.N q := by
  obtain ⟨d,c,k,dis,e⟩ := i.normal_trace (a := fun _ => 0) (b := fun _ => 1)
    contDiff_const contDiff_const (fun _ _ _ => rfl) (fun _ _ _ => rfl) ck off
  refine ⟨d,c,k,dis,fun q => ⟨(e q).1,?_⟩⟩
  have t : d ∘ i.toTestFace.map = fun _ => 0 := funext fun p => (e p).1
  have f := fderiv_comp q (c.differentiable (by norm_num) (i.toTestFace.map q))
    (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak _ trivial).differentiableAt)
  rw [t,fderiv_const_apply] at f
  have sur : Function.Surjective (fderiv ℝ i.tube (0,q)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q)
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w,rfl⟩ := sur v
  have tang : ⟪gradient d (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q w.2⟫ = 0 := by
    rw [inner_gradient_left]
    exact (DFunLike.congr_fun f w.2).symm
  rw [i.tube_deriv i.normal_analytic,inner_add_right,inner_add_right,tang,
    real_inner_comm (fderiv ℝ i.toTestFace.map q w.2) (i.N q),i.normal,real_inner_smul_right,real_inner_smul_right,
    inner_neg_right,inner_neg_right,(e q).2,real_inner_self_eq_norm_sq,i.unit,one_pow]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
