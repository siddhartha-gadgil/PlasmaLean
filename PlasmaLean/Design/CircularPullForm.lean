/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDensityGerm
public import PlasmaLean.Design.CircularAreaDet

/-! # Closedness of the difference of the pulled-back and original forms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Filter Topology

open ContinuousLinearMap

def pullForm (T : Plane → Plane) (B : Plane → ℝ) (x : Plane) : Plane →L[ℝ] ℝ :=
  B (T x) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ T x)) -
    B x • (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem linear_components (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) := by
  rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
  simp

theorem pullForm_closed {T : Plane → Plane} {B : Plane → ℝ} {x : Plane}
    (ct : ContDiffAt ℝ 2 T x) (db : DifferentiableAt ℝ B x) (dy : DifferentiableAt ℝ B (T x))
    (law : fderiv ℝ B (T x) (0,1) * (fderiv ℝ T x).det = fderiv ℝ B x (0,1)) :
    DifferentiableAt ℝ (pullForm T B) x ∧
      ∀ a b, fderiv ℝ (pullForm T B) x a b = fderiv ℝ (pullForm T B) x b a := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L := compL ℝ Plane Plane ℝ π₁
  have dl := (ct.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d := ((dy.hasFDerivAt.comp x (ct.differentiableAt (by norm_num)).hasFDerivAt).fun_smul
    (L.hasFDerivAt.comp x dl.hasFDerivAt)).fun_sub (db.hasFDerivAt.smul_const π₁)
  refine ⟨d.differentiableAt,?_⟩
  intro a b
  have sym := ct.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have area := InvariantGraph.area_det (fderiv ℝ T x) a b
  unfold InvariantGraph.area at area
  have de : fderiv ℝ (pullForm T B) x = _ := d.fderiv
  rw [de]
  simp only [sub_apply,add_apply,smul_apply,smulRight_apply,smul_eq_mul,comp_apply,
    Function.comp_apply,L,compL_apply,π₁,sym.eq a b,
    (show ∀ w : Plane, fst ℝ ℝ ℝ w = w.1 from fun _ => rfl)]
  rw [linear_components (fderiv ℝ B (T x)) (fderiv ℝ T x a),
    linear_components (fderiv ℝ B (T x)) (fderiv ℝ T x b),
    linear_components (fderiv ℝ B x) a,linear_components (fderiv ℝ B x) b]
  linear_combination -fderiv ℝ B (T x) (0,1) * area - (a.1*b.2-a.2*b.1) * law

end PlasmaLean.Circular.Construction.Flow
