/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShapeSymmetryTrace

/-! # Variation of oriented surface flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Fields Forms Construction.Flow Vacuum
open scoped RealInnerProductSpace

private theorem div_triple (L : Space →L[ℝ] Space) (d : divOp L = 0) (h u v : Space) :
    ⟪L h,cross u v⟫ = ⟪L u,cross h v⟫ + ⟪L v,cross u h⟫ := by
  have aux : ⟪L h,cross u v⟫ - ⟪L u,cross h v⟫ - ⟪L v,cross u h⟫ =
      divOp L * ⟪h,cross u v⟫ := by
    have decomp (w : Space) : L w = w 0 • L (Vacuum.coordVec 0) +
        w 1 • L (Vacuum.coordVec 1) + w 2 • L (Vacuum.coordVec 2) := by
      rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
      congr 1
      ext j
      fin_cases j <;> simp [Vacuum.coordVec]
    rw [decomp h,decomp u,decomp v]
    simp [divOp,PiLp.inner_apply,Fin.sum_univ_three,cross,crossProduct]
    ring
  rw [d,zero_mul] at aux
  linarith only [aux]

private theorem triple_derivative {F X Y : AnglePoint → Space} {q : AnglePoint}
    (a : DifferentiableAt ℝ F q) (b : DifferentiableAt ℝ X q)
    (c : DifferentiableAt ℝ Y q) (v : AnglePoint) :
    fderiv ℝ (fun p => ⟪F p,cross (X p) (Y p)⟫) q v =
      ⟪F q,cross (fderiv ℝ X q v) (Y q)⟫ +
      ⟪F q,cross (X q) (fderiv ℝ Y q v)⟫ +
      ⟪fderiv ℝ F q v,cross (X q) (Y q)⟫ := by
  have e := crossBilinear.hasFDerivAt_of_bilinear b.hasFDerivAt c.hasFDerivAt
  rw [← inner_add_right]
  exact (fderiv_inner_apply ℝ a e.differentiableAt v).trans (by
    rw [e.fderiv,add_comm (cross _ _) (cross _ _)]
    rfl)

/-- A solenoidal field has a first flux variation in divergence form for every
parametrization and every velocity along that parametrization. -/
theorem flux_variation {K H : AnglePoint → Space} {B : Space → Space} {q : AnglePoint}
    (ck : ContDiff ℝ 2 K) (ch : ContDiff ℝ 1 H) (cb : DifferentiableAt ℝ B (K q))
    (dv : fieldDiv B (K q) = 0) :
    ⟪fderiv ℝ B (K q) (H q),cross (fderiv ℝ K q (1,0)) (fderiv ℝ K q (0,1))⟫ +
    ⟪B (K q),cross (fderiv ℝ H q (1,0)) (fderiv ℝ K q (0,1))⟫ +
    ⟪B (K q),cross (fderiv ℝ K q (1,0)) (fderiv ℝ H q (0,1))⟫ =
    chartDiv (fun p => (⟪B (K p),cross (H p) (fderiv ℝ K p (0,1))⟫,
      ⟪B (K p),cross (fderiv ℝ K p (1,0)) (H p)⟫)) q := by
  have dk := ck.differentiable (by norm_num) q
  have dh := ch.differentiable one_ne_zero q
  have dd := (ck.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have dk' (v : AnglePoint) := dd.clm_apply (differentiableAt_const v)
  have sym := (ck.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have anti (a b : Space) : cross a b = -cross b a := by
    ext i
    fin_cases i <;> simp [cross,crossProduct] <;> ring
  simp only [chartDiv]
  erw [triple_derivative (cb.comp q dk) dh (dk' (0,1)),
    triple_derivative (cb.comp q dk) (dk' (1,0)) dh,
    fderiv_comp q cb dk,fderiv_clm_apply dd (differentiableAt_const (0,1)),
    fderiv_clm_apply dd (differentiableAt_const (1,0))]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,fderiv_const_apply,
    add_apply,zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add]
  rw [sym.eq (1,0) (0,1),anti (H q) (fderiv ℝ (fderiv ℝ K) q (0,1) (1,0)),
    inner_neg_right,div_triple _ dv]
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
