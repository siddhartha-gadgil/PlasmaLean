/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFaceTests
public import PlasmaLean.Design.CircularMovingGraphCurrent

/-! # Recovering pointwise normal traces from the weak equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace ContDiff

variable {D K : Set Space} {φ : Space → ℝ} {i o : CurvedFace} {h : AnglePoint → ℝ}

private theorem add_cell {u v : AnglePoint → ℝ} (cu : Continuous u) (cv : Continuous v) :
    cell (u+v) = cell u + cell v := by
  rw [cell_eq (cu.add cv),cell_eq cu,cell_eq cv]
  exact integral_add (cell_integrable cu) (cell_integrable cv)

theorem recover_trace {B : Space → Space} {a : HarmonicSide D}
    (cur : ChartCurrent i B h) (ck : IsClosed K) (off : Disjoint (range i.toTestFace.map) K)
    (work : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → EqOn φ 0 K →
      (∫ q, flux i (φ • a.Y) q ∂cellMeasure) = -shapeWork i B h (gradient φ)) :
    ShapeTrace i B h a.Y := by
  obtain ⟨u,v,cu,pu,cv,pv,push⟩ := cur
  have du : ContDiff ℝ 1 u := cu.of_le (by norm_num)
  have dv : ContDiff ℝ 1 v := cv.of_le (by norm_num)
  refine ⟨u,v,du,pu,dv,pv,push,?_⟩
  have au : Continuous (along 1 u) := (du.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have av : Continuous (along 0 v) := (dv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cf := flux_cont i a.cy.continuous
  have pf := flux_periodic i a.Y
  have p₁ := pu.along_per cu 1
  have p₂ := pv.along_per cv 0
  have per : Periodic (flux i a.Y - (along 1 u + along 0 v)) := by
    constructor
    · intro x y
      simp [pf.first,p₁.first,p₂.first]
    · intro x y
      simp [pf.second,p₁.second,p₂.second]
  apply sub_eq_zero.mp
  apply face_tests (cf.sub (au.add av)) per ck off
  intro φ cφ kφ z
  have c : ContDiff ℝ 1 φ := cφ.of_le (by norm_num)
  have hw := work φ cφ kφ z
  let w := φ ∘ i.toTestFace.map
  have cw : ContDiff ℝ 1 w := c.comp i.ak.contDiff
  have pw : Periodic w := by
    constructor
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  have dw (q) (t : ℝ) : along t w q =
      ⟪gradient φ (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q (t,1)⟫ := by
    unfold along w
    rw [fderiv_comp q (c.differentiable one_ne_zero _)
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt),
      ContinuousLinearMap.comp_apply,inner_gradient_left]
  have e : (fun q => i.area q * h q * ⟪gradient φ (i.toTestFace.map q),B (i.toTestFace.map q)⟫) =
      u * along 1 w + v * along 0 w := by
    funext q
    rw [← real_inner_smul_right,push,map_add,map_smul,map_smul,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    simp only [Pi.add_apply,Pi.mul_apply,dw]
  have ca {f : AnglePoint → ℝ} (cf : ContDiff ℝ 1 f) (t) : Continuous (along t f) :=
    (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have eq : shapeWork i B h (gradient φ) = -cell (w * (along 1 u + along 0 v)) := by
    rw [shapeWork,e,add_cell (du.continuous.mul (ca cw 1)) (dv.continuous.mul (ca cw 0)),
      parts du pu cw pw,parts dv pv cw pw,mul_comm _ (along 1 u + along 0 v),add_mul,
      add_cell ((ca du 1).mul cw.continuous) ((ca dv 0).mul cw.continuous),neg_add]
  rw [test_flux i a c,eq,neg_neg] at hw
  change (∫ q, w q * (flux i a.Y q - (along 1 u + along 0 v) q) ∂cellMeasure) = 0
  simp_rw [mul_sub]
  change (∫ q, (w * flux i a.Y) q - (w * (along 1 u + along 0 v)) q ∂cellMeasure) = 0
  change cell (w * flux i a.Y) = _ at hw
  rw [integral_sub (cell_integrable (cw.continuous.mul cf))
    (cell_integrable (cw.continuous.mul (au.add av))),sub_eq_zero]
  rw [cell_eq (cw.continuous.mul cf),cell_eq (cw.continuous.mul (au.add av))] at hw
  exact hw

end PlasmaLean.Circular.CoilControl.SmoothBoundary
