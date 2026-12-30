/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleValues

/-! # A positively oriented orthonormal basis for any prescribed normal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

private theorem transverse (d : Space) : ∃ u : Space, ‖u‖ = 1 ∧ ⟪u,d⟫ = 0 := by
  let b := cross d (coordVec 0)
  by_cases h : b = 0
  · have e := congrArg (fun a : Space => a 2) h
    simp [b,(cross_coords _ _).2.2,coordVec] at e
    exact ⟨coordVec 1, by simp [coordVec], by simp [coordVec,e]⟩
  refine ⟨‖b‖⁻¹ • b, by simp [norm_smul,h], ?_⟩
  rw [real_inner_smul_left,real_inner_comm]
  exact mul_eq_zero_of_right _ (inner_cross_left_self d _)

theorem oriented {d : Space} (hd : ‖d‖ = 1) :
    ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ cross u v = d := by
  obtain ⟨u,hu,h⟩ := transverse d
  let v := -cross u d
  have ho : ⟪u,v⟫ = 0 := by rw [inner_neg_right,inner_cross_left_self,neg_zero]
  have e : cross u v = d := by
    change crossBilinear u (-cross u d) = d
    rw [map_neg,crossBilinear_apply,Fields.QSRank.cross_cross_left,h,
      real_inner_self_eq_norm_sq,hu]
    simp
  have hi : ‖v‖ ≤ 1 := by
    rw [norm_neg]
    simpa [hu,hd] using norm_cross_le u d
  have lo : 1 ≤ ‖v‖ := by simpa [e,hd,hu] using norm_cross_le u v
  exact ⟨u,v,hu,le_antisymm hi lo,ho,e⟩

theorem basis {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u,v⟫ = 0) :
    LinearIndependent ℝ ![u,v] := by
  apply Orthonormal.linearIndependent
  apply orthonormal_iff_ite.mpr
  have h' := (real_inner_comm u v).trans h
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu,hv,h,h']

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
