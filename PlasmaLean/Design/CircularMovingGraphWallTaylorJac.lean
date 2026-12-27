/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallBulk
public import PlasmaLean.Design.CircularWallPlasmaAdiabatic

/-! # Material energy on a straight deformation path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath

variable {V B : Space → Space} {D : Set Space}

def pathJac (V : Space → Space) (r : ℝ) (x : Space) :=
  (ContinuousLinearMap.id ℝ Space + r • fderiv ℝ V x).det

def material (V B : Space → Space) (p γ r : ℝ) (x : Space) :=
  ‖B x + r • fderiv ℝ V x (B x)‖^2 / pathJac V r x +
    2*p*(pathJac V r x)^(1-γ)/(γ-1)

theorem material_det : ContDiff ℝ 1 (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ 1
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

private theorem triple (A : Space →L[ℝ] Space) :
    A.det = ⟪cross (A (Vacuum.coordVec 0)) (A (Vacuum.coordVec 1)),A (Vacuum.coordVec 2)⟫ := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,Vacuum.coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring


private theorem trace_sq (A : Space →L[ℝ] Space) (i : Fin 3) :
    A (A (Vacuum.coordVec i)) = A (Vacuum.coordVec i) 0 • A (Vacuum.coordVec 0) +
      A (Vacuum.coordVec i) 1 • A (Vacuum.coordVec 1) +
      A (Vacuum.coordVec i) 2 • A (Vacuum.coordVec 2) := by
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
  congr 1
  ext j
  fin_cases j <;> simp [Vacuum.coordVec]

theorem pathJac_eq (V : Space → Space) (r : ℝ) (x : Space) :
    pathJac V r x = 1 + r * fieldDiv V x +
      r^2 * (jacSecond V x / 2 + r * (fderiv ℝ V x).det) := by
  rw [pathJac,triple,triple,jacSecond,fieldDiv]
  simp only [divOp,ContinuousLinearMap.comp_apply,trace_sq]
  simp [Vacuum.coordVec,Fin.sum_univ_three,cross,crossProduct,PiLp.inner_apply]
  ring

theorem pathJac_smooth (cv : ContDiff ℝ 2 V) :
    ContDiff ℝ 1 (Function.uncurry (pathJac V)) :=
  material_det.comp (contDiff_const.add (contDiff_fst.smul
    ((cv.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).comp contDiff_snd)))

theorem jacSecond_cont (cv : ContDiff ℝ 2 V) : Continuous (jacSecond V) := by
  have h := cv.continuous_fderiv (by norm_num)
  have e : jacSecond V = fun x => fieldDiv V x ^ 2 -
      divergenceCLM ((fderiv ℝ V x).comp (fderiv ℝ V x)) := by
    funext x
    rw [jacSecond,divOp_eq_divergence]
    rfl
  rw [e]
  exact ((div_smooth cv).continuous.pow 2).sub (divergenceCLM.continuous.comp (h.clm_comp h))

theorem pathJac_bound (cv : ContDiff ℝ 2 V) (cp : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ 1 → ∀ x ∈ D,
      |pathJac V r x - 1 - r * fieldDiv V x| ≤ C * r^2 := by
  have c : Continuous (fun p : ℝ × Space =>
      jacSecond V p.2 / 2 + p.1 * (fderiv ℝ V p.2).det) :=
    (((jacSecond_cont cv).comp continuous_snd).div_const 2).add
      (continuous_fst.mul (material_det.continuous.comp
        ((cv.continuous_fderiv (by norm_num)).comp continuous_snd)))
  obtain ⟨M,h⟩ := (isCompact_Icc.prod cp).exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1 ×ˢ D) c.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro r hr x hx
  have b := (h (r,x) ⟨abs_le.mp hr,hx⟩).trans (le_abs_self M)
  rw [pathJac_eq,← sub_add_eq_sub_sub,add_sub_cancel_left,abs_mul,
    abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg r)

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
