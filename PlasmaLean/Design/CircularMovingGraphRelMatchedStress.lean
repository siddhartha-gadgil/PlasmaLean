/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerShape

/-! # Any prescribed pressure tensor in three space dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


/-- This representation avoids choosing eigenvectors of the stress.
In particular it has no singularity when two eigenvalues meet. -/
def frame : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun _ _

def thirdTrace (S : Space →ₗ[ℝ] Space) :=
  (∑ i, ⟪S (frame i),frame i⟫)/3

abbrev Slots := Fin 3 ⊕ Fin 3

def weights : Slots → ℝ := Sum.elim (fun _ => 1/4) (fun _ => -1/4)

def axes (S : Space →ₗ[ℝ] Space) : Slots → Space :=
  Sum.elim (fun i => S (frame i) + frame i) (fun i => S (frame i) - frame i)

theorem polarized (V W X : Space) :
    1/4 * tracefree (V+W) X + -1/4 * tracefree (V-W) X =
      ⟪W,X⟫ * ⟪V,X⟫ - ⟪V,W⟫ * ‖X‖^2/3 := by
  rw [tracefree,tracefree,inner_add_left,inner_sub_left,
     norm_add_sq (𝕜:=ℝ),norm_sub_sq (𝕜:=ℝ)]
  simp only [RCLike.re_to_real]
  ring

theorem expansion (S : Space →ₗ[ℝ] Space) (X : Space) :
    (∑ i, ⟪frame i,X⟫ * ⟪S (frame i),X⟫) = ⟪S X,X⟫ := by
  have h := congrArg (fun y => ⟪S y,X⟫) (frame.sum_repr X)
  simpa only [map_sum,map_smul,sum_inner,real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply] using h

theorem deviator (S : Space →ₗ[ℝ] Space) (X : Space) :
    tensor weights (axes S) X = ⟪S X,X⟫ - thirdTrace S * ‖X‖^2 := by
  rw [tensor,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [weights,axes,Sum.elim_inl,Sum.elim_inr,polarized,Finset.sum_sub_distrib,
    expansion,thirdTrace,← Finset.sum_div,← Finset.sum_mul]
  ring

theorem trace_bound {S : Space →ₗ[ℝ] Space} {a : ℝ}
    (h : ∀ X : Space, |⟪S X,X⟫| ≤ a * ‖X‖^2) :
    |thirdTrace S| ≤ a := by
  rw [thirdTrace,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),
    div_le_iff₀ (by norm_num : (0:ℝ)<3)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => h (frame i))).trans_eq ?_)
  simp [frame.orthonormal.1,mul_comm]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
