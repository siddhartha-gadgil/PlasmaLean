/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureTrace

/-! # Completing tangential first derivatives to vacuum first jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- A derivative prescribed in two independent directions can be completed to a
curl-free, divergence-free derivative exactly when the tangential block is symmetric.
Here we prove sufficiency. -/
theorem vacuum_jet {D T : ℝ × ℝ →L[ℝ] Space} (hi : Function.Injective D)
    (sym : ∀ u v, ⟪T u,D v⟫ = ⟪T v,D u⟫) :
    ∃ A : Space →L[ℝ] Space, (∀ v, A (D v) = T v) ∧ divOp A = 0 ∧ curlOp A = 0 := by
  obtain ⟨S,hS⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let R := S.toContinuousLinearMap
  have left (v : ℝ × ℝ) : R (D v) = v := DFunLike.congr_fun hS v
  let V := T.comp R
  let P := D.comp R
  let H := V + (ContinuousLinearMap.adjoint V).comp (ContinuousLinearMap.id ℝ Space - P)
  have act (v : ℝ × ℝ) : H (D v) = T v := by simp [H,P,V,left]
  have sh (x y : Space) : ⟪H x,y⟫ = ⟪H y,x⟫ := by
    simp only [H,add_apply,ContinuousLinearMap.comp_apply,
      sub_apply,ContinuousLinearMap.id_apply,inner_add_left,
      ContinuousLinearMap.adjoint_inner_left,inner_sub_left]
    change ⟪T (R x),y⟫ + (⟪x,T (R y)⟫ - ⟪D (R x),T (R y)⟫) =
      ⟪T (R y),x⟫ + (⟪y,T (R x)⟫ - ⟪D (R y),T (R x)⟫)
    rw [real_inner_comm x,real_inner_comm y,real_inner_comm (T (R y)) (D (R x)),
      real_inner_comm (T (R x)) (D (R y)),sym]
    ring
  have proper : D.toLinearMap.range ≠ ⊤ := by
    intro h
    have b := D.toLinearMap.finrank_range_le
    rw [h,finrank_top,Module.finrank_prod,finrank_euclideanSpace] at b
    norm_num at b
  obtain ⟨n,hn,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp proper)
  have normal (v : ℝ × ℝ) : ⟪n,D v⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hn (D v) ⟨v,rfl⟩
  let N := (innerSL ℝ n).smulRight n
  let a := divOp H / ⟪n,n⟫
  refine ⟨H - a • N,?_,?_,?_⟩
  · intro v
    simp [N,normal,act]
  · have eq : divOp (H - a • N) = divOp H - a * ⟪n,n⟫ := by
      rw [PiLp.inner_apply n n]
      simp [divOp,N,coordVec,Fin.sum_univ_three]
      ring
    rw [eq,div_mul_cancel₀ _ (real_inner_self_pos.mpr nz).ne',sub_self]
  · have sa (x y : Space) : ⟪(H - a • N) x,y⟫ = ⟪(H - a • N) y,x⟫ := by
      simp only [N,sub_apply,smul_apply,
        ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,inner_sub_left,
        real_inner_smul_left,sh x y]
      ring
    rw [curlOp_eq_zero_iff]
    intro i j
    simpa [coordVec] using sa (coordVec j) (coordVec i)

end PlasmaLean.Circular.Construction.Flow
