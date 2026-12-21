/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianPeriods

/-! # A symmetric trace-free derivative vanishing on a plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real Fields Forms Vacuum

theorem rank_zero (L : Space →L[ℝ] Space) (T : (ℝ × ℝ) →L[ℝ] Space)
    (inj : Function.Injective T) (zero : ∀ v, L (T v) = 0)
    (div : Vacuum.divOp L = 0) (curl : Vacuum.curlOp L = 0) : L = 0 := by
  have inc : T.toLinearMap.range ≤ L.toLinearMap.ker := by
    rintro _ ⟨v,rfl⟩
    exact zero v
  have low := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) inj] at low
  have dim := L.toLinearMap.finrank_range_add_finrank_ker
  simp only [Module.finrank_prod,Module.finrank_self] at low
  rw [show Module.finrank ℝ Space = 3 by simp] at dim
  obtain ⟨u,hu⟩ := (finrank_le_one_iff (K := ℝ) (V := L.toLinearMap.range)).mp (by omega)
  have mult (x) : ∃ c : ℝ, c • (u : Space) = L x := by
    obtain ⟨c,hc⟩ := hu ⟨L x, x, rfl⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  have sq (x : Space) : L (L x) = 0 := by
    have ex : L x = ∑ i, L x i • coordVec i := by
      ext i
      fin_cases i <;> simp [coordVec,Fin.sum_univ_three]
    rw [ex,map_sum]
    have term (i) : L x i • L (coordVec i) = L (coordVec i) i • L x := by
      obtain ⟨a,ha⟩ := mult x
      obtain ⟨b,hb⟩ := mult (coordVec i)
      rw [← ha,← hb]
      simp only [PiLp.smul_apply,smul_eq_mul,smul_smul]
      congr 1
      ring
    unfold divOp at div
    simp only [map_smul,term,← Finset.sum_smul,div,zero_smul]
  apply ContinuousLinearMap.ext
  intro x
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_apply_symm_of_curlOp_eq_zero curl,sq,inner_zero_left]

end PlasmaLean.Circular.CoilControl
