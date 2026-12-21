/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A second-order mean value identity along a line segment -/

public section
namespace PlasmaLean.Circular
open Filter Set
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem segment_taylor {J : E → ℝ} {x u : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 J (x+t • u)) :
    ∃ t ∈ Ioo (0:ℝ) 1, J (x+u) - J x - fderiv ℝ J x u =
      fderiv ℝ (fderiv ℝ J) (x+t • u) u u / 2 := by
  let L := fun t : ℝ => x+t • u
  let F := J ∘ L
  let D := fun t : ℝ => fderiv ℝ J (L t) u
  have dl (t : ℝ) : HasDerivAt L u t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const u).const_add x
  have df (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t :=
    ((h t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)
  have cf : ContDiffOn ℝ 2 F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((h t ht).comp t (f := L) (by unfold L; fun_prop)).contDiffWithinAt
  obtain ⟨t,ht,e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (zero_ne_one : (0:ℝ) ≠ 1) cf
  rw [uIoo_of_lt zero_lt_one] at ht
  have dd : HasDerivAt D (fderiv ℝ (fderiv ℝ J) (L t) u u) t := by
    have c : ContDiffAt ℝ 1 (fderiv ℝ J) (L t) :=
      (h t (Ioo_subset_Icc_self ht)).fderiv_right (by norm_num)
    have a := (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (dl t)
    simpa only [D,Function.comp_def,map_zero,add_zero] using a.clm_apply (hasDerivAt_const t u)
  have eq : deriv F =ᶠ[𝓝 t] D := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (df y (Ioo_subset_Icc_self hy)).deriv
  have dz := (df 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_uIcc (zero_ne_one : (0:ℝ) ≠ 1) 0 left_mem_uIcc)
  rw [uIcc_of_le zero_le_one] at dz
  have d2 := (dd.congr_of_eventuallyEq eq).deriv
  norm_num [taylorWithinEval_succ,iteratedDerivWithin_one,dz,
    iteratedDeriv_succ,d2,Nat.factorial] at e
  refine ⟨t,ht,?_⟩
  simp only [F,D,L,Function.comp_apply,one_smul,zero_smul,add_zero] at e
  linarith

end PlasmaLean.Circular
