/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermInduced

/-! # Analyticity and positivity of the inverse Gram metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Fields
open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

theorem induced_pos {K B : Map3} (imm : ∀ z, Function.Injective (fderiv ℝ K z)) :
    (∀ z, 0 < (induced K B).c z) ∧ ∀ z, 0 < (induced K B).det z := by
  constructor
  · intro z
    refine div_pos (real_inner_self_pos.mpr ?_) (surface_gram_pos (imm z))
    intro e
    exact (show ((1,0) : ℝ × ℝ) ≠ 0 by simp) (imm z (e.trans (map_zero _).symm))
  · intro z
    let A := fderiv ℝ K z (1,0)
    let C := fderiv ℝ K z (0,1)
    let a := ⟪A,A⟫
    let b := ⟪A,C⟫
    let c := ⟪C,C⟫
    let D := a*c - b^2
    have pos : 0 < D := surface_gram_pos (imm z)
    change 0 < c / D * (a / D) - (-b / D)^2
    rw [div_mul_div_comm, div_pow, neg_sq, ← sq, ← sub_div, mul_comm c a]
    exact div_pos pos (sq_pos_of_pos pos)

theorem induced_analytic {K B : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (ab : AnalyticOnNhd ℝ B univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z)) :
    ∀ F ∈ ({(induced K B).a,(induced K B).b,(induced K B).c,(induced K B).e} : Set Label),
      AnalyticOnNhd ℝ F univ := by
  intro F h z hz
  have df (v : ℝ × ℝ) : ContDiffAt ℝ ⊤ (fun u => fderiv ℝ K u v) z :=
    (ak z hz).fderiv.contDiffAt.clm_apply contDiffAt_const
  have a := (df (1,0)).inner ℝ (df (1,0))
  have b := (df (1,0)).inner ℝ (df (0,1))
  have c := (df (0,1)).inner ℝ (df (0,1))
  have D := (a.mul c).sub (b.pow 2)
  have pos := (surface_gram_pos (imm z)).ne'
  simp only [mem_insert_iff,mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact c.analyticAt.div D.analyticAt pos
  · exact b.neg.analyticAt.div D.analyticAt pos
  · exact a.analyticAt.div D.analyticAt pos
  · exact ((ab z hz).contDiffAt.inner ℝ (ab z hz).contDiffAt).analyticAt

end PlasmaLean.Circular.CoilControl.Newton
