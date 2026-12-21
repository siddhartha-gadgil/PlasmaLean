/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermInduced

/-! # Periodicity of the induced coefficients and analyticity of the surface gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real
open PlasmaLean.Circular.Construction.Flow

theorem induced_periodic {K B : Map3}
    (kx : ∀ x y, K (x+2*π,y) = K (x,y)) (ku : ∀ x y, K (x,y+2*π) = K (x,y))
    (bx : ∀ x y, B (x+2*π,y) = B (x,y)) (bu : ∀ x y, B (x,y+2*π) = B (x,y)) :
    (∀ F ∈ ({(induced K B).a,(induced K B).b,(induced K B).c,(induced K B).e} : Set Label),
      ∀ x y, F (x+2*π,y) = F (x,y)) ∧
    (∀ F ∈ ({(induced K B).a,(induced K B).b,(induced K B).c,(induced K B).e} : Set Label),
      ∀ x y, F (x,y+2*π) = F (x,y)) := by
  have shift (a : ℝ × ℝ) (hk : ∀ z, K (z+a) = K z) (hb : ∀ z, B (z+a) = B z)
      (F : Label) (hf : F ∈ ({(induced K B).a,(induced K B).b,
        (induced K B).c,(induced K B).e} : Set Label)) (z : ℝ × ℝ) : F (z+a) = F z := by
    have h : fderiv ℝ K (z+a) = fderiv ℝ K z := by
      rw [← fderiv_comp_add_right,funext hk]
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> simp only [induced,h,hb]
  constructor
  · intro F hf x y
    simpa using shift (2*π,0) (by rintro ⟨x,y⟩; simp [kx])
      (by rintro ⟨x,y⟩; simp [bx]) F hf (x,y)
  · intro F hf x y
    simpa using shift (0,2*π) (by rintro ⟨x,y⟩; simp [ku])
      (by rintro ⟨x,y⟩; simp [bu]) F hf (x,y)

theorem gradient_analytic {K : Map3} {F : Label} (ak : AnalyticOnNhd ℝ K univ)
    (af : AnalyticOnNhd ℝ F univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z)) :
    AnalyticOnNhd ℝ (surfaceGrad K F) univ := by
  have ck : ContDiff ℝ ⊤ K := ak.contDiff
  have cf : ContDiff ℝ ⊤ F := af.contDiff
  have le : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤ := le_top
  apply ContDiff.analyticOnNhd
  have A := (ck.fderiv_right le).clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
  have B := (ck.fderiv_right le).clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  have u := (cf.fderiv_right le).clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
  have v := (cf.fderiv_right le).clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  have a := A.inner ℝ A
  have b := A.inner ℝ B
  have c := B.inner ℝ B
  have den := (a.mul c).sub (b.pow 2)
  have hn := fun q => (surface_gram_pos (imm q)).ne'
  exact ((((c.mul u).sub (b.mul v)).div den hn).smul A).add
    ((((a.mul v).sub (b.mul u)).div den hn).smul B)

end PlasmaLean.Circular.CoilControl.Newton
