/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureLaw

/-! # Smooth periodic coordinates of a tangent vector field -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Fields Real
open scoped RealInnerProductSpace

theorem tangent_coordinates {K X : ℝ × ℝ → Space}
    (ck : ContDiff ℝ 17 K) (cx : ContDiff ℝ 13 X)
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) (tan : ∀ q, X q ∈ Set.range (fderiv ℝ K q))
    (kx : ∀ x t, K (x+2*π,t) = K (x,t)) (kt : ∀ x t, K (x,t+2*π) = K (x,t))
    (xx : ∀ x t, X (x+2*π,t) = X (x,t)) (xt : ∀ x t, X (x,t+2*π) = X (x,t)) :
    ∃ V : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ 13 V ∧
      (∀ x t, V (x+2*π,t) = V (x,t)) ∧ (∀ x t, V (x,t+2*π) = V (x,t)) ∧
      ∀ q, fderiv ℝ K q (V q) = X q := by
  let W := fun (L : ℝ × ℝ →L[ℝ] Space) (Y : Space) =>
    let A := L (1,0)
    let B := L (0,1)
    let a := ⟪A,A⟫
    let b := ⟪A,B⟫
    let c := ⟪B,B⟫
    ((c * ⟪Y,A⟫ - b * ⟪Y,B⟫) / (a*c-b^2), (a * ⟪Y,B⟫ - b * ⟪Y,A⟫) / (a*c-b^2))
  let V := fun q => W (fderiv ℝ K q) (X q)
  have shift (d : ℝ × ℝ) (hK : ∀ q, K (q+d) = K q) (hX : ∀ q, X (q+d) = X q) (q : ℝ × ℝ) :
      V (q+d) = V q := by
    unfold V
    rw [← fderiv_comp_add_right,funext hK,hX]
  refine ⟨V,?_,?_,?_,?_⟩
  · have dk := ck.fderiv_right (m := 13) (by norm_num)
    have A := dk.clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
    have B := dk.clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
    have a := A.inner ℝ A
    have b := A.inner ℝ B
    have c := B.inner ℝ B
    have u := cx.inner ℝ A
    have v := cx.inner ℝ B
    have den := (a.mul c).sub (b.pow 2)
    have hn := fun q => (surface_gram_pos (hi q)).ne'
    exact (((c.mul u).sub (b.mul v)).div den hn).prodMk (((a.mul v).sub (b.mul u)).div den hn)
  · intro x t
    simpa using shift (2*π,0) (by rintro ⟨x,t⟩; simp [kx]) (by rintro ⟨x,t⟩; simp [xx]) (x,t)
  · intro x t
    simpa using shift (0,2*π) (by rintro ⟨x,t⟩; simp [kt]) (by rintro ⟨x,t⟩; simp [xt]) (x,t)
  intro q
  obtain ⟨z,hz⟩ := tan q
  rw [← hz]
  congr 1
  unfold V
  rw [← hz]
  have hn := (surface_gram_pos (hi q)).ne'
  generalize fderiv ℝ K q = L at hn ⊢
  have eq : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [eq]
  simp only [W,inner_add_left,real_inner_smul_left,
    show ⟪L (0,1),L (1,0)⟫ = ⟪L (1,0),L (0,1)⟫ from real_inner_comm _ _]
  apply Prod.ext <;> apply (div_eq_iff hn).mpr <;> ring

end PlasmaLean.Circular.Construction.Flow
