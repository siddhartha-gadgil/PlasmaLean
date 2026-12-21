/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTorusClock

/-! # Gradient of a scalar on a parametrized surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields
open scoped RealInnerProductSpace

private theorem surface_gram_pos {L : ℝ × ℝ →L[ℝ] Space} (hi : Function.Injective L) :
    0 < ⟪L (1,0), L (1,0)⟫ * ⟪L (0,1), L (0,1)⟫ - ⟪L (1,0), L (0,1)⟫^2 := by
  let A := L (1,0)
  let B := L (0,1)
  let a := ⟪A,A⟫
  let b := ⟪A,B⟫
  have an : A ≠ 0 := fun h =>
    (show ((1,0):ℝ × ℝ) ≠ 0 by simp) (hi (h.trans (map_zero L).symm))
  have ap : 0 < a := real_inner_self_pos.mpr an
  have nz : a • B - b • A ≠ 0 := by
    intro h
    have eq : a • ((0,1):ℝ × ℝ) - b • ((1,0):ℝ × ℝ) = 0 := by
      apply hi
      rw [map_sub, map_smul, map_smul, map_zero]
      exact h
    exact ap.ne' (by simpa using congrArg Prod.snd eq)
  have sq := real_inner_self_pos.mpr nz
  apply pos_of_mul_pos_right _ ap.le
  convert sq using 1
  change a * (a * ⟪B,B⟫ - b^2) = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    show ⟪B,A⟫ = ⟪A,B⟫ from real_inner_comm _ _]
  unfold a b
  ring

/-- The tangent gradient, using the inverse of the Gram matrix of the two partials. -/
def surfaceGrad (K : ℝ × ℝ → Space) (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Space :=
  let L := fderiv ℝ K q
  let A := L (1,0)
  let B := L (0,1)
  let a := ⟪A,A⟫
  let b := ⟪A,B⟫
  let c := ⟪B,B⟫
  let df := fderiv ℝ F q
  ((c * df (1,0) - b * df (0,1)) / (a*c-b^2)) • A +
    ((a * df (0,1) - b * df (1,0)) / (a*c-b^2)) • B

variable {K : ℝ × ℝ → Space} {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

private theorem plane_decomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ × ℝ →L[ℝ] E) (v : ℝ × ℝ) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem surfaceGrad_spec (hi : Function.Injective (fderiv ℝ K q)) :
    surfaceGrad K F q ∈ Set.range (fderiv ℝ K q) ∧
    ∀ v, ⟪surfaceGrad K F q, fderiv ℝ K q v⟫ = fderiv ℝ F q v := by
  unfold surfaceGrad
  generalize fderiv ℝ K q = L at *
  generalize fderiv ℝ F q = df
  dsimp only
  constructor
  · rw [← map_smul, ← map_smul, ← map_add]
    exact Set.mem_range_self _
  · intro v
    rw [plane_decomp L v, plane_decomp df v]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      smul_eq_mul, show ⟪L (0,1),L (1,0)⟫ = ⟪L (1,0),L (0,1)⟫ from real_inner_comm _ _]
    have hn := (surface_gram_pos hi).ne'
    generalize ⟪L (1,0),L (1,0)⟫ = a, ⟪L (1,0),L (0,1)⟫ = b, ⟪L (0,1),L (0,1)⟫ = c at hn ⊢
    simp only [div_mul_eq_mul_div, mul_div_assoc' , ← add_div]
    rw [div_eq_iff hn]
    ring

theorem surfaceGrad_order (n : ℕ) (ck : ContDiff ℝ (↑(n+1 : ℕ)) K) (cf : ContDiff ℝ (↑(n+1 : ℕ)) F)
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) : ContDiff ℝ (↑n) (surfaceGrad K F) := by
  have le : (n : WithTop ℕ∞) + 1 ≤ ↑(n+1 : ℕ) := by simp
  have A := (ck.fderiv_right le).clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
  have B := (ck.fderiv_right le).clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  have u := (cf.fderiv_right le).clm_apply (contDiff_const (c := ((1,0) : ℝ × ℝ)))
  have v := (cf.fderiv_right le).clm_apply (contDiff_const (c := ((0,1) : ℝ × ℝ)))
  have a := A.inner ℝ A
  have b := A.inner ℝ B
  have c := B.inner ℝ B
  have den := (a.mul c).sub (b.pow 2)
  have hn := fun q => (surface_gram_pos (hi q)).ne'
  exact ((((c.mul u).sub (b.mul v)).div den hn).smul A).add
    ((((a.mul v).sub (b.mul u)).div den hn).smul B)

theorem surfaceGrad_smooth (ck : ContDiff ℝ 2 K) (cf : ContDiff ℝ 2 F)
    (hi : ∀ q, Function.Injective (fderiv ℝ K q)) : ContDiff ℝ 1 (surfaceGrad K F) := by
  simpa using surfaceGrad_order 1 ck cf hi

end PlasmaLean.Circular.Construction.Flow
