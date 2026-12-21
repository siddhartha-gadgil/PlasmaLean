/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellContact
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Volume of a thin slab in a local coordinate chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz
open Set MeasureTheory

/-- Pull a slab back through a Lipschitz inverse. For the sup norm on triples,
three-dimensional Hausdorff measure is exactly product Lebesgue measure. -/
theorem slab_bound {r : Vec3 → ℝ} {s : Set Vec3} {F G : Vec3 → Vec3} {K : NNReal}
    (i : Fin 3) (lip : LipschitzOnWith K G (F '' s)) (inv : ∀ x ∈ s, G (F x) = x)
    (bd : Bornology.IsBounded (F '' s)) (eq : ∀ x, F x i = r x) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → volume.real (s ∩ r ⁻¹' Icc 0 h) ≤ C*h := by
  obtain ⟨b,hb⟩ := bd.exists_norm_le
  let c := (K : ENNReal)^3 * (ENNReal.ofReal (2*b))^2
  refine ⟨c.toReal,?_⟩
  intro h ph
  let S := s ∩ r ⁻¹' Icc 0 h
  let box : Set Vec3 :=
    Icc (fun j => if j = i then 0 else -b) (fun j => if j = i then h else b)
  have box_vol : volume box = (ENNReal.ofReal (2*b))^2 * ENNReal.ofReal h := by
    unfold box
    rw [Real.volume_Icc_pi]
    fin_cases i <;> norm_num [Fin.prod_univ_succ, sub_neg_eq_add, two_mul] <;> ring
  have sub : F '' S ⊆ box := by
    rintro _ ⟨x,hx,rfl⟩
    have e (j : Fin 3) : |F x j| ≤ b :=
      (norm_le_pi_norm (F x) j).trans (hb _ ⟨x,hx.1,rfl⟩)
    have hr : F x i ∈ Icc 0 h := by rw [eq]; exact hx.2
    constructor <;> intro j <;> dsimp only <;> split
    · subst j; exact hr.1
    · exact (abs_le.mp (e j)).1
    · subst j; exact hr.2
    · exact (abs_le.mp (e j)).2
  have back : S ⊆ G '' (F '' S) :=
    fun x hx => ⟨F x,⟨x,hx,rfl⟩,inv x hx.1⟩
  have est := (lip.mono (image_mono (show S ⊆ s from inter_subset_left))).hausdorffMeasure_image_le
    (d := (Fintype.card (Fin 3) : ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real, ENNReal.rpow_natCast, Fintype.card_fin] at est
  have bound : volume S ≤ c * ENNReal.ofReal h := by
    refine (measure_mono back).trans (est.trans ?_)
    unfold c
    rw [mul_assoc, ← box_vol]
    exact mul_le_mul_right (measure_mono sub) _
  have fin : c * ENNReal.ofReal h ≠ ⊤ := by unfold c; finiteness
  change (volume S).toReal ≤ c.toReal * h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ph.le] using ENNReal.toReal_mono fin bound

end PlasmaLean.Circular.Lorentz
