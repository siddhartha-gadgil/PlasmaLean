/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularHessian

/-! # The leading field variation of the complete control polynomial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open PolynomialField Harmonic Polynomial FourierJet

/-- Combined cubic, quartic and quintic additions to the potential. -/
def Control.total (a : Control.Program) (k : ℝ) (b : Control.Program) : Poly :=
  Control.addition 2 a + Control.fourth k + Control.addition 4 b

namespace Axis
open Control (addition addition_jets fourth fourth_jets Program total)

/-- The full construction is a seed plus this single control polynomial. -/
theorem assemble_eq (p : Poly) (a : Program) (k : ℝ) (b : Program) :
    Construction.assemble p a k b = p + total a k b := by
  simp only [Construction.assemble,total,add_assoc]

/-- Harmonicity of the sum of all three control polynomials. -/
theorem total_harmonic (a : Program) (k : ℝ) (b : Program) : IsHarmonic (total a k b) :=
  Construction.harmonic_add
    (Construction.harmonic_add (addition_jets 2 a 0).1 (fourth_jets k 0).1)
    (addition_jets 4 b 0).1

private theorem higher_add {p q : Poly} (hp : Construction.Higher p)
    (hq : Construction.Higher q) : Construction.Higher (p+q) := by
  intro t
  constructor
  · intro i hi
    rw [eval_add,map_add,coeff_add,(hp t).1 i hi,(hq t).1 i hi,add_zero]
  · intro i hi
    rw [map_add,eval_add,map_add,coeff_add,(hp t).2 i hi,(hq t).2 i hi,add_zero]

/-- None of the added controls changes the value or differential of the axial field. -/
theorem total_zero (a : Program) (k : ℝ) (b : Program) (t : ℝ) :
    field (total a k b) (circle t) = 0 ∧ fderiv ℝ (field (total a k b)) (circle t) = 0 :=
  higher_zero (total_harmonic a k b)
    (higher_add (higher_add (Construction.high_addition 2 le_rfl a) (Construction.high_fourth k))
      (Construction.high_addition 4 (by norm_num) b)) t

/-- Only the cubic program enters the second radial derivative of the field. -/
theorem total_radial (a : Program) (k : ℝ) (b : Program) (t : ℝ) :
    let V := fderiv ℝ (fderiv ℝ (field (total a k b))) (circle t) (circle t) (circle t)
    radial t V = 2*a.amp false t ∧ V 2 = 2*a.amp true t := by
  obtain ⟨r,z⟩ := second_radial (total a k b) t
  obtain ⟨_,ar,az⟩ := addition_jets 2 a t
  obtain ⟨_,kr,kz⟩ := fourth_jets k t
  obtain ⟨_,br,bz⟩ := addition_jets 4 b t
  refine ⟨r.trans ?_,z.trans ?_⟩
  · rw [total,eval_add,eval_add,map_add,map_add,coeff_add,coeff_add,
      ar 3 le_rfl,kr 3 (by norm_num),br 3 (by norm_num)]
    norm_num
    ring
  · rw [total,map_add,map_add,eval_add,eval_add,map_add,map_add,coeff_add,coeff_add,
      az 2 le_rfl,kz 2 (by norm_num),bz 2 (by norm_num)]
    norm_num

end Axis
end PlasmaLean.Circular
