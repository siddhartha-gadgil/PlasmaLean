/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFlux

/-! # Summation by parts for continuous translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f g B : Space → ℝ}

theorem swap_shift (f g : Space → ℝ) (q : Space) :
    (∫ x, f x * g (x+q)) = ∫ x, g x * f (x-q) := by
  rw [← integral_add_right_eq_self (fun x => g x * f (x-q)) q]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [add_sub_cancel_right,mul_comm])

theorem int_shift (cf : Continuous f) (cg : Continuous g)
    (k : HasCompactSupport f) (q : Space) :
    Integrable (fun x => f x * g (x+q)) :=
  (cf.mul (cg.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
    k.mul_right

theorem by_parts (cf : Continuous f) (cg : Continuous g)
    (kf : HasCompactSupport f) (kg : HasCompactSupport g) (h : ℝ) (a : Fin 3) :
    (∫ x, f x * centered h a g x) = -(∫ x, g x * centered h a f x) := by
  have e (f g : Space → ℝ) (bf : Continuous f) (bg : Continuous g)
      (k : HasCompactSupport f) :
      (∫ x, f x * centered h a g x) =
        ((∫ x, f x * g (x+h • coordVec a)) - ∫ x, f x * g (x + -(h • coordVec a))) /
          (2*h) := by
    rw [← integral_sub (int_shift bf bg k _) (int_shift bf bg k _),← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [centered,sub_eq_add_neg (a:=x),←mul_div_assoc,mul_sub])
  rw [e f g cf cg kf,e g f cg cf kg,swap_shift f g _,swap_shift f g _]
  simp only [sub_eq_add_neg,neg_neg]
  ring

def defect (h : ℝ) (a : Fin 3) (B f : Space → ℝ) :=
  centered h a (B*f) - B * centered h a f

theorem split_defect (h : ℝ) (a : Fin 3) (B f : Space → ℝ) (x : Space) :
    defect h a B f x =
      2⁻¹ * centered (h/2) a B (x + (h/2) • coordVec a) * f (x + h • coordVec a) +
      2⁻¹ * centered (h/2) a B (x - (h/2) • coordVec a) * f (x - h • coordVec a) := by
  have e (q : Space) : x + (h/2) • q + (h/2) • q = x + h • q := by module
  have d (q : Space) : x - (h/2) • q - (h/2) • q = x - h • q := by module
  simp only [defect,Pi.sub_apply,Pi.mul_apply,centered,e,d,add_sub_cancel_right,
    sub_add_cancel,show 2*(h/2) = h by ring]
  rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  ring


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
