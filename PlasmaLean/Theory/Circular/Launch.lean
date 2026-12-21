/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Selection
public import PlasmaLean.Theory.Circular.Linear

/-! # Identification of physical launch labels with the control frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Control
open Real Rotation

/-- Initial labels at zero for a displacement (x,y) prescribed at angle s. -/
def launch (s x y : ℝ) : ℝ × ℝ :=
  ((low s 0).a*x+(low s 0).b*y,(low s 0).c*x+(low s 0).d*y)

private theorem launch_formula (s x y : ℝ) : launch s x y =
    (√(2-cos s) * Y 3 (5/2) omega 0 1 s * x + √(2-cos s) * -X 3 (5/2) omega 0 1 s * y,
     √(2-cos s) * -Y 3 (5/2) omega 1 0 s * x + √(2-cos s) * X 3 (5/2) omega 1 0 s * y) := by
  simp only [launch,low,physical,scaled,transfer,(initial _ _ _ _ _).1,(initial _ _ _ _ _).2,
    cos_zero,show (2:ℝ)-1 = 1 by norm_num,sqrt_one,div_one]

/-- Propagating the transformed initial labels gives the physical frame at every angle. -/
theorem launched (s x y t : ℝ) :
    (Linear.R (launch s x y).1 (launch s x y).2 t,
     Linear.Z (launch s x y).1 (launch s x y).2 t) =
    ((low s t).a*x+(low s t).b*y,(low s t).c*x+(low s t).d*y) := by
  have linX (a b c d r : ℝ) :
      X 3 (5/2) omega (r*a*x + r*c*y) (r*b*x + r*d*y) t =
      r*X 3 (5/2) omega a b t*x + r*X 3 (5/2) omega c d t*y := by
    unfold X u v; ring
  have linY (a b c d r : ℝ) :
      Y 3 (5/2) omega (r*a*x + r*c*y) (r*b*x + r*d*y) t =
      r*Y 3 (5/2) omega a b t*x + r*Y 3 (5/2) omega c d t*y := by
    unfold Y u v; ring
  rw [launch_formula]
  simp only [Linear.R,Linear.Z,low,physical,scaled,transfer,linX,linY]
  rw [Prod.mk.injEq]
  constructor <;> ring

/-- Returning the transformed labels to the prescribed angle recovers both coordinates. -/
theorem launched_self (s x y : ℝ) :
    (Linear.R (launch s x y).1 (launch s x y).2 s,
     Linear.Z (launch s x y).1 (launch s x y).2 s) = (x,y) := by
  rw [launched, show low s s = Frame.unit from physical_self irrational_omega.ne_zero omega_sq s]
  simp [Frame.unit]

/-- The label change at any angle is invertible on the entire physical plane. -/
theorem launch_bijective (s : ℝ) :
    Function.Bijective (fun z : ℝ × ℝ => launch s z.1 z.2) := by
  have inv : Function.LeftInverse
      (fun z : ℝ × ℝ => (Linear.R z.1 z.2 s, Linear.Z z.1 z.2 s))
      (fun z : ℝ × ℝ => launch s z.1 z.2) := fun z => launched_self s z.1 z.2
  refine ⟨inv.injective, ?_⟩
  rintro ⟨x,y⟩
  refine ⟨(Linear.R x y s, Linear.Z x y s), ?_⟩
  have linX : X 3 (5/2) omega x y s =
      x * X 3 (5/2) omega 1 0 s + y * X 3 (5/2) omega 0 1 s := by unfold X u v; ring
  have linY : Y 3 (5/2) omega x y s =
      x * Y 3 (5/2) omega 1 0 s + y * Y 3 (5/2) omega 0 1 s := by unfold Y u v; ring
  have h := determinant irrational_omega.ne_zero omega_sq s
  have hn := (strength s).ne'
  simp only [launch_formula, Linear.R, Linear.Z,linX,linY]
  rw [Prod.mk.injEq]
  constructor
  · field_simp
    linear_combination x * h
  · field_simp
    linear_combination y * h

end PlasmaLean.Circular.Control
