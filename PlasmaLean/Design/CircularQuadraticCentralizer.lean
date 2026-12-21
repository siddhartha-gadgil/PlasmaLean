/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMagneticObstruction

/-! # Quadratic maps commuting with the linearized one-turn map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation

private def tr : ℝ := (monodromy (1,0)).1 + (monodromy (0,1)).2

private theorem recurrence (z : Plane) :
    monodromy (monodromy z) = tr • monodromy z - z := by
  have e (w : Plane) :
      monodromy w = w.1 • monodromy (1,0) + w.2 • monodromy (0,1) := by
    ext <;> simp [monodromy,X,Y,Rotation.u,Rotation.v] <;> ring
  have d : (monodromy (1,0)).1*(monodromy (0,1)).2 -
      (monodromy (0,1)).1*(monodromy (1,0)).2 = 1 :=
    determinant (by unfold omega; positivity) omega_sq (2*π)
  rw [e (monodromy z),e z]
  ext <;> simp only [tr,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
  · linear_combination -z.1*d
  · linear_combination -z.2*d

private theorem nonresonant_trace : tr - (tr^2 - 2) ≠ 0 := by
  have c : cos (3*(2*π)) = 1 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  have s : sin (3*(2*π)) = 0 := by
    rw [show (3:ℝ)*(2*π) = 2*π+2*π+2*π by ring]; simp
  have eq : tr = 2*cos (omega*(2*π)) := by
    simp [tr,monodromy,X,Y,Rotation.u,Rotation.v,c,s]
    ring
  intro hn
  rw [eq] at hn
  have he : cos (3*(omega*(2*π))) = 1 := by
    rw [cos_three_mul]
    linear_combination -(cos (omega*(2*π)) + 1/2)*hn
  obtain ⟨j,hj⟩ := (cos_eq_one_iff _).mp he
  apply (irrational_omega.mul_natCast (show (3:ℕ) ≠ 0 by norm_num)).ne_int j
  apply mul_right_cancel₀ (show (2*π:ℝ) ≠ 0 by positivity)
  rw [hj]
  push_cast
  ring

private theorem fixed_zero (w : Plane) (h : monodromy w = w) : w = 0 := by
  obtain ⟨hx,hy⟩ := no_resonance (show (1:ℕ) ≠ 0 by norm_num) (x := w.1) (y := w.2)
    (by simpa [monodromy] using congrArg Prod.fst h)
    (by simpa [monodromy] using congrArg Prod.snd h)
  exact Prod.ext hx hy

/-- A homogeneous quadratic map commuting with monodromy would obey both
the linear and the quadratic recurrence. Nonresonance forces it to vanish. -/
theorem quadratic_centralizer (Q : Plane → Plane)
    (hq : ∀ z : Plane, Q z = z.1^2 • Q (1,0) +
      (z.1*z.2) • (Q (1,1) - Q (1,0) - Q (0,1)) + z.2^2 • Q (0,1))
    (h : ∀ z, Q (monodromy z) = monodromy (Q z)) : Q = 0 := by
  have lin (z : Plane) :
      Q (monodromy (monodromy z)) = tr • Q (monodromy z) - Q z := by
    rw [h,h,recurrence]
  have quad (z w : Plane) :
      Q (tr • (tr • w - z) - w) - (tr^2-2) • Q (tr • w - z) + Q w =
        Q (tr • w - z) - (tr^2-2) • Q w + Q z := by
    rw [hq (tr • (tr • w - z) - w),hq (tr • w - z),hq w,hq z]
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    module
  funext z
  have eq := quad z (monodromy z)
  rw [← recurrence z,← recurrence (monodromy z),lin (monodromy z)] at eq
  have rhs : Q (monodromy (monodromy z)) - (tr^2-2) • Q (monodromy z) + Q z =
      (tr - (tr^2-2)) • Q (monodromy z) := by
    rw [lin]
    module
  rw [rhs] at eq
  have same : Q (monodromy (monodromy z)) = Q (monodromy z) := by
    apply smul_right_injective Plane nonresonant_trace
    dsimp only
    rw [← eq]
    module
  have hz := fixed_zero (Q (monodromy z)) ((h (monodromy z)).symm.trans same)
  rw [lin,hz,smul_zero,zero_sub,neg_eq_zero] at same
  exact same

end PlasmaLean.Circular.Construction.Flow
