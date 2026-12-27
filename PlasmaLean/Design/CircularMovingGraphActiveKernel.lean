/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActive
public import PlasmaLean.Design.CircularMovingGraphShiftCompletion

/-! # Traces that vanish on the kernel of the kinetic embedding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {J : X →ₗ[ℝ] Y} {Q : QuadraticForm ℝ X} {c : ℝ} (s : ShiftCompletion J Q c)
  (f : s.V →L[ℝ] ℂ)
  (est : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x, ‖f (s.i x)‖^2 ≤ ε*‖s.i x‖^2 + C*‖J x‖^2)

include est

/-- Infinitesimal form control eliminates all traces of zero-mass states. -/
theorem kernel_zero (z : s.V) (hz : s.j z = 0) : f z = 0 := by
  have bd (ε : ℝ) (p : 0 < ε) : ‖f z‖^2 ≤ ε*‖z‖^2 := by
    obtain ⟨C,_,h⟩ := est ε p
    have a : ‖f z‖^2 ≤ ε*‖z‖^2 + C*‖s.j z‖^2 := by
      refine s.dense.induction_on z (p := fun w => ‖f w‖^2 ≤ ε*‖w‖^2 + C*‖s.j w‖^2)
        (isClosed_le (by fun_prop) (by fun_prop)) ?_
      intro x
      rw [s.lift]
      exact h x
    simpa [hz] using a
  by_contra ne
  have pos : 0 < ‖f z‖^2 := by positivity
  have b := bd (‖f z‖^2 / (‖z‖^2+1)) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at b
  linarith

/-- The active projection preserves the full complex trace. -/
theorem project_eq (x : X) : f (project s.j (s.i x)).val = f (s.i x) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply kernel_zero s f est
  rw [map_sub,sub_eq_zero]
  exact same_mass s.j (s.i x)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active
