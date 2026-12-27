/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveDynamics

/-! # Potential energy on the effective domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active

open Set
open scoped RealInnerProductSpace


variable {X Y : Type} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {J : X →ₗ[ℝ] Y} {Q : QuadraticForm ℝ X} {c : ℝ} (s : ShiftCompletion J Q c)


def potential (u : Domain s.j) := ‖u‖^2 - c*‖s.j u.val‖^2

omit [CompleteSpace Y] in
theorem split (x : X) :
    Q x = potential s (project s.j (s.i x)) +
      ‖s.i x - (project s.j (s.i x)).val‖^2 := by
  have h : s.j (project s.j (s.i x)).val = s.j (s.i x) := same_mass s.j (s.i x)
  have e := closest s.j (s.i x) _ h.symm
  rw [s.norm_sq] at e
  unfold potential
  rw [h,s.lift]
  linarith only [e]

omit [CompleteSpace Y] in
theorem sign : (∀ u, 0 ≤ potential s u) ↔ ∀ x, 0 ≤ Q x := by
  constructor
  · intro h x
    rw [split s x]
    exact add_nonneg (h _) (sq_nonneg _)
  intro h u
  have b : IsClosed {z : s.V | 0 ≤ ‖z‖^2 - c*‖s.j z‖^2} :=
    isClosed_le continuous_const (by fun_prop)
  have sub : range s.i ⊆ {z : s.V | 0 ≤ ‖z‖^2 - c*‖s.j z‖^2} := by
    rintro _ ⟨x,rfl⟩
    simp only [mem_ofPred_eq,s.norm_sq,s.lift,add_sub_cancel_right,h x]
  exact closure_minimal sub b (s.dense u.val)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Active
