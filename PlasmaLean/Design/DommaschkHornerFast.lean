/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkBounceTaylorFast
public import PlasmaLean.Design.DommaschkVariableHorner

/-!
# Harmonic Horner runs from one kernel check

A Horner certificate `Run F x ms out` (`DommaschkVariableHorner`, and its format `⟨7, 80⟩`
original `DommaschkNativeActionModel`) stores every intermediate model and checks each step
`Matches (addModel (F.mul a x) q) v` by rational evaluation. Here the whole run is evaluated
once on packed integer numerators (`Fast.hsteps`: the rounded product `pmul`, then the exact
sum), and only the final model is compared with the published one. The intermediate models of
`Steps` are reconstructed in the proof from the exactness lemmas (`Fast.pstep_model`), so no
intermediate model needs to be stated and nothing is evaluated per step.

`run_of_check` gives `DommaschkVariableHorner.Run F x ms out` from `checkRun F x ms out = true`;
`native_run_of_check` gives `DommaschkNativeActionModel.Run x ms out` from the same check at
`⟨7, 80⟩`. A single step (the `channel_cons` checks) is `Fast.matches_of_checkStep`.

The check refuses (returns `false`) when a model is not on the grid `2^-F.bits` or has a
negative radius, when the accumulator has no coefficients, when a sum would exceed
`F.degree + 1` coefficients, or when a numerator leaves the digit range `|c| < 2^(2·bits+95)`.

**Sanity.** `run_fixture`: a two-step run at `⟨7, 80⟩`.
-/

@[expose] public section
namespace PlasmaLean.Design.DommaschkHornerFast

open Certificates.TrajectoryTaylorModel DommaschkBounceTaylor DommaschkBounceTaylor.Fast

/-- The whole Horner run `ms` at `x`, compared with the published result `out` only. -/
def checkRun (F : Format) (x : Model) : List Model → Model → Bool
  | [], out => modelBEq (constant 0) out
  | a :: qs, out =>
    let X := PM.ofModel F.bits x
    let V := hsteps F X (PM.ofModel F.bits a) qs
    X.ok && V.ok && outBEq F.bits V out

theorem steps_of_hsteps (F : Format) {X : PM} {x : IModel} (hX : Good F.bits X x) :
    ∀ {qs : List Model} {A : PM} {a : IModel} {out : Model}, Good F.bits A a →
      (hsteps F X A qs).ok = true → outBEq F.bits (hsteps F X A qs) out = true →
      DommaschkVariableHorner.Steps F (x.toModel F.bits) (a.toModel F.bits) qs out
  | [], A, a, out, hA, hok, hout => by
    simp only [hsteps] at hok hout
    rw [← outBEq_eq hout, (hA hok).2.1]
    exact .nil _
  | q :: qs, A, a, out, hA, hok, hout => by
    simp only [hsteps] at hok hout
    obtain ⟨-, -, hQ⟩ := pstep_ok (hsteps_ok hok)
    obtain ⟨q', gQ, rfl⟩ := ofModel_good hQ
    exact .cons (matches_of_eq (pstep_model F x a q'))
      (steps_of_hsteps F hX (pstep_good F hX hA gQ) hok hout)

/-- **A Horner run from one Boolean kernel fact.** -/
theorem run_of_check {F : Format} {x : Model} {ms : List Model} {out : Model}
    (h : checkRun F x ms out = true) : DommaschkVariableHorner.Run F x ms out := by
  cases ms with
  | nil => rw [← modelBEq_eq h]; exact .nil
  | cons a qs =>
    simp only [checkRun, Bool.and_eq_true] at h
    obtain ⟨⟨hX, hok⟩, hout⟩ := h
    obtain ⟨x', gX, rfl⟩ := ofModel_good hX
    obtain ⟨a', gA, rfl⟩ := ofModel_good (hsteps_ok hok)
    exact .cons (steps_of_hsteps F gX gA hok hout)

theorem native_steps {x : Model} : ∀ {a : Model} {qs : List Model} {out : Model},
    DommaschkVariableHorner.Steps ⟨7, 80⟩ x a qs out →
      DommaschkNativeActionModel.Steps x a qs out
  | _, _, _, .nil _ => .nil _
  | _, _, _, .cons c r => .cons c (native_steps r)

/-- **A `⟨7, 80⟩` Horner run of `DommaschkNativeActionModel` from one Boolean kernel fact.** -/
theorem native_run_of_check {x : Model} {ms : List Model} {out : Model}
    (h : checkRun ⟨7, 80⟩ x ms out = true) : DommaschkNativeActionModel.Run x ms out := by
  cases run_of_check h with
  | nil => exact .nil
  | cons s => exact .cons (native_steps s)

/-! ## Sanity -/

/-- `x = 1/2`, coefficients `1, 1/4, -1/2`: the run `(1·x + 1/4)·x - 1/2 = -1/8`. -/
theorem run_fixture :
    DommaschkNativeActionModel.Run (ofDyadic 80 [2 ^ 79] 0)
      [ofDyadic 80 [2 ^ 80] 0, ofDyadic 80 [2 ^ 78] 0, ofDyadic 80 [-2 ^ 79] 0]
      ⟨[-1 / 8], 0⟩ :=
  native_run_of_check (by kernel_fact)

end PlasmaLean.Design.DommaschkHornerFast
