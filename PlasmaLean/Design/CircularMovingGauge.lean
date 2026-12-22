/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMatch
public import PlasmaLean.Design.CircularPrepareData

/-! # The straight gauge for a moving pressure equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData

def flatLift : Lift := fun _ => ⟨Prod.fst,fun _ => 0,0,0⟩

theorem flat_state (t : ℂ) (v : Angles) :
    (flatLift t).state v = (v.1,0,1,0,0) := by
  simp [flatLift,Labels.state,readState,hasFDerivAt_fst.fderiv]

theorem flat_disc (r s : ℝ) : OnDisc flatLift r s := by
  refine ⟨?_,?_,differentiableOn_const _,fun v _ => by simp only [flat_state]; exact differentiableOn_const _,
    fun _ _ => differentiableOn_const _⟩
  · intro t _
    exact ⟨fun _ _ => contDiffAt_fst,fun _ _ => contDiffAt_const,
      fun _ _ => rfl,fun _ _ => rfl,by simp [flatLift],by simp [flatLift]⟩
  intro t _ _
  simp [Labels.real,flatLift,RealTrace]

abbrev MovingHam := ℂ → Angles → Angles → ℂ

def flatSetup (q : Plan) (a : ℝ) (H V : MovingHam)
    (anchor : ∀ v ∈ strip q.s, H 0 v (v.1,0) = 0 ∧ V 0 v (v.1,0) = a) : Setup q where
  a := a
  H := H
  V := V
  seed := flatLift
  start := flat_disc _ _
  J := fun t _ v _ => by rw [flat_state]
  balanced := by
    intro v hv
    rw [flat_state]
    simp [errorSize,energy,winding,(anchor v hv).1,(anchor v hv).2]

end PlasmaLean.Circular.CoilControl.Newton
