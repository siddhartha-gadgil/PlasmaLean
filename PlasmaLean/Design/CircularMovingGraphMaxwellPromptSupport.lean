/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptMeasured

/-! # Uniform compact support of the regularized magnetic observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open MaxwellGroup.Kernel Bath.Burn.Rel.Flight.Species
variable {W : State} {C : Space → Space} {k : ℝ → MaxwellGroup.Kernel}

/-- A bounded field with compact spatial support and one-sided limits
at the two sheet locations. -/
structure Source (W : State) (C : Space → Space) : Prop where
  state : ∀ᵐ x, W x = magnetic (C x)
  regular : ∀ᵐ x, ContinuousAt C x
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x, ‖C x‖ ≤ M
  radius : ∃ R : ℝ, ∀ x : Space, R ≤ ‖x‖ → C x = 0

theorem Source.zero (a : Source W C)
    (p : ∀ t : ℝ, 0 < t → (k t).UnitAt (t^2)) :
    ∃ R : ℝ, ∀ t : ℝ, 0 < t → ∀ x : Space, R + t^2 ≤ ‖x‖ → measured k W t x = 0 := by
  obtain ⟨R,h⟩ := a.radius
  refine ⟨R,fun t ht x hx => ?_⟩
  rw [← norm_le_zero_iff,← sub_zero (measured k W t x)]
  refine probe_close a.state (p t ht) ?_
  filter_upwards with y hy
  have r : R ≤ ‖y‖ := by linarith [norm_le_norm_sub_add x y]
  simp [h y r]

theorem Source.tests (a : Source W C) (p : ∀ t : ℝ, 0 < t → (k t).UnitAt (t^2)) :
    Tests (measured k W) := by
  obtain ⟨R,h⟩ := a.zero p
  obtain ⟨M,q,v⟩ := a.bound
  refine ⟨fun t _ => readB.contDiff.comp ((k t).observe_smooth W),?_,
    ⟨R+1,M,q,?_⟩,measured_regular a.state p a.regular⟩
  · intro t pt
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+t^2))
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun l => hx (h t pt x l))
  intro t ht x
  constructor
  · rw [← sub_zero (measured k W t x)]
    exact probe_close a.state (p t ht.1)
      (v.mono fun y hy _ => by rwa [sub_zero])
  intro l
  exact h t ht.1 x ((add_le_add_right (by nlinarith [ht.1,ht.2] : t^2 ≤ 1) _).trans l)

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
