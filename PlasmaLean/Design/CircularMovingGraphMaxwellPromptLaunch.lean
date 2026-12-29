/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptRegion

/-! # The equal energy slopes without an approximation hypothesis -/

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

variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

/-- Physical-space assumptions for a piecewise magnetic launch.
Only the far exterior is required to be locally stationary here. -/
structure Launch (U : State) (B : Space → Space) (i o : Face) : Prop
    extends Data U B i o where
  first : Follows B i
  last : Follows B o
  regular : ∀ᵐ x, ContinuousAt B x
  finite : ∃ R : ℝ, 0 < R ∧ (∀ q, ‖i.F q‖ < R) ∧ (∀ q, ‖o.F q‖ < R) ∧
    (∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary U x 2)

theorem Launch.resolved (s : Launch U B i o) :
    ∃ A, Tests A ∧ i.Traces A ∧ o.Traces A ∧ Resolves U A := by
  obtain ⟨R,p,f,g,z⟩ := s.finite
  exact s.toData.compact s.first s.last s.regular p f g z

theorem Launch.both (s : Launch U B i o) {g : ℝ → State} (c : Continuous g) :
    Tendsto (fun t => ‖electric (forced U g t)‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 ((i.area+o.area)/4)) ∧
    Tendsto (fun t => ‖induction (forced U g t) - induction U‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 ((i.area+o.area)/4)) := by
  obtain ⟨_,a,l,r,h⟩ := s.resolved
  exact s.toData.both a l r h c

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
