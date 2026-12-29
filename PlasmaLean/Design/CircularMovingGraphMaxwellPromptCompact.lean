/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSupport

/-! # From a compact observation region to a resolving family -/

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

open MaxwellGroup.Kernel
variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

theorem local_observation {W : State} {C : Space → Space}
    (a : Source W C) (l : Follows C i) (r : Follows C o)
    (q : ∀ᶠ t in 𝓝[>] (0:ℝ), inner ℂ (U - free t U) U = inner ℂ (U - free t U) W) :
    ∃ A, Tests A ∧ i.Traces A ∧ o.Traces A ∧ Resolves U A := by
  classical
  have z : ∀ t : ℝ, ∃ k : MaxwellGroup.Kernel, 0 < t →
      k.UnitAt (t^2) ∧ ‖W - k.blend W‖ ≤ t := by
    intro t
    by_cases h : 0 < t
    · obtain ⟨k,b,c⟩ := choose W h
      exact ⟨k,fun _ => ⟨b,c⟩⟩
    exact ⟨regularizer (one_pos : (0:ℝ) < 1),fun p => (h p).elim⟩
  choose k h using z
  have p (t : ℝ) (pt : 0 < t) := (h t pt).1
  refine ⟨measured k W,a.tests p,measured_faces a.state p l,measured_faces a.state p r,?_⟩
  filter_upwards [short_time,q] with t ht e
  exact ⟨(k t).blend W,W,probe_eq a.state (k t),(h t ht.1).2,e⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
