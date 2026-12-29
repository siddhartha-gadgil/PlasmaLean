/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptExtension

/-! # The three fields and their traces on the corrected tori -/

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

open Forms Contract
open scoped Classical
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

variable {X Y : Space → Space}

theorem Extensions.inner (a : Extensions v H X Y) :
    EqOn (v.field H-H) X (core v.R v.z) := by
  intro x hx
  rw [a.onX (subset_closure hx)]
  simp [TraceVacuum.field,hx]

theorem Extensions.shell (a : Extensions v H X Y) :
    EqOn (v.field H-H) Y (core v.S v.w \ core v.R v.z) := by
  intro x hx
  rw [a.onY ⟨subset_closure hx.1,hx.2⟩]
  simp [TraceVacuum.field,hx.2,hx.1]

theorem exterior (v : TraceVacuum l j A B D E) (H : Space → Space) :
    EqOn (v.field H-H) v.correction.Y (core v.S v.w)ᶜ := by
  intro x hx
  rw [stepped_eq,piecewise_eq_of_notMem _ _ _ (mt (@v.dom.nested x) hx),
      piecewise_eq_of_notMem _ _ _ hx]

theorem Extensions.first (a : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    Follows (v.field H-H) (boundary u.reg i a.x.continuous a.y.continuous) := by
  refine boundary_follows _ u.ref.oi _ _ u.inner v.dom.oi (first_frontier u)
    (fun _ => .of_forall fun _ p => a.inner p) ?_
  intro q
  filter_upwards [v.dom.oo.mem_nhds (v.nested (first_both u q).1)] with x hx g
  exact a.shell ⟨hx,fun w => g (subset_closure w)⟩

theorem Extensions.last (a : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    Follows (v.field H-H) (boundary u.reg o a.y.continuous v.correction.cy.continuous) := by
  refine boundary_follows _ u.ref.oo _ _ u.outer v.dom.oo (last_frontier u) ?_
    (fun _ => .of_forall fun _ p => exterior v H (fun h => p (subset_closure h)))
  intro q
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (last_both u q).2] with x hx g
  exact a.shell ⟨g,fun w => hx (subset_closure w)⟩

theorem off (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) : ∀ᵐ x, x ∈ away v := by
  rw [ae_iff]
  simp only [away,ofPred_mem_eq,mem_compl_iff,not_not,← u.first,← u.last]
  exact measure_union_null (graph_range_null ((u.reg.point_smooth i).differentiable (by norm_num)))
    (graph_range_null ((u.reg.point_smooth o).differentiable (by norm_num)))

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
