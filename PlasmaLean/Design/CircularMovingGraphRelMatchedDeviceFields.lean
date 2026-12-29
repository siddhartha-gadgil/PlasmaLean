/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedJumpCurrent

/-! # Smooth extensions of the actual vacuum traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
namespace Mollifier
variable {I O : Set Space} {x : Space} {r R M : ℝ}
  {Y V : Space → Space} {μ : Measure Space}
open scoped Classical
variable {A B C : Space → Space} {ψ : Space → ℝ}
open MaxwellGroup Forms
variable {τ β : ℝ} (v : Device τ β)

abbrev inside (v : Device τ β) := PhaseData.core v.v.R v.v.z
abbrev outsideRegion (v : Device τ β) := PhaseData.core v.v.S v.v.w
def selfField (v : Device τ β) := v.v.field v.H - v.H

structure Extensions (v : Device τ β) (A B : Space → Space) : Prop where
  a : ContDiff ℝ 1 A
  b : ContDiff ℝ 1 B
  ka : HasCompactSupport A
  kb : HasCompactSupport B
  core : EqOn A (v.v.F-v.H) (closure (inside v))
  shell : EqOn B (v.v.G-v.H) (closure (outsideRegion v) \ inside v)

theorem extensions : ∃ A B, Extensions v A B := by
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  have inc : closure (outsideRegion v) ⊆ Ω := v.v.inside.trans (interior_subset.trans sub)
  obtain ⟨P,cp,kp,ep⟩ := cut_regular v.v.dom.ci v.v.coreVac.isOpen v.v.dom.first
    (by norm_num) v.v.coreVac.contDiffOn
  obtain ⟨Q,cq,kq,eq⟩ := cut_regular (v.v.dom.co.inter_right v.v.dom.oi.isClosed_compl)
    v.v.shellVac.isOpen v.v.dom.middle (by norm_num) v.v.shellVac.contDiffOn
  obtain ⟨Z,cz,kz,ez⟩ := cut_regular v.v.dom.co vac.isOpen inc
    (by norm_num) (vac.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
  refine ⟨P-Z,Q-Z,cp.sub cz,cq.sub cz,kp.sub kz,kq.sub kz,?_,?_⟩
  · intro x hx
    exact congrArg₂ (· - ·) (ep x hx).self_of_nhds
      (ez x (subset_closure (v.v.nested hx))).self_of_nhds
  intro x hx
  exact congrArg₂ (· - ·) (eq x hx).self_of_nhds (ez x hx.1).self_of_nhds

theorem away_ae : ∀ᵐ x, x ∈ away v.v := by
  rw [ae_iff]
  simp only [away,ofPred_mem_eq,mem_compl_iff,not_not,← v.wall.first,← v.wall.last]
  exact measure_union_null (graph_range_null ((v.wall.reg.point_smooth v.i).differentiable
    (by norm_num))) (graph_range_null ((v.wall.reg.point_smooth v.o).differentiable (by norm_num)))

theorem self_sol : Stress.WeakSolenoidal univ (selfField v) :=
  (GraphMetric.Sheet.wall_gradients v.wall).sol

theorem self_local : LocallyIntegrable (selfField v) volume := by
  obtain ⟨_,vac,sub,_⟩ := v.wall.pressure.2.2.1
  exact (step_mem v.v vac sub).locallyIntegrable (by norm_num)

variable {v}
theorem Extensions.parts (g : Extensions v A B) :
    Parts (inside v) (outsideRegion v) (selfField v) A B v.v.correction.Y := by
  obtain ⟨_,vac,sub,_⟩ := v.wall.pressure.2.2.1
  refine ⟨v.v.dom.oi,v.v.dom.oo,v.v.dom.nested,g.a,g.b,v.v.correction.cy,
    (away_ae v).mono fun _ j => (smooth_away v.v vac sub j).2,?_⟩
  filter_upwards [away_ae v] with x hx
  rw [selfField,stepped_eq]
  by_cases i : x ∈ inside v
  · refine ⟨A,?_,by rw [ite_eq_left i]⟩
    filter_upwards [v.v.dom.oi.mem_nhds i] with y hy
    exact (piecewise_eq_of_mem _ _ _ hy).trans (g.core (subset_closure hy)).symm
  have ni : x ∉ closure (inside v) := fun m =>
    hx (Or.inl (component_frontier v.v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨m,fun h => i (interior_subset h)⟩))
  by_cases o : x ∈ outsideRegion v
  · refine ⟨B,?_,by rw [ite_eq_right i,ite_eq_left o]⟩
    filter_upwards [v.v.dom.oo.mem_nhds o,isClosed_closure.isOpen_compl.mem_nhds ni] with y hy ny
    have yi : y ∉ inside v := fun m => ny (subset_closure m)
    rw [piecewise_eq_of_notMem _ _ _ yi,piecewise_eq_of_mem _ _ _ hy]
    exact (g.shell ⟨subset_closure hy,yi⟩).symm
  have no : x ∉ closure (outsideRegion v) := fun m =>
    hx (Or.inr (component_frontier v.v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨m,fun h => o (interior_subset h)⟩))
  refine ⟨v.v.correction.Y,?_,by rw [ite_eq_right i,ite_eq_right o]⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with y hy
  have ny : y ∉ outsideRegion v := fun m => hy (subset_closure m)
  rw [piecewise_eq_of_notMem _ _ _ (mt (@v.v.dom.nested y) ny),piecewise_eq_of_notMem _ _ _ ny]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
