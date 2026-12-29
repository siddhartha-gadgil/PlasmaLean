/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceFields

/-! # Ampere's equation for the two actual reference sheets -/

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
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} (v : Device τ β) {r M : ℝ}

structure Traces (v : Device τ β) where
  A : Space → Space
  B : Space → Space
  f : Space → ℝ
  g : Space → ℝ
  extension : Extensions v A B
  first : Level (innerFace v) f
  last : Level (outerFace v) g

theorem traces : Nonempty (Traces v) := by
  obtain ⟨A,B,h⟩ := extensions v
  obtain ⟨f,i⟩ := inner_level v
  obtain ⟨g,j⟩ := outer_level v
  exact ⟨A,B,f,g,h,i,j⟩

def sheets := both (innerFace v) (outerFace v)
instance finite_sheets : IsFiniteMeasure (sheets v) := both_finite _ _

variable {v}
namespace Traces
variable (u : Traces v)

def weight := twoJumps (inside v) u.f u.g u.A u.B v.v.correction.Y

theorem ampere : Ampere (selfField v) (sheets v) u.weight :=
  u.extension.parts.ampere v.v.nested u.first u.last (inner_gauss u.first) (outer_gauss u.last)

theorem measurable : Measurable u.weight :=
  Measurable.piecewise isClosed_frontier.measurableSet
    (jump_continuous u.first u.extension.a.continuous u.extension.b.continuous).measurable
    (jump_continuous u.last u.extension.b.continuous v.v.correction.cy.continuous).measurable

include u in
theorem support : ∀ᵐ y ∂sheets v, y ∈ frontier (inside v) ∪ frontier (outsideRegion v) :=
  ae_add_measure_iff.mpr ⟨u.first.support.mono fun _ h => Or.inl h,
    u.last.support.mono fun _ h => Or.inr h⟩

include u in
theorem contained : ∀ᵐ y ∂sheets v, y ∈ closure (outsideRegion v) :=
  u.support.mono fun _ h => h.elim
    (fun s => subset_closure (v.v.nested (frontier_subset_closure s))) (fun s => frontier_subset_closure s)

theorem bounded : ∃ M : ℝ, 0 < M ∧ ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ M := by
  obtain ⟨A,a⟩ := v.v.dom.co.exists_bound_of_continuousOn
    (jump_continuous u.first u.extension.a.continuous u.extension.b.continuous).continuousOn
  obtain ⟨B,b⟩ := v.v.dom.co.exists_bound_of_continuousOn
    (jump_continuous u.last u.extension.b.continuous v.v.correction.cy.continuous).continuousOn
  refine ⟨max (max 1 A) B,lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one),?_⟩
  filter_upwards [u.contained] with y hy
  by_cases e : y ∈ frontier (inside v)
  · rw [weight,twoJumps,piecewise_eq_of_mem _ _ _ e]
    exact (a y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  rw [weight,twoJumps,piecewise_eq_of_notMem _ _ _ e]
  exact (b y hy).trans (le_max_right _ _)

theorem integrable : Integrable u.weight (sheets v) := by
  obtain ⟨M,_,e⟩ := u.bounded
  exact Integrable.of_bound u.measurable.aestronglyMeasurable M e

theorem curl (p : 0 < r) (x : Space) :
    fieldCurl (smoothField r (selfField v)) x = sheetCurrent r (sheets v) u.weight x :=
  curl_field p (self_local v) u.ampere u.integrable x

theorem div (p : 0 < r) (x : Space) :
    fieldDiv (smoothField r (selfField v)) x = 0 :=
  div_field p (self_local v) (self_sol v) x

end Traces

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
