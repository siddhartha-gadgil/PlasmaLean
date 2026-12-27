/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStep

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Vacuum Stress PhaseData Forms CoilControl Metric
open scoped Classical

variable {l : ℝ} {K : Set Space} {n : ℕ} {j : Jet K n}
    {A B D E : AnglePoint → Space} (v : TraceVacuum l j A B D E)
    {H : Space → Space} {W : Set Space}

def away := (range (torusMap v.R v.z) ∪ range (torusMap v.S v.w))ᶜ

theorem smooth_away (vac : VacuumField W H) (sub : K ⊆ W) {x : Space}
    (hx : x ∈ away v) :
    ContDiffAt ℝ 1 (v.field H-H) x ∧ fieldCurl (v.field H-H) x = 0 := by
  have b : closure (core v.S v.w) ⊆ W := v.inside.trans (interior_subset.trans sub)
  have left {F : Space → Space} (hx : x ∈ W) (c : ContDiffAt ℝ 1 F x)
      (i : fieldCurl F x = 0) (e : v.field H =ᶠ[𝓝 x] F) :
      ContDiffAt ℝ 1 (v.field H-H) x ∧ fieldCurl (v.field H-H) x = 0 := by
    have d := c.congr_of_eventuallyEq e
    have a : ContDiffAt ℝ 1 H x := (vac.contDiffOn.contDiffAt
      (vac.isOpen.mem_nhds hx)).of_le (by norm_num)
    refine ⟨d.sub a,?_⟩
    rw [fieldCurl,fderiv_sub (d.differentiableAt one_ne_zero) (a.differentiableAt one_ne_zero),
      e.fderiv_eq,curlOp_sub,← fieldCurl,← fieldCurl,i,vac.curl_eq_zero x hx,sub_zero]
  by_cases i : x ∈ core v.R v.z
  · exact left (b (subset_closure (v.dom.nested i))) (v.coreVac.contDiffOn.contDiffAt
      (v.coreVac.isOpen.mem_nhds (v.dom.first (subset_closure i)))) (v.coreVac.curl_eq_zero x i)
      (Filter.mem_of_superset (v.dom.oi.mem_nhds i) fun y hy => piecewise_eq_of_mem _ _ _ hy)
  have ni : x ∉ closure (core v.R v.z) := fun t =>
    hx (Or.inl (component_frontier v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨t,fun h => i (interior_subset h)⟩))
  by_cases o : x ∈ core v.S v.w
  · refine left (b (subset_closure o)) (v.shellVac.contDiffOn.contDiffAt
      (v.shellVac.isOpen.mem_nhds (v.dom.middle ⟨subset_closure o,i⟩)))
      (v.shellVac.curl_eq_zero x ⟨o,ni⟩) ?_
    filter_upwards [v.dom.oo.mem_nhds o,isClosed_closure.isOpen_compl.mem_nhds ni] with y a d
    simp [TraceVacuum.field,show y ∉ core v.R v.z from fun h => d (subset_closure h),a]
  have no : x ∉ closure (core v.S v.w) := fun t =>
    hx (Or.inr (component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨t,fun h => o (interior_subset h)⟩))
  have e : v.field H-H =ᶠ[𝓝 x] v.correction.Y := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with y a
    have m : y ∉ core v.S v.w := fun h => a (subset_closure h)
    rw [stepped_eq,piecewise_eq_of_notMem _ _ _ (mt (@v.dom.nested y) m),
      piecewise_eq_of_notMem _ _ _ m]
  refine ⟨v.correction.cy.contDiffAt.congr_of_eventuallyEq e,?_⟩
  rw [fieldCurl,e.fderiv_eq]
  exact (v.correction.vacuum isClosed_closure.isOpen_compl
    (fun _ m h => m (subset_closure h))).curl_eq_zero x no

theorem stepped_stationary (vac : VacuumField W H) (sub : K ⊆ W) {u : State}
    (e : ∀ᵐ x, u x = magnetic ((v.field H-H) x))
    {a : Space} {R : ℝ} (inc : closedBall a R ⊆ away v) :
    WaveZone.Stationary u a R :=
  patch (v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed.union
    v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed).isOpen_compl inc
    (fun _ h => (smooth_away v vac sub h).1.contDiffWithinAt)
    (fun _ h => (smooth_away v vac sub (inc (ball_subset_closedBall h))).2)
    (e.mono fun _ j _ => j)

theorem stepped_initial (vac : VacuumField W H) (sub : K ⊆ W) :
    ∃ u : State, RealState u ∧ (∀ᵐ x, u x = magnetic ((v.field H-H) x)) ∧
      ∀ (a : Space) (R : ℝ), closedBall a R ⊆ away v → WaveZone.Stationary u a R := by
  have m := step_mem v vac sub
  let u := magnetic.compLp (m.toLp _)
  have e : ∀ᵐ x, u x = magnetic ((v.field H-H) x) := by
    filter_upwards [magnetic.coeFn_compLp (m.toLp _),m.coeFn_toLp] with x a b
    exact a.trans (congrArg magnetic b)
  refine ⟨u,?_,e,fun _ _ h => stepped_stationary v vac sub e h⟩
  filter_upwards [e] with x a i
  rw [a]
  fin_cases i <;> simp [magnetic]

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
