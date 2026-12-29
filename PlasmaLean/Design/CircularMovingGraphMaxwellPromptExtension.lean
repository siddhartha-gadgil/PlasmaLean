/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptBoundary
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptLaunch
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorClear

/-! # Smooth representatives on the three sides of the pressure interfaces -/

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

/-- A choice of smooth extensions. Only the values on the indicated
sets enter the launch theorem. -/
structure Extensions (v : TraceVacuum l j A B D E) (H : Space → Space)
    (X Y : Space → Space) : Prop where
  x : ContDiff ℝ 1 X
  y : ContDiff ℝ 1 Y
  onX : EqOn X (v.F - H) (closure (core v.R v.z))
  onY : EqOn Y (v.G - H) (closure (core v.S v.w) \ core v.R v.z)

theorem extensions (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    ∃ X Y, Extensions v H X Y := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (core v.S v.w) ⊆ Ω := v.inside.trans (interior_subset.trans sub)
  obtain ⟨P,cp,_,ep⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  obtain ⟨Q,cq,_,eq⟩ := cut_regular (v.dom.co.inter_right v.dom.oi.isClosed_compl)
    v.shellVac.isOpen v.dom.middle (by norm_num) v.shellVac.contDiffOn
  obtain ⟨R,cr,_,er⟩ := cut_regular v.dom.co vac.isOpen inc
    (by norm_num) (vac.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num))
  refine ⟨P-R,Q-R,cp.sub cr,cq.sub cr,fun x hx => ?_,fun x hx => ?_⟩
  · simp only [Pi.sub_apply,(ep x hx).self_of_nhds,(er x (closure_mono v.dom.nested hx)).self_of_nhds]
  simp only [Pi.sub_apply,(eq x hx).self_of_nhds,(er x hx.1).self_of_nhds]

theorem first_frontier (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    movedPoint Ψ i q ∈ frontier (core v.R v.z) := by
  rw [← u.inner]
  exact PlanarCap.surface_sub i u.ref.oi Ψ (mem_range_self _)

theorem last_frontier (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    movedPoint Ψ o q ∈ frontier (core v.S v.w) := by
  rw [← u.outer]
  exact PlanarCap.surface_sub o u.ref.oo Ψ (mem_range_self _)

theorem first_both (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    movedPoint Ψ i q ∈ closure (core v.R v.z) ∧
    movedPoint Ψ i q ∈ closure (core v.S v.w) \ core v.R v.z := by
  have h := first_frontier u q
  rw [v.dom.oi.frontier_eq] at h
  exact ⟨h.1,closure_mono v.dom.nested h.1,h.2⟩

theorem last_both (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    movedPoint Ψ o q ∈ closure (core v.S v.w) ∧
    movedPoint Ψ o q ∉ closure (core v.R v.z) := by
  have h := last_frontier u q
  rw [v.dom.oo.frontier_eq] at h
  exact ⟨h.1,fun l => h.2 (v.nested l)⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
