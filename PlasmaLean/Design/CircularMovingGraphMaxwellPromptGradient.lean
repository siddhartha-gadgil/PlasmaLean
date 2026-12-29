/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSides

/-! # Both interface measures in the weak gradient of the launch -/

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

theorem Extensions.layers (a : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    ∀ᵐ x, ∃ Z, v.field H - H =ᶠ[𝓝 x] Z ∧
      (if x ∈ core v.R v.z then Z = X else
       if x ∈ core v.S v.w then Z = Y else Z = v.correction.Y) := by
  filter_upwards [off u] with x hx
  by_cases h : x ∈ core v.R v.z
  · refine ⟨X,?_,by rw [ite_eq_left h]⟩
    filter_upwards [v.dom.oi.mem_nhds h] with y hy
    exact a.inner hy
  have ni : x ∉ closure (core v.R v.z) := fun m =>
    hx (Or.inl (component_frontier v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨m,fun w => h (interior_subset w)⟩))
  by_cases b : x ∈ core v.S v.w
  · refine ⟨Y,?_,by rw [ite_eq_right h,ite_eq_left b]⟩
    filter_upwards [v.dom.oo.mem_nhds b,isClosed_closure.isOpen_compl.mem_nhds ni] with y hy ny
    exact a.shell ⟨hy,fun w => ny (subset_closure w)⟩
  have no : x ∉ closure (core v.S v.w) := fun m =>
    hx (Or.inr (component_frontier v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
      ⟨m,fun w => b (interior_subset w)⟩))
  refine ⟨v.correction.Y,?_,by rw [ite_eq_right h,ite_eq_right b]⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with y hy
  exact exterior v H (fun w => hy (subset_closure w))

theorem Extensions.gradients (e : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    Gradients (v.field H-H) (movedPoint Ψ i) (movedPoint Ψ o)
      (directionalJump Ψ i X Y) (directionalJump Ψ o Y v.correction.Y) := by
  intro θ T ct kt
  obtain ⟨a,b⟩ := directional_telescope v.dom.oi v.dom.oo v.dom.nested
    e.x e.y v.correction.cy ct kt θ (e.layers u)
  have r := directional_gauss u.reg o u.ref.oo (u.ref.dom.nested u.axis) u.ref.dom.co
    e.y v.correction.cy ct θ
  have s := directional_gauss u.reg i u.ref.oi u.axis u.ref.dom.ci e.x e.y ct θ
  rw [u.outer] at r
  rw [u.inner] at s
  exact ⟨a,b.trans (congrArg₂ (· + ·) r s)⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
