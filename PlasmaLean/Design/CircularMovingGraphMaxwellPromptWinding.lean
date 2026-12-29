/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptDevice

/-! # The coefficient involves the full launch field on both sides -/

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

/-- The two surface integrals of the squared magnetic jump. Smooth
incident fields have equal traces from the two sides. -/
def first_area (v : TraceVacuum l j A B D E) : ℝ :=
  ∫ q, faceJac (torusMap v.R v.z) q *
    ‖v.F (torusMap v.R v.z q) - v.G (torusMap v.R v.z q)‖ ^ 2 ∂cellMeasure

def last_area (v : TraceVacuum l j A B D E) (H : Space → Space) : ℝ :=
  ∫ q, faceJac (torusMap v.S v.w) q *
    ‖v.G (torusMap v.S v.w q) - (H (torusMap v.S v.w q) +
      v.correction.Y (torusMap v.S v.w q))‖ ^ 2 ∂cellMeasure

variable {X Y : Space → Space}

theorem Extensions.first_area (e : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    (boundary u.reg i e.x.continuous e.y.continuous).area = first_area v := by
  rw [Face.area,Prompt.first_area,← u.first]
  apply integral_congr_ae
  filter_upwards with q
  simp only [boundary,e.onX (first_both u q).1,e.onY (first_both u q).2,Pi.sub_apply,
    sub_sub_sub_cancel_right]

theorem Extensions.last_area (e : Extensions v H X Y) (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    (boundary u.reg o e.y.continuous v.correction.cy.continuous).area = last_area v H := by
  rw [Face.area,Prompt.last_area,← u.last]
  apply integral_congr_ae
  filter_upwards with q
  have f := last_both u q
  have j : movedPoint Ψ o q ∈ closure (core v.S v.w) \ core v.R v.z :=
    ⟨f.1,fun w => f.2 (subset_closure w)⟩
  simp only [boundary,e.onY j,Pi.sub_apply,sub_sub]

theorem winding (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {T : State} (t : ∀ᵐ x, T x = magnetic ((v.field H-H) x))
    {g : ℝ → State} (c : Continuous g) :
    Tendsto (fun s => ‖electric (forced T g s)‖ ^ 2 / 2 / s)
      (𝓝[>] 0) (𝓝 ((first_area v + last_area v H)/4)) ∧
    Tendsto (fun s => ‖induction (forced T g s) - induction T‖ ^ 2 / 2 / s)
      (𝓝[>] 0) (𝓝 ((first_area v + last_area v H)/4)) := by
  obtain ⟨X,Y,e⟩ := extensions u
  rw [← e.first_area u,← e.last_area u]
  exact (e.launch u t).both c

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
