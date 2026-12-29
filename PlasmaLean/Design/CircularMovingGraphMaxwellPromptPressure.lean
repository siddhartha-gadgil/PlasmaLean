/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptArea

/-! # Lower bounds at fixed pressure and peak magnetic field -/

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


variable {M N : ℝ}

/-- The cap is needed only on the lower-pressure side of each surface. -/
def capped (v : TraceVacuum l j A B D E) (H : Space → Space) (M N : ℝ) : Prop :=
  (∀ q, ‖v.G (torusMap v.R v.z q)‖ ≤ M) ∧
    ∀ q, ‖H (torusMap v.S v.w q) + v.correction.Y (torusMap v.S v.w q)‖ ≤ N

theorem jump_estimates (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (pm : 0 < μ) (dp : p₂ < p₁) (p : 0 < p₂) (m : 0 < M) (n : 0 < N)
    (b : capped v H M N) :
    sheetArea (torusMap v.R v.z) * minimumJump M (μ*(p₁-p₂)) ^ 2 ≤ first_area v ∧
    sheetArea (torusMap v.S v.w) * minimumJump N (μ*p₂) ^ 2 ≤ last_area v H := by
  obtain ⟨X,Y,e⟩ := extensions u
  rw [← e.first_area u,← e.last_area u,← u.first,← u.last]
  constructor
  · have j := mul_pos pm (sub_pos.mpr dp)
    apply surface_minimum u.reg i (boundary u.reg i e.x.continuous e.y.continuous).cj
      (minimumJump_pos m j).le
    intro q
    simp only [boundary,e.onX (first_both u q).1,e.onY (first_both u q).2,Pi.sub_apply,
      sub_sub_sub_cancel_right]
    rw [u.first]
    exact (pressure_jump j (pressure_drops u q).1 (b.1 q)).2
  have j := mul_pos pm p
  apply surface_minimum u.reg o (boundary u.reg o e.y.continuous v.correction.cy.continuous).cj
    (minimumJump_pos n j).le
  intro q
  have f := last_both u q
  have k : movedPoint Ψ o q ∈ closure (core v.S v.w) \ core v.R v.z :=
    ⟨f.1,fun w => f.2 (subset_closure w)⟩
  simp only [boundary,e.onY k,Pi.sub_apply,sub_sub]
  rw [u.last]
  exact (pressure_jump j (pressure_drops u q).2 (b.2 q)).2


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
