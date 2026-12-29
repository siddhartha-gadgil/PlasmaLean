/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptGradient

/-! # The corrected winding meets the launch hypotheses -/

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

theorem quiet (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {T : State} (t : ∀ᵐ x, T x = magnetic ((v.field H-H) x)) :
    ∃ R : ℝ, 0 < R ∧ (∀ q, ‖movedPoint Ψ i q‖ < R) ∧ (∀ q, ‖movedPoint Ψ o q‖ < R) ∧
      (∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary T x 2) := by
  obtain ⟨R,h⟩ := v.dom.co.isBounded.subset_ball 0
  have f (q) := mem_ball_zero_iff.mp (h (first_both u q).2.1)
  have g (q) := mem_ball_zero_iff.mp (h (last_both u q).1)
  refine ⟨R+2,by linarith [(norm_nonneg _).trans_lt (f 0)],fun q => by linarith [f q],
    fun q => by linarith [g q],?_⟩
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  intro x hx
  refine stepped_stationary v vac sub t ?_
  intro y hy
  have a : R ≤ ‖y‖ := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add x y]
  simp only [away,mem_compl_iff,mem_union,← u.first,← u.last]
  rintro (⟨q,rfl⟩|⟨q,rfl⟩)
  · exact (f q).not_ge a
  exact (g q).not_ge a

theorem Extensions.launch {X Y : Space → Space} (e : Extensions v H X Y)
    (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    {T : State} (t : ∀ᵐ x, T x = magnetic ((v.field H-H) x)) :
    Launch T (v.field H-H) (boundary u.reg i e.x.continuous e.y.continuous)
      (boundary u.reg o e.y.continuous v.correction.cy.continuous) := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  obtain ⟨T',_,t',_,d⟩ :=
    (coil_initial v vac sub ej i u.ref.oi Ψ (fun q => congrFun u.first q) u.inner).2
  have w : T = T' := by
    apply Lp.ext
    filter_upwards [t,t'] with x p q
    exact p.trans q.symm
  subst T'
  exact ⟨⟨t,d,step_mem v vac sub,(wall_gradients u).bulk,e.gradients u⟩,e.first u,
    e.last u,(off u).mono fun _ a => (smooth_away v vac sub a).1.continuousAt,quiet u t⟩

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
