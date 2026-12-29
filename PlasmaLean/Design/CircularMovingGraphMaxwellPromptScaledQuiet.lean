/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptScale
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptWinding

/-! # The scaled winding launch has the same transverse data -/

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

open RelBackground
variable {L : ℝ} {T : State}
theorem quiet_scale (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (p : 0 < L)
    (t : ∀ᵐ x, T x = magnetic (((v.field H-H) ∘ Dilation.back L) x)) :
    ∃ R : ℝ, 0 < R ∧ (∀ q, ‖L • movedPoint Ψ i q‖ < R) ∧
      (∀ q, ‖L • movedPoint Ψ o q‖ < R) ∧
      (∀ x : Space, R ≤ ‖x‖ → WaveZone.Stationary T x 2) := by
  obtain ⟨R,h⟩ := v.dom.co.isBounded.subset_ball 0
  have f (q) := mem_ball_zero_iff.mp (h (first_both u q).2.1)
  have g (q) := mem_ball_zero_iff.mp (h (last_both u q).1)
  have j : 0 < R := (norm_nonneg _).trans_lt (f 0)
  have z {x : Space} (hx : ‖x‖ < R) : ‖L • x‖ < L*R+2 := by
    rw [norm_smul,Real.norm_of_nonneg p.le]
    linarith [mul_lt_mul_of_pos_left hx p]
  refine ⟨L*R+2,by positivity,fun q => z (f q),fun q => z (g q),?_⟩
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  intro x hx
  refine scaled_stationary v vac sub t ?_
  intro y hy
  have a : R ≤ ‖Dilation.back L y‖ := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    rw [Dilation.back,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),le_inv_mul_iff₀ p]
    linarith [norm_le_norm_sub_add x y]
  change Dilation.back L y ∈ away v
  simp only [away,mem_compl_iff,mem_union,← u.first,← u.last]
  rintro (⟨q,qy⟩|⟨q,qy⟩)
  · rw [← qy] at a
    exact (f q).not_ge a
  rw [← qy] at a
  exact (g q).not_ge a

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
