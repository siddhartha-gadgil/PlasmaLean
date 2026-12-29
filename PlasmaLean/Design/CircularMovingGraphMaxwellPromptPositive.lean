/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptPressure

/-! # Strict positivity for the corrected winding with no supplied cap -/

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


theorem capped_exists (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) :
    ∃ M N, 0 < M ∧ 0 < N ∧ capped v H M N := by
  obtain ⟨Ω,vac,sub,_⟩ := u.pressure.2.2.1
  have inc : closure (core v.S v.w) ⊆ Ω := v.inside.trans (interior_subset.trans sub)
  obtain ⟨M,m⟩ := (v.dom.co.inter_right v.dom.oi.isClosed_compl).exists_bound_of_continuousOn
    (v.shellVac.contDiffOn.continuousOn.mono v.dom.middle)
  obtain ⟨N,n⟩ := v.dom.co.exists_bound_of_continuousOn
    ((vac.contDiffOn.continuousOn.mono inc).add v.correction.cy.continuous.continuousOn)
  refine ⟨max M 1,max N 1,lt_max_of_lt_right one_pos,lt_max_of_lt_right one_pos,?_,?_⟩
  · intro q
    rw [← u.first]
    exact (m _ (first_both u q).2).trans (le_max_left ..)
  intro q
  rw [← u.last]
  exact (n _ (last_both u q).1).trans (le_max_left ..)

theorem coefficient_pos (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (pm : 0 < μ) (dp : p₂ < p₁) (p : 0 < p₂) {L : ℝ} (l : 0 < L) :
    0 < coefficient v H L := by
  obtain ⟨M,N,m,n,h⟩ := capped_exists u
  obtain ⟨r,s⟩ := jump_estimates u pm dp p m n h
  rw [← u.first] at r
  rw [← u.last] at s
  have a := mul_pos (surface_positive u.reg i)
    (pow_pos (minimumJump_pos m (mul_pos pm (sub_pos.mpr dp))) 2)
  have b := mul_pos (surface_positive u.reg o) (pow_pos (minimumJump_pos n (mul_pos pm p)) 2)
  exact div_pos (mul_pos (pow_pos l _) (add_pos (a.trans_le r) (b.trans_le s))) (by norm_num)


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
