/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularity
public import PlasmaLean.Design.CircularMovingGraphLoad

/-! # Finite order uniform estimates for translated Neumann data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace


namespace AmbientShift

open Metric
variable {E : Type*} [NormedAddCommGroup E] {L : Set Space} {a : E}

private theorem sup_continuous (A : ℝ → BoundedContinuousFunction Space E)
    (cp : IsCompact L) (c : Continuous (fun p : ℝ × Space => A p.1 p.2))
    (fix : ∀ t x, x ∉ L → A t x = a) : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε pe
  let U := {p : ℝ × Space | dist (A p.1 p.2) (A t p.2) < ε/2}
  have op : IsOpen U := isOpen_lt (c.dist ((A t).continuous.comp continuous_snd)) continuous_const
  have sub : ({t} : Set ℝ) ×ˢ L ⊆ U := by
    rintro ⟨s,x⟩ ⟨rfl : s = t,_⟩
    exact (dist_self _).trans_lt (half_pos pe)
  obtain ⟨V,W,ov,_,v,w,inc⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  obtain ⟨δ,pδ,b⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (v (mem_singleton _)))
  refine ⟨δ,pδ,fun s hs => lt_of_le_of_lt ?_ (half_lt_self pe)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos pe).le).mpr
  intro x
  by_cases hx : x ∈ L
  · exact (show dist (A s x) (A t x) < ε/2 from inc (show (s,x) ∈ V ×ˢ W from
      ⟨b hs,w hx⟩)).le
  rw [fix s x hx,fix t x hx,dist_self]
  exact (half_pos pe).le

variable [NormedSpace ℝ E] [CompleteSpace E]

private theorem sup_derivative (A B : ℝ → BoundedContinuousFunction Space E)
    (cb : Continuous B) (d : ∀ t x, HasDerivAt (fun s => A s x) (B t x) t) (t : ℝ) :
    HasDerivAt A (B t) t := by
  have eq : A = fun s => (∫ u in (0:ℝ)..s, B u) + A 0 := by
    funext s
    apply BoundedContinuousFunction.ext
    intro x
    let ev : BoundedContinuousFunction Space E →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    change A s x = ev (∫ u in (0:ℝ)..s, B u) + A 0 x
    rw [← ev.intervalIntegral_comp_comm (cb.intervalIntegrable ..),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun s => ev (B s)) (f := fun u => A u x)
        (fun u _ => d u x) ((ev.continuous.comp cb).intervalIntegrable ..),sub_add_cancel]
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable ..)
    (cb.stronglyMeasurableAtFilter _ _) cb.continuousAt).add_const _

/-- Smooth joint dependence with fixed compact support of the variation gives
smooth dependence in the uniform norm. -/
theorem finite_sup {n : ℕ} (A : ℝ → BoundedContinuousFunction Space E)
    (cp : IsCompact L) (c : ContDiff ℝ n (fun p : ℝ × Space => A p.1 p.2))
    (fix : ∀ t x, x ∉ L → A t x = a) : ContDiff ℝ n A := by
  induction n generalizing A a with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact sup_continuous A cp c.continuous fix
  | succ n ih =>
    let G := fun t x => fderiv ℝ (fun p : ℝ × Space => A p.1 p.2) (t,x) (1,0)
    have cg : ContDiff ℝ n (Function.uncurry G) :=
      (c.fderiv_right (by simp [Nat.cast_succ])).clm_apply contDiff_const
    have d (t x) : HasDerivAt (fun s => A s x) (G t x) t := by
      have h := (c.differentiable (by simp [Nat.cast_succ]) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      exact h
    have z (t x) (hx : x ∉ L) : G t x = 0 := by
      rw [← (d t x).deriv]
      simp [fix _ _ hx]
    obtain ⟨B,e⟩ := bounded_family cp cg.continuous z
    have cb : ContDiff ℝ n (fun p : ℝ × Space => B p.1 p.2) := by simp_rw [e]; exact cg
    have zb : ∀ t x, x ∉ L → B t x = 0 := fun t x hx => (e t x).trans (z t x hx)
    have da := sup_derivative A B (sup_continuous B cp cb.continuous zb)
      (fun t x => by rw [e]; exact d t x)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun t => (da t).differentiableAt,by simp,by
      rw [show deriv A = B from funext fun t => (da t).deriv]
      exact ih B cb zb⟩


/-- Jointly regular coefficient families constant off one compact set have the
same finite time regularity in supremum norm. -/
theorem regular_family {n : ℕ} {F : ℝ → Space → E}
    (cp : IsCompact L) (c : ContDiff ℝ n (Function.uncurry F))
    (fix : ∀ t x, x ∉ L → F t x = a) :
    ∃ A : ℝ → BoundedContinuousFunction Space E, ContDiff ℝ n A ∧ ∀ t x, A t x = F t x := by
  obtain ⟨A,e⟩ := bounded_family cp c.continuous fix
  refine ⟨A,finite_sup A cp ?_ (a := a) ?_,e⟩
  · simp_rw [e]
    exact c
  exact fun t x hx => (e t x).trans (fix t x hx)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
