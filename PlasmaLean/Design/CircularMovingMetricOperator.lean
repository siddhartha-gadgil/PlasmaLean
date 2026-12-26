/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShiftMetric
public import PlasmaLean.Design.CircularMovingMultiplier

/-! # Smooth compression of the metric to the gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

open MeasureTheory
open scoped RealInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] {L : Set Space} {a : E}

/-- A continuous coefficient that is constant outside a fixed compact set is bounded. -/
theorem bounded_family {F : ℝ → Space → E} (cp : IsCompact L)
    (c : Continuous (Function.uncurry F)) (fix : ∀ t x, x ∉ L → F t x = a) :
    ∃ A : ℝ → BoundedContinuousFunction Space E, ∀ t x, A t x = F t x := by
  have h (t : ℝ) : ∃ A : BoundedContinuousFunction Space E, ∀ x, A x = F t x := by
    have ct : Continuous (F t) := c.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn ct.continuousOn
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ ct (max M ‖a‖) ?_,fun _ => rfl⟩
    intro x
    by_cases hx : x ∈ L
    · exact (b x hx).trans (le_max_left _ _)
    rw [fix _ _ hx]
    exact le_max_right _ _
  exact Classical.axiomOfChoice h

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
theorem smooth_sup (A : ℝ → BoundedContinuousFunction Space E)
    (cp : IsCompact L) (c : ContDiff ℝ ∞ (fun p : ℝ × Space => A p.1 p.2))
    (fix : ∀ t x, x ∉ L → A t x = a) : ContDiff ℝ ∞ A := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing A a with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact sup_continuous A cp c.continuous fix
  | succ n ih =>
    let G := fun t x => fderiv ℝ (fun p : ℝ × Space => A p.1 p.2) (t,x) (1,0)
    have cg : ContDiff ℝ ∞ (Function.uncurry G) :=
      (c.fderiv_right (by simp)).clm_apply contDiff_const
    have d (t x) : HasDerivAt (fun s => A s x) (G t x) t := by
      have h := (c.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
      exact h
    have z (t x) (hx : x ∉ L) : G t x = 0 := by
      rw [← (d t x).deriv]
      simp [fix _ _ hx]
    obtain ⟨B,e⟩ := bounded_family cp cg.continuous z
    have cb : ContDiff ℝ ∞ (fun p : ℝ × Space => B p.1 p.2) := by simp_rw [e]; exact cg
    have zb : ∀ t x, x ∉ L → B t x = 0 := fun t x hx => (e t x).trans (z t x hx)
    have da := sup_derivative A B (sup_continuous B cp cb.continuous zb)
      (fun t x => by rw [e]; exact d t x)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun t => (da t).differentiableAt,by simp,by
      rw [show deriv A = B from funext fun t => (da t).deriv]
      exact ih B cb zb⟩

end
namespace AmbientShift

open scoped ShapeCoefficient
variable (P : AmbientShift)

theorem metric_bounded :
    ∃ A : ℝ → ShapeCoefficient, ∀ t x, A t x = P.metric t x := by
  obtain ⟨L,cp,fix⟩ := P.metric_compact
  exact bounded_family cp P.metric_smooth.continuous fix

/-- The ambient tensor as a bounded continuous matrix field. -/
def metricField : ℝ → ShapeCoefficient := P.metric_bounded.choose

theorem metricField_apply (t : ℝ) (x : Space) : P.metricField t x = P.metric t x :=
  P.metric_bounded.choose_spec t x

/-- The uniform operator norm sees all time derivatives of the metric field. -/
theorem metricField_smooth : ContDiff ℝ ∞ P.metricField := by
  obtain ⟨L,cp,fix⟩ := P.metric_compact
  refine smooth_sup P.metricField cp ?_ (a := ContinuousLinearMap.id ℝ Space) ?_
  · simp_rw [P.metricField_apply]
    exact P.metric_smooth
  exact fun t x hx => (P.metricField_apply t x).trans (fix t x hx)

variable (U : Set Space)

/-- Restrict a metric multiplier to the closed gradient space and project its
output back onto that space. -/
def metricOperator (t : ℝ) : gradientSpace U →L[ℝ] gradientSpace U :=
  (gradientSpace U).orthogonalProjectionOnto.comp
    ((multiplier U (P.metricField t)).comp (gradientSpace U).subtypeL)

/-- Smooth dependence holds in operator norm on the fixed energy space. -/
theorem metricOperator_smooth : ContDiff ℝ ∞ (P.metricOperator U) :=
  contDiff_const.clm_comp (((multiplier U).contDiff.comp P.metricField_smooth).clm_comp
    contDiff_const)

/-- Compression leaves the weak pairing against another gradient unchanged. -/
theorem metricOperator_pair (t : ℝ) (u v : gradientSpace U) :
    ⟪P.metricOperator U t u,v⟫ = ∫ x in U, ⟪P.metric t x (u.val x),v.val x⟫ := by
  change ⟪(gradientSpace U).orthogonalProjectionOnto
    (multiplier U (P.metricField t) u.val),v⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply (P.metricField t) u.val] with x hx
  rw [hx,P.metricField_apply]

/-- The reference metric induces the identity on gradients. -/
theorem metricOperator_zero :
    P.metricOperator U 0 = ContinuousLinearMap.id ℝ (gradientSpace U) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [P.metricOperator_pair]
  simp only [P.metric_zero,ContinuousLinearMap.id_apply]
  exact (L2.inner_def u.val v.val).symm

/-- The reference operator is invertible, as required by the translated Neumann formula. -/
theorem metricOperator_invertible : (P.metricOperator U 0).IsInvertible := by
  rw [P.metricOperator_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ (gradientSpace U),rfl⟩

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
