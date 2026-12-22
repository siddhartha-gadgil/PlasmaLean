/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathShellEndpoints

/-! # Quadratic magnetic limit for a compact plasma region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric

open scoped ComplexConjugate

open MeasureTheory


theorem plasma_magnetic {K D : Set Space} (cp : IsCompact K) (sub : D ⊆ K)
    (md : MeasurableSet D) (J : ℝ → Space → ℝ) (Z : ℝ → Space → Space)
    (cj : ∀ x ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × Space => J p.1 p.2) (0,x))
    (cz : ∀ x ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × Space => Z p.1 p.2) (0,x))
    (one : ∀ x ∈ K, J 0 x = 1) (zero : ∀ x ∈ K, Z 0 x = 0) :
    Tendsto (fun s => (∫ x in D, J s x * ‖Z s x‖^2)/s^2) (𝓝[≠] 0)
      (𝓝 (∫ x in D, ‖deriv (fun t => Z t x) 0‖^2)) := by
  let f := Function.uncurry Z
  let j := Function.uncurry J
  let G := fun p => fderiv ℝ f p ((1,0) : ℝ × Space)
  let S := {p | ContDiffAt ℝ 1 f p ∧ ContDiffAt ℝ 1 j p}
  have tube : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr
      (((cz x hx).eventually (by simp)).and ((cj x hx).eventually (by simp)))
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior tube
  obtain ⟨r,pr,ur⟩ := nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (su (mem_singleton 0)))
  let I := closedBall (0:ℝ) r
  have sm : I ×ˢ K ⊆ S := fun _ hp => interior_subset (inc ⟨ur hp.1,sv hp.2⟩)
  have cg : ContinuousOn G (I ×ˢ K) := by
    have cd : ContinuousOn (fderiv ℝ f) (I ×ˢ K) := fun p hp =>
      ((sm hp).1.continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact cd.clm_apply continuousOn_const
  have cJ : ContinuousOn j (I ×ˢ K) := fun _ hp => (sm hp).2.continuousAt.continuousWithinAt
  have cZ : ContinuousOn f (I ×ˢ K) := fun _ hp => (sm hp).1.continuousAt.continuousWithinAt
  have d (t) (ht : t ∈ I) (x) (hx : x ∈ K) :
      HasDerivAt (fun u => Z u x) (G (t,x)) t :=
    ((sm (show (t,x) ∈ I ×ˢ K from ⟨ht,hx⟩)).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (l := f) (f := fun u : ℝ => (u,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  obtain ⟨M,bd⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn cg
  obtain ⟨N,bj⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn cJ
  have zi : (0:ℝ) ∈ I := mem_closedBall_self pr.le
  have ev : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ I :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ pr)
  have ib : IntegrableOn (fun _ : Space => N*M^2) D :=
    (continuousOn_const.integrableOn_compact cp).mono_set sub
  refine magnetic_volume (J := J) (Z := Z) (Q := fun x => deriv (fun t => Z t x) 0)
    ?_ ?_ ?_ ib
  · filter_upwards [ae_restrict_mem md] with x hx
    exact ⟨zero x (sub hx),(d 0 zi x (sub hx)).differentiableAt.hasDerivAt,
      (cj x (sub hx)).continuousAt.comp (f := fun t : ℝ => (t,x)) (by fun_prop),one x (sub hx)⟩
  · filter_upwards [ev] with s hs
    have c : ContinuousOn (fun x => (s,x)) D := (continuous_const.prodMk continuous_id).continuousOn
    have m : MapsTo (fun x => (s,x)) D (I ×ˢ K) := fun _ hx => ⟨hs,sub hx⟩
    exact (((cJ.comp c m).mul ((cZ.comp c m).norm.pow 2)).div_const (s^2)).aestronglyMeasurable md
  · filter_upwards [ev,self_mem_nhdsWithin] with s hs hn
    filter_upwards [ae_restrict_mem md] with x hx
    have lip := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (d t ht x (sub hx)).differentiableAt)
      (fun t ht => by rw [(d t ht x (sub hx)).deriv]; exact bd (t,x) ⟨ht,sub hx⟩) zi hs
    rw [zero x (sub hx),sub_zero,sub_zero] at lip
    have p : 0 < ‖s‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (show s ≠ 0 from hn))
    rw [norm_div,norm_mul,norm_pow,norm_pow,Real.norm_of_nonneg (norm_nonneg _),div_le_iff₀ p,
      mul_assoc N,← mul_pow]
    exact mul_le_mul (bj (s,x) ⟨hs,sub hx⟩) (pow_le_pow_left₀ (norm_nonneg _) lip 2)
      (sq_nonneg _) ((norm_nonneg _).trans (bj (s,x) ⟨hs,sub hx⟩))

end PlasmaLean.Circular.Construction.Flow.Persist
