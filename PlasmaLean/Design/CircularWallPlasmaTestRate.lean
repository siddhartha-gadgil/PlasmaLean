/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaRates

/-! # Weak flux derivative in the plasma volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric

open scoped ComplexConjugate

open MeasureTheory


theorem volume_test_rate {D : Set Space} (md : MeasurableSet D) (cp : IsCompact (closure D))
    {G : ℝ × Space → ℝ} {g : Space → ℝ}
    (reg : ∀ x ∈ closure D, ContDiffAt ℝ 1 G (0,x))
    (zero : ∀ x ∈ D, G (0,x) = 0)
    (der : ∀ x ∈ D, HasDerivAt (fun t => G (t,x)) (g x) 0) :
    Tendsto (fun s => (∫ x in D, G (s,x))/s) (𝓝[≠] (0:ℝ)) (𝓝 (∫ x in D, g x)) := by
  let S := {p | ContDiffAt ℝ 1 G p}
  have tube : ({0} : Set ℝ) ×ˢ closure D ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((reg x hx).eventually (by simp))
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior tube
  obtain ⟨r,pr,ur⟩ := nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (su (mem_singleton 0)))
  let I := closedBall (0:ℝ) r
  have sm (p) (hp : p ∈ I ×ˢ closure D) : ContDiffAt ℝ 1 G p :=
    interior_subset (inc ⟨ur hp.1,sv hp.2⟩)
  have cg : ContinuousOn G (I ×ˢ closure D) := fun p hp => (sm p hp).continuousAt.continuousWithinAt
  have cd : ContinuousOn (fderiv ℝ G) (I ×ˢ closure D) := fun p hp =>
    ((sm p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M,bd⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn
    (cd.clm_apply (continuousOn_const (c := ((1:ℝ),(0:Space)))))
  have d (t) (ht : t ∈ I) (x) (hx : x ∈ D) :
      HasDerivAt (fun s => G (s,x)) (fderiv ℝ G (t,x) (1,0)) t :=
    ((sm (t,x) ⟨ht,subset_closure hx⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (l := G) (f := fun u : ℝ => (u,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have ev : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ I :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ pr)
  have ib : IntegrableOn (fun _ : Space => M) D :=
    (continuousOn_const.integrableOn_compact cp).mono_set subset_closure
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ib ?_
  · filter_upwards [ev] with s hs
    have c : ContinuousOn (fun x => (s,x)) D := (continuous_const.prodMk continuous_id).continuousOn
    exact ((cg.comp c (fun _ hx => ⟨hs,subset_closure hx⟩)).div_const s).aestronglyMeasurable md
  · filter_upwards [ev,self_mem_nhdsWithin] with s hs hn
    filter_upwards [ae_restrict_mem md] with x hx
    have lip := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (d t ht x hx).differentiableAt)
      (fun t ht => by rw [(d t ht x hx).deriv]; exact bd (t,x) ⟨ht,subset_closure hx⟩)
      (mem_closedBall_self pr.le) hs
    rw [zero x hx,sub_zero,sub_zero] at lip
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (show s ≠ 0 from hn))]
    exact lip
  · filter_upwards [ae_restrict_mem md] with x hx
    simpa only [zero_add,zero x hx,sub_zero,smul_eq_mul,← div_eq_inv_mul] using
      (der x hx).tendsto_slope_zero

theorem plasma_test_rate {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space} {Y F : Space → Space}
    (h : SmoothPath Φ) (md : MeasurableSet D) (cp : IsCompact (closure D))
    (vac : VacuumField U Y) (sub : closure D ⊆ U) (test : ClosedTest (closure D) F) :
    Tendsto (fun s => (∫ x in D, jacPath Φ s x * inner ℝ (fieldPath Φ Y s x) (F (Φ s x)))/s)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x in D, inner ℝ (deriv (fun t => fieldPath Φ Y t x) 0) (F x))) := by
  obtain ⟨V,op,inc,cf,_⟩ := test
  have c (x) (hx : x ∈ closure D) :
      ContDiffAt ℝ 1 (fun p : ℝ × Space => F (Φ p.1 p.2)) (0,x) :=
    (cf.contDiffAt (op.mem_nhds (show Φ 0 x ∈ V by rw [h.start]; exact inc hx))).comp (0,x)
      (h.forward.of_le (by norm_num)).contDiffAt
  apply volume_test_rate md cp
    (G := fun p => jacPath Φ p.1 p.2 * inner ℝ (fieldPath Φ Y p.1 p.2) (F (Φ p.1 p.2)))
  · intro x hx
    obtain ⟨cj,cz⟩ := h.rates vac x (sub hx)
    exact cj.mul (cz.inner ℝ (c x hx))
  · intro x _
    simp [(h.initial Y x).2]
  · intro x hx
    obtain ⟨cj,cz⟩ := h.rates vac x (sub (subset_closure hx))
    have ct : ContDiffAt ℝ 1 (fun t : ℝ => (t,x)) 0 := by fun_prop
    have dj : DifferentiableAt ℝ (fun t => jacPath Φ t x) 0 :=
      (cj.comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
    have dz : DifferentiableAt ℝ (fun t => fieldPath Φ Y t x) 0 :=
      (cz.comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
    have df : DifferentiableAt ℝ (fun t => F (Φ t x)) 0 :=
      ((c x (subset_closure hx)).comp (f := fun t : ℝ => (t,x)) 0 ct).differentiableAt one_ne_zero
    simpa only [(h.initial Y x).1,(h.initial Y x).2,h.start,inner_zero_left,zero_add,mul_zero,one_mul]
      using! dj.hasDerivAt.mul (dz.hasDerivAt.inner ℝ df.hasDerivAt)

end PlasmaLean.Circular.Construction.Flow.Persist
