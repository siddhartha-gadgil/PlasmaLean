/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathShellEndpoints

/-! # Adiabatic bulk expansion on a bounded plasma region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

private theorem adiabatic_quadratic {γ : ℝ} (hg : 1 < γ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℝ in 𝓝 1,
      |p*(u^(1-γ)-1)/(γ-1)+p*(u-1)| ≤ C*(u-1)^2 := by
  let C := |γ*p*1^2/2| + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  have a := adiabatic hg p (J := fun s => s+1) (by simp) ((hasDerivAt_id' (0:ℝ)).add_const 1)
  have b := a.abs.eventually (gt_mem_nhds (show |γ*p*1^2/2| < C by unfold C; linarith))
  have c : Tendsto (fun u : ℝ => u-1) (𝓝 1) (𝓝 0) := by
    simpa using ((show Continuous (fun u : ℝ => u-1) by fun_prop).tendsto (1:ℝ))
  filter_upwards [c.eventually (eventually_nhdsWithin_iff.mp b)] with u hu
  by_cases e : u = 1
  · simp [e]
  have ne := sub_ne_zero.mpr e
  specialize hu ne
  simp only [sub_add_cancel,abs_div,abs_of_nonneg (sq_nonneg (u-1))] at hu
  exact (le_of_lt ((div_lt_iff₀ (sq_pos_of_ne_zero ne)).mp hu))

theorem plasma_adiabatic {K D : Set Space} (cp : IsCompact K) (sub : D ⊆ K) (md : MeasurableSet D)
    (J : ℝ → Space → ℝ)
    (reg : ∀ x ∈ K, ContDiffAt ℝ 1 (fun p : ℝ × Space => J p.1 p.2) (0,x))
    (one : ∀ x ∈ K, J 0 x = 1) {γ : ℝ} (hg : 1 < γ) (p : ℝ) :
    Tendsto (fun s => (∫ x in D, p*((J s x)^(1-γ)-1)/(γ-1)+p*(J s x-1))/s^2)
      (𝓝[≠] 0) (𝓝 (γ*p*(∫ x in D, (deriv (fun t => J t x) 0)^2)/2)) := by
  obtain ⟨C,pc,hc⟩ := adiabatic_quadratic hg p
  let f := Function.uncurry J
  let G := fun p => fderiv ℝ f p ((1,0) : ℝ × Space)
  let S := {q | ContDiffAt ℝ 1 f q ∧ 0 < f q ∧
    |p*((f q)^(1-γ)-1)/(γ-1)+p*(f q-1)| ≤ C*(f q-1)^2}
  have cover : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have cf : Tendsto f (𝓝 (0,x)) (𝓝 1) := (one x hx) ▸ (reg x hx).continuousAt.tendsto
    exact mem_interior_iff_mem_nhds.mpr (((reg x hx).eventually (by simp)).and
      (cf.eventually ((lt_mem_nhds zero_lt_one).and hc)))
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior cover
  obtain ⟨r,pr,ur⟩ := nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (su (mem_singleton 0)))
  let I := closedBall (0:ℝ) r
  have good : I ×ˢ K ⊆ S := fun _ hp => interior_subset (inc ⟨ur hp.1,sv hp.2⟩)
  have sm : ∀ p ∈ I ×ˢ K, ContDiffAt ℝ 1 f p := fun _ hp => (good hp).1
  have cg : ContinuousOn G (I ×ˢ K) := by
    have cd : ContinuousOn (fderiv ℝ f) (I ×ˢ K) := fun p hp =>
      ((sm p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact cd.clm_apply continuousOn_const
  have d (t) (ht : t ∈ I) (x) (hx : x ∈ K) :
      HasDerivAt (fun u => J u x) (G (t,x)) t :=
    ((sm (t,x) ⟨ht,hx⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (l := f) (f := fun u : ℝ => (u,x)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  obtain ⟨M,bd⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn cg
  have zi : (0:ℝ) ∈ I := mem_closedBall_self pr.le
  have ev : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ I :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ pr)
  rw [← integral_const_mul,← integral_div]
  refine adiabatic_volume hg p (bound := fun _ => C*M^2) ?_ ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem md] with x hx
    exact ⟨one x (sub hx),(d 0 zi x (sub hx)).differentiableAt.hasDerivAt⟩
  · filter_upwards [ev] with s hs
    have cj : ContinuousOn (J s) D :=
      (show ContinuousOn f (I ×ˢ K) from fun q hq => (sm q hq).continuousAt.continuousWithinAt).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,sub hx⟩)
    have pow := cj.rpow_const (p := 1-γ) (fun x hx =>
      Or.inl (show 0 < J s x from (good (a := (s,x)) ⟨hs,sub hx⟩).2.1).ne')
    exact (((continuousOn_const.mul (pow.sub continuousOn_const)).div_const _ |>.add
      (continuousOn_const.mul (cj.sub continuousOn_const))).div_const _).aestronglyMeasurable md
  · filter_upwards [ev,self_mem_nhdsWithin] with s hs hn
    filter_upwards [ae_restrict_mem md] with x hx
    have lip := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (d t ht x (sub hx)).differentiableAt)
      (fun t ht => by rw [(d t ht x (sub hx)).deriv]; exact bd (t,x) ⟨ht,sub hx⟩) zi hs
    rw [one x (sub hx),sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at lip
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) lip 2) pc
    rw [sq_abs,mul_pow,sq_abs,← mul_assoc] at le
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg s)]
    exact (div_le_iff₀ (sq_pos_of_ne_zero (show s ≠ 0 from hn))).mpr
      ((good (a := (s,x)) ⟨hs,sub hx⟩).2.2.trans le)
  · exact (continuousOn_const.integrableOn_compact cp).mono_set sub

end Persist

end PlasmaLean.Circular.Construction.Flow
