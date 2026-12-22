/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMinimumBulkLimit

/-! # Strong convergence of shell difference quotients -/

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

theorem strong_slope {D : Set Space} (cp : IsCompact D) (F : ℝ → Space → Space)
    (reg : ∀ x ∈ D, ContDiffAt ℝ 1 (fun p : ℝ × Space => F p.1 p.2) (0,x))
    (zero : ∀ x ∈ D, F 0 x = 0) :
    ∃ (b : ℝ → ShellL2 D) (b₀ : ShellL2 D), Tendsto b (𝓝[≠] 0) (𝓝 b₀) ∧
      ⇑b₀ =ᵐ[volume.restrict D] (fun x => deriv (fun t => F t x) 0) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℝ), ⇑(b s) =ᵐ[volume.restrict D] s⁻¹ • F s := by
  classical
  let f := Function.uncurry F
  let G := fun p => fderiv ℝ f p ((1,0) : ℝ × Space)
  let S := {p | ContDiffAt ℝ 1 f p}
  have sub : ({0} : Set ℝ) ×ˢ D ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((reg x hx).eventually (by simp))
  obtain ⟨U,V,ou,_,su,sv,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior sub
  obtain ⟨r,pr,ur⟩ := nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (su (mem_singleton 0)))
  let I := closedBall (0:ℝ) r
  have sm : ∀ p ∈ I ×ˢ D, ContDiffAt ℝ 1 f p :=
    fun _ hp => interior_subset (inc ⟨ur hp.1,sv hp.2⟩)
  have cg : ContinuousOn G (I ×ˢ D) := by
    have cd : ContinuousOn (fderiv ℝ f) (I ×ˢ D) := fun p hp =>
      ((sm p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact cd.clm_apply continuousOn_const
  have d (t) (ht : t ∈ I) (x) (hx : x ∈ D) :
      HasDerivAt (fun u => F u x) (G (t,x)) t :=
    ((sm (t,x) ⟨ht,hx⟩).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (l := f) (f := fun u : ℝ => (u,x)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  obtain ⟨M,bd⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn cg
  have zi : (0:ℝ) ∈ I := mem_closedBall_self pr.le
  let g := fun x => G (0,x)
  have c0 : ContinuousOn g D := cg.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨zi,hx⟩)
  have cs (s) (hs : s ∈ I) : ContinuousOn (s⁻¹ • F s) D :=
    ((show ContinuousOn f (I ×ˢ D) from fun p hp =>
      (sm p hp).continuousAt.continuousWithinAt).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hs,hx⟩)).const_smul _
  let b₀ := (shell_mem cp c0).toLp g
  let b := fun s => if hs : s ∈ I then (shell_mem cp (cs s hs)).toLp (s⁻¹ • F s) else b₀
  have ev : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ I :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ pr)
  have eb : ∀ᶠ s in 𝓝[≠] (0:ℝ), ⇑(b s) =ᵐ[volume.restrict D] s⁻¹ • F s := by
    filter_upwards [ev] with s hs
    simpa only [b,dite_eq_left hs] using (shell_mem cp (cs s hs)).coeFn_toLp
  have e0 : ⇑b₀ =ᵐ[volume.restrict D] g := (shell_mem cp c0).coeFn_toLp
  refine ⟨b,b₀,?_,?_,eb⟩
  case refine_2 =>
    filter_upwards [e0,ae_restrict_mem cp.measurableSet] with x he hx
    exact he.trans (d 0 zi x hx).deriv.symm
  let H := fun (s : ℝ) (x : Space) => ‖s⁻¹ • F s x - g x‖^2
  have cv : Tendsto (fun s => ∫ x in D, H s x) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have ib : Integrable (fun _ : Space => (M+M)^2) (volume.restrict D) :=
      continuousOn_const.integrableOn_compact cp
    conv_rhs => rw [← integral_zero Space ℝ (μ := volume.restrict D)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ib ?_
    · filter_upwards [ev] with s hs
      exact (((cs s hs).sub c0).norm.pow 2).aestronglyMeasurable cp.measurableSet
    · filter_upwards [ev,self_mem_nhdsWithin] with s hs hn
      filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
      have lip := (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (d t ht x hx).differentiableAt)
        (fun t ht => by rw [(d t ht x hx).deriv]; exact bd (t,x) ⟨ht,hx⟩) zi hs
      rw [zero x hx,sub_zero,sub_zero] at lip
      have e : ‖s⁻¹ • F s x‖ ≤ M := by
        rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (show s ≠ 0 from hn)),mul_comm]
        exact lip
      unfold H
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add e (bd (0,x) ⟨zi,hx⟩))) 2
    · filter_upwards [ae_restrict_mem cp.measurableSet] with x hx
      simpa only [zero x hx,zero_add,sub_zero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),g,H]
        using (((d 0 zi x hx).tendsto_slope_zero.sub_const (G (0,x))).norm.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have cv' := cv.sqrt
  rw [Real.sqrt_zero] at cv'
  apply cv'.congr'
  filter_upwards [eb] with s es
  have eq : (∫ x in D, H s x) = ‖b s - b₀‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (b s) b₀,es,e0] with x ex ey ez
    simp only [H,real_inner_self_eq_norm_sq,ex,Pi.sub_apply,ey,ez,Pi.smul_apply]
  exact (congrArg Real.sqrt eq).trans (Real.sqrt_sq (norm_nonneg _))

end Persist

end PlasmaLean.Circular.Construction.Flow
