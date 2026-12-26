/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWeakHarmonic

/-! # Far-field energy estimates for weak harmonic gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth



open Metric
variable {U : Set Space} {W : Space → Space} {R : ℝ}

private theorem mean_far (mu : MeasurableSet U) (v : gradientSpace U)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (cw : Continuous W) (ae : W =ᵐ[volume.restrict U] v.val)
    (sub : {x : Space | R < ‖x‖} ⊆ U) (e y : Space) {r : ℝ} (p : 0 < r)
    (far : R+r < ‖y‖) :
    (∫ x, U.indicator (fun z => ⟪e,v.val z⟫) x * scaled G y r x) =
      ⟪e,W y⟫ * mass := by
  let u := U.indicator (fun z => ⟪e,v.val z⟫)
  have h : WeakPoisson U u 0 := component_poisson mu v div e
  have l : LocallyIntegrable u volume := by
    have m : MemLp u 2 volume := by
      apply (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr
      exact (innerSL ℝ e).comp_memLp v.val
    exact m.locallyIntegrable (by norm_num)
  have zero : HasCompactSupport (0 : Space → ℝ) := by simp [HasCompactSupport]
  let S := {z : Space | R+r < ‖z‖}
  have op : IsOpen S := isOpen_lt continuous_const continuous_norm
  have eq : (fun z => ⟪e,W z⟫) =ᵐ[volume.restrict S] recover u 0 r := by
    apply (ae_restrict_iff' op.measurableSet).mpr
    filter_upwards [h.ae l continuous_const zero p,(ae_restrict_iff' mu).mp ae] with z hz ez sz
    have inc : closedBall z r ⊆ U := by
      intro x hx
      apply sub
      change R < ‖x‖
      change R+r < ‖z‖ at sz
      have t := norm_sub_norm_le z x
      rw [← dist_eq_norm,dist_comm] at t
      linarith [mem_closedBall.mp hx]
    have m := inc (mem_closedBall_self p.le)
    rw [← hz inc,ez m,show u z = _ from indicator_of_mem m _]
  have atY := Measure.eqOn_open_of_ae_eq eq op
    (continuous_const.inner cw).continuousOn
    (recover_regular l contDiff_const zero p).continuous.continuousOn (show y ∈ S from far)
  simp only [Newtonian.Smooth.recover,Pi.zero_apply,zero_mul,integral_zero,sub_zero] at atY
  exact ((eq_div_iff mass_pos.ne').mp atY).symm


/-- The exterior gradient is bounded by a constant times the inverse square
root of the volume scale. The constant is uniform in the direction. -/
theorem exterior_square (mu : MeasurableSet U) (v : gradientSpace U)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (cw : Continuous W) (ae : W =ᵐ[volume.restrict U] v.val)
    (pR : 0 < R) (sub : {x : Space | R < ‖x‖} ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Space, 2*R < ‖y‖ → ‖W y‖^2 * ‖y‖^3 ≤ C := by
  let V := U.indicator (fun z => v.val z)
  have mv : MemLp V 2 volume :=
    (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr (Lp.memLp v.val)
  have iv : Integrable (fun x => ‖V x‖^2) := by
    simp only [sq]
    exact mv.norm.integrable_mul mv.norm
  let E := ∫ x, ‖V x‖^2
  obtain ⟨M,b⟩ := compact_G.exists_bound_of_continuous regular_G.continuous
  refine ⟨max 1 (8*M*E/mass),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y hy
  apply le_trans _ (le_max_right _ _)
  let r := ‖y‖/2
  have p : 0 < r := by unfold r; linarith
  have far : R+r < ‖y‖ := by unfold r; linarith
  let e := W y
  let u := U.indicator (fun z => ⟪e,v.val z⟫)
  let g := scaled G y r
  have ig : Integrable g := by
    simpa [g] using scaled_integrable regular_G.continuous (fun _ => outside_G)
      (continuous_const (y := (1:ℝ))).locallyIntegrable y p
  have m : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict mu.nullMeasurableSet).mpr ((innerSL ℝ e).comp_memLp v.val)
  have iu : Integrable (fun x => u x * g x) :=
    scaled_integrable regular_G.continuous (fun _ => outside_G)
      (m.locallyIntegrable (by norm_num)) y p
  have est : (∫ x, 2 * (u x * g x)) ≤
      ∫ x, ‖e‖^2 * g x + (r⁻¹ ^ 3 * M) * ‖V x‖^2 := by
    apply integral_mono (iu.const_mul _) ((ig.const_mul _).add (iv.const_mul _))
    intro x
    have pg : 0 ≤ g x := mul_nonneg (by positivity) (nonneg_G _)
    have bg : g x ≤ r⁻¹ ^ 3 * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b _)) (by positivity)
    have t : u x = ⟪e,V x⟫ := by by_cases hx : x ∈ U <;> simp [u,V,hx]
    have s : 2 * u x ≤ ‖e‖^2 + ‖V x‖^2 := by
      rw [t]
      nlinarith [real_inner_le_norm e (V x),sq_nonneg (‖e‖ - ‖V x‖)]
    change 2 * (u x * g x) ≤ ‖e‖^2 * g x + (r⁻¹ ^ 3 * M) * ‖V x‖^2
    nlinarith [mul_le_mul_of_nonneg_right s pg,mul_le_mul_of_nonneg_right bg (sq_nonneg ‖V x‖)]
  have h : (∫ x, u x * g x) = ‖e‖^2 * mass := by
    rw [show (∫ x, u x * g x) = ⟪e,e⟫ * mass from mean_far mu v div cw ae sub e y p far,
      real_inner_self_eq_norm_sq]
  have j : (∫ x, g x) = mass := (scaled_mass G y p).trans mass_G
  rw [integral_const_mul,h,integral_add (ig.const_mul _) (iv.const_mul _),
    integral_const_mul,integral_const_mul,j] at est
  have a : ‖e‖^2 * mass ≤ r⁻¹ ^ 3 * M * E := by unfold E; linarith
  have py : 0 < ‖y‖ := by linarith
  rw [le_div_iff₀ mass_pos]
  unfold r e at a
  field_simp at a
  linarith

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
