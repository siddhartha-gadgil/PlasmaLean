/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE
public import Mathlib.Analysis.Calculus.MeanValue

/-! # One-sided comparison along a constant flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F G : ℝ × ℝ → ℝ}

theorem dominated_along (ca : Continuous A) (h : Dominated A F) (dg : Differentiable ℝ G)
    (V : ℝ × ℝ) {δ : ℝ} (bd : ∀ x, ‖A x V‖ ≤ fderiv ℝ G x V + δ)
    (q : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F (q+s • V) - G (q+s • V) ≤ F q - G q + s*δ := by
  let p := fun t : ℝ => q+t • V
  let B := fun t : ℝ => F q - G q + t*δ + G (p t)
  have cp : Continuous p := by unfold p; fun_prop
  have cf := (h.local_lipschitz ca).continuous.comp cp
  have db (t) : HasDerivAt B (fderiv ℝ G (p t) V + δ) t := by
    have d : HasDerivAt p V t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const V).const_add q)
    have eg := (dg (p t)).hasFDerivAt.comp_hasDerivAt t d
    simpa [B,add_comm δ] using! ((((hasDerivAt_id' t).mul_const δ).const_add (F q - G q)).add eg)
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun t => (db t).continuousAt
  rw [sub_le_iff_le_add]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (a := 0) (b := s)
    (B' := fun t => fderiv ℝ G (p t) V + δ) cf.continuousOn (by simp [B,p]) cb.continuousOn
    (fun t _ => (db t).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hs)
  intro t _ r hr
  obtain ⟨M,hm,mr⟩ := exists_between ((bd (p t)).trans_lt hr)
  have c : Continuous (fun z => ‖A z V‖) := (ca.clm_apply continuous_const).norm
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.preimage_mem_nhds (gt_mem_nhds hm))
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    (cp.continuousWithinAt (s := Ioi t)).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds (p t) ep)] with u hu hp
  have pos : 0 < u-t := sub_pos.mpr hu
  rw [slope_def_field,div_lt_iff₀ pos,mul_comm]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left mr pos)
  apply h
  intro z hz
  have hz' : ‖A z V‖ < M :=
    sub ((convex_ball (p t) ε).segment_subset (Metric.mem_ball_self ep) hp hz)
  have e : p u - p t = (u-t) • V := by simp [p,sub_smul]
  rw [e,map_smul,norm_smul,Real.norm_of_nonneg pos.le]
  exact mul_le_mul_of_nonneg_left hz'.le pos.le

end PlasmaLean.Circular.Construction.Flow
