/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDomination
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Local Lipschitz regularity and derivative bounds under segment domination -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

variable {A : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] Space)} {F : ℝ × ℝ → ℝ}

theorem Dominated.local_lipschitz (h : Dominated A F) (ca : Continuous A) :
    LocallyLipschitz F := by
  intro q
  let C := ‖A q‖ + 1
  have hc : ‖A q‖ < C := lt_add_one _
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (ca.norm.continuousAt.preimage_mem_nhds (gt_mem_nhds hc))
  refine ⟨⟨C, (norm_nonneg _).trans hc.le⟩, Metric.ball q r, Metric.ball_mem_nhds q hr, ?_⟩
  have bound (x y : ℝ × ℝ) (hx : x ∈ Metric.ball q r) (hy : y ∈ Metric.ball q r) :
      F y - F x ≤ C * dist y x := by
    apply h
    intro z hz
    have hz' : ‖A z‖ < C := sub ((convex_ball q r).segment_subset hx hy hz)
    rw [dist_eq_norm]
    exact (A z).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg _))
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.dist_eq, abs_le]
  have hyx := bound x y hx hy
  rw [dist_comm] at hyx
  exact ⟨by rw [neg_le,neg_sub]; exact hyx, bound y x hy hx⟩

theorem Dominated.derivative_le (h : Dominated A F) (ca : Continuous A)
    {q : ℝ × ℝ} (df : DifferentiableAt ℝ F q) (v : ℝ × ℝ) :
    fderiv ℝ F q v ≤ ‖A q v‖ := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hm
  have c : Continuous (fun z => ‖A z v‖) := (ca.clm_apply continuous_const).norm
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.preimage_mem_nhds (gt_mem_nhds hm))
  have tend : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    have ct : ContinuousAt (fun t : ℝ => q + t • v) 0 := by fun_prop
    simpa using ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply le_of_tendsto (df.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,tend.eventually (Metric.ball_mem_nhds q hr)] with t ht hq
  have pt : 0 < t := ht
  rw [smul_eq_mul,inv_mul_le_iff₀ pt]
  apply h
  intro z hz
  have hz' : ‖A z v‖ < M := sub ((convex_ball q r).segment_subset (Metric.mem_ball_self hr) hq hz)
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg pt.le]
  exact mul_le_mul_of_nonneg_left hz'.le pt.le

theorem dominated_of_derivative (df : Differentiable ℝ F)
    (le : ∀ q v, fderiv ℝ F q v ≤ ‖A q v‖) : Dominated A F := by
  intro x y M bound
  let γ := fun t : ℝ => x + t • (y-x)
  have d (t : ℝ) : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (y-x)) t := by
    apply (df (γ t)).hasFDerivAt.comp_hasDerivAt
    simpa [γ] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have c : Continuous (F ∘ γ) := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (F ∘ γ)
    (fun t => fderiv ℝ F (γ t) (y-x)) zero_lt_one c.continuousOn (fun t _ => d t)
  have mem : γ t ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩
  have b := (le (γ t) (y-x)).trans (bound _ mem)
  rw [eq] at b
  simpa [γ] using b

end PlasmaLean.Circular.Construction.Flow
