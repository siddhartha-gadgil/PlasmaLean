/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermPatch
public import PlasmaLean.Design.CircularGermJet

/-! # A local complex patch for a real analytic angular function -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Metric
open scoped NNReal ENNReal

theorem local_analytic_patch {h : Label} {x : ℝ × ℝ} (ha : AnalyticAt ℝ h x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F, Patch h x r F ∧ AnalyticAt ℂ F (embedPoint x) := by
  obtain ⟨p,R,hp⟩ := ha
  obtain ⟨r,hr,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have pr := ENNReal.coe_pos.mp hr
  obtain ⟨C,_,bound⟩ := p.norm_mul_pow_le_of_lt_radius (lt.trans_le hp.r_le)
  let q : FormalMultilinearSeries ℂ Angles ℂ := fun n => liftJet (p n)
  have rad : ((r/2 : ℝ≥0) : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_bound C
    intro n
    calc
      _ ≤ (2^n * ‖p n‖) * ((r/2 : ℝ≥0) : ℝ)^n :=
        mul_le_mul_of_nonneg_right (liftJet_norm (p n)) (by positivity)
      _ = ‖p n‖ * (r:ℝ)^n := by
        push_cast
        rw [div_pow]
        field_simp
      _ ≤ C := bound n
  have zero : HasFPowerSeriesOnBall q.sum q 0 ((r/2 : ℝ≥0) : ℝ≥0∞) := by
    refine ⟨rad, by positivity, fun {y} hy => ?_⟩
    rw [zero_add]
    exact q.hasSum (eball_subset_eball rad hy)
  have trans := zero.comp_sub (embedPoint x)
  rw [zero_add] at trans
  refine ⟨((r/2 : ℝ≥0) : ℝ), by positivity, fun z => q.sum (z-embedPoint x),⟨?_,?_⟩,trans.analyticAt⟩
  · intro z hz
    exact (trans.analyticAt_of_mem (by rw [eball_coe]; exact hz)).differentiableAt
  · intro y hy
    have mem : y-x ∈ eball 0 R := by
      apply eball_subset_eball lt.le
      rw [eball_coe,mem_ball,dist_zero_right,← dist_eq_norm]
      rw [mem_ball,embed_dist] at hy
      exact hy.trans_le (by push_cast; exact half_le_self r.coe_nonneg)
    have sum := Complex.ofRealCLM.hasSum (hp.hasSum mem)
    rw [add_sub_cancel] at sum
    rw [← embed_sub]
    simpa only [FormalMultilinearSeries.sum,q,liftJet_diag,Complex.ofRealCLM_apply] using sum.tsum_eq

theorem local_patch {h : Label} {x : ℝ × ℝ} (ha : AnalyticAt ℝ h x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F, Patch h x r F := by
  obtain ⟨r,hr,F,p,_⟩ := local_analytic_patch ha
  exact ⟨r,hr,F,p⟩

end PlasmaLean.Circular.CoilControl.Newton
