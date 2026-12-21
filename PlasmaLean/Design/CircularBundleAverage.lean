/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleDisk

/-! # Shrinking conductor disks recover the central loop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory Metric

variable {R ρ : ℝ}

theorem disk_radius_pos (h : ρ < R) {p : DiskPoint} (hp : p ∈ closedBall 0 ρ) :
    0 < R + p 0 := by
  have q : ‖p‖ ≤ ρ := by simpa using mem_closedBall.mp hp
  have v : |p 0| ≤ ρ := (PiLp.norm_apply_le p 0).trans q
  linarith [(abs_le.mp v).1]

theorem disk_weight_cont (h : ρ < R) :
    ContinuousOn (fun p : DiskPoint => (R + p 0)⁻¹) (closedBall 0 ρ) :=
  ContinuousOn.inv₀ (by fun_prop) (fun _ hp => (disk_radius_pos h hp).ne')

theorem diskMass_pos (hp : 0 < ρ) (h : ρ < R) : 0 < diskMass R ρ := by
  have i : IntegrableOn (fun p : DiskPoint => (R + p 0)⁻¹) (closedBall 0 ρ) :=
    (disk_weight_cont h).integrableOn_compact (isCompact_closedBall _ _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ i).mpr
  · exact (measure_closedBall_pos volume (0 : DiskPoint) hp).trans_le
      (measure_mono fun _ hx => ⟨(inv_pos.mpr (disk_radius_pos h hx)).ne', hx⟩)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hl
    exact (inv_pos.mpr (disk_radius_pos h hl)).le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem disk_limit (hr : 0 < R) {g : DiskPoint → E} (hg : ∀ᶠ p in 𝓝 0, ContinuousAt g p) :
    Tendsto (fun ρ => diskMean R ρ g) (𝓝[>] 0) (𝓝 (g 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have close : ∀ᶠ p in 𝓝 0, dist (g p) (g 0) < ε/2 :=
    (Metric.continuousAt_iff'.mp hg.self_of_nhds) _ (half_pos he)
  obtain ⟨δ,hδ,inc⟩ := nhds_basis_closedBall.mem_iff.mp (hg.and close)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ρ hp h hd
  have m := diskMass_pos hp h
  let s := closedBall (0 : DiskPoint) ρ
  let w := fun p : DiskPoint => (R + p 0)⁻¹
  have ig : ContinuousOn g s :=
    fun _ hx => (inc (closedBall_subset_closedBall hd.le hx)).1.continuousWithinAt
  have iw : Integrable w (volume.restrict s) :=
    (disk_weight_cont h).integrableOn_compact (isCompact_closedBall _ _)
  have iwg : Integrable (fun p => w p • g p) (volume.restrict s) :=
    ((disk_weight_cont h).smul ig).integrableOn_compact (isCompact_closedBall _ _)
  have e : diskMean R ρ g - g 0 = (diskMass R ρ)⁻¹ •
      ∫ p in s, w p • g p - w p • g 0 := by
    rw [integral_sub iwg (iw.smul_const _),integral_smul_const,smul_sub]
    change _ = diskMean R ρ g - (diskMass R ρ)⁻¹ • diskMass R ρ • g 0
    rw [inv_smul_smul₀ m.ne']
  have bound : ‖∫ p in s, w p • g p - w p • g 0‖ ≤ diskMass R ρ * (ε/2) := by
    have l : ∀ᵐ p ∂volume.restrict s, ‖w p • g p - w p • g 0‖ ≤ w p * (ε/2) := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hx
      have pos : 0 ≤ w p := (inv_pos.mpr (disk_radius_pos h hx)).le
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg pos,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (inc (closedBall_subset_closedBall hd.le hx)).2.le pos
    have q := norm_integral_le_of_norm_le (iw.mul_const _) l
    rw [integral_mul_const] at q
    exact q
  rw [dist_eq_norm,e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr m).le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (inv_pos.mpr m).le)
  rw [inv_mul_cancel_left₀ m.ne']
  exact half_lt_self he

end PlasmaLean.Circular.CoilControl
