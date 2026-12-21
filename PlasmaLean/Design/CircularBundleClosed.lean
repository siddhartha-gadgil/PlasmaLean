/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleAverage

/-! # Closed subspace membership and cut current for a bundle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R ρ : ℝ}

theorem diskMean_mem [CompleteSpace E] {V : Submodule ℝ E} (cl : IsClosed (V : Set E))
    {g : DiskPoint → E} (hg : ∀ p ∈ closedBall (0 : DiskPoint) ρ, g p ∈ V) :
    diskMean R ρ g ∈ V := by
  let : IsClosed (V : Set E) := cl
  let s := closedBall (0 : DiskPoint) ρ
  let f := fun p : DiskPoint => (R + p 0)⁻¹ • g p
  apply V.smul_mem
  by_cases h : Integrable f (volume.restrict s)
  · apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQL (∫ p in s, f p) = 0
    rw [← V.mkQL.integral_comp_comm h]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact (Submodule.Quotient.mk_eq_zero V).mpr (V.smul_mem _ (hg p hp))
  · rw [integral_undef h]
    exact V.zero_mem

theorem disk_cut (hp : 0 < ρ) (h : ρ < R) (I : ℝ) :
    (∫ p in closedBall (0 : DiskPoint) ρ, (I / diskMass R ρ) / (R + p 0)) = I := by
  simp only [div_eq_mul_inv, integral_const_mul]
  exact inv_mul_cancel_right₀ (diskMass_pos hp h).ne' I

theorem disk_current (R ρ I : ℝ) (g : DiskPoint → E) :
    (∫ p in closedBall (0 : DiskPoint) ρ, ((I / diskMass R ρ) / (R + p 0)) • g p)
      = I • diskMean R ρ g := by
  simp only [div_eq_mul_inv, mul_smul, integral_smul, diskMean]

end PlasmaLean.Circular.CoilControl
