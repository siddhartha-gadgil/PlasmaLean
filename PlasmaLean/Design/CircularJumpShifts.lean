/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpStack
public import PlasmaLean.Design.CircularJumpSides

/-! # Retained third-order rotations on both sides of the central return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem three_sides {η Ω : ℝ} (pe : 0 < η)
    (hf : Ω/(2*π) ∈ CoilControl.retained η 3) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 3) ∧
      (∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 3) := by
  obtain ⟨γ,pg,lg,sub⟩ := CoilControl.retained_three_sides pe hf
  refine ⟨γ,pg,lg,?_,?_⟩
  · intro bad
    obtain ⟨b,pb,none⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bad
    have gap := div_lt_div_of_pos_right pb two_pi_pos
    obtain ⟨h,ph,small⟩ := exists_between (sub_pos.mpr gap)
    obtain ⟨x,hx,m⟩ := (sub h ph).1
    have u : x*(2*π) ∈ Ioo Ω b :=
      ⟨(div_lt_iff₀ two_pi_pos).mp hx.1,(lt_div_iff₀ two_pi_pos).mp
        (by linarith [hx.2,small])⟩
    apply none u
    rwa [mul_div_cancel_right₀ _ two_pi_pos.ne']
  · intro bad
    obtain ⟨b,pb,none⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp bad
    have gap := div_lt_div_of_pos_right pb two_pi_pos
    obtain ⟨h,ph,small⟩ := exists_between (sub_pos.mpr gap)
    obtain ⟨x,hx,m⟩ := (sub h ph).2
    have u : x*(2*π) ∈ Ioo b Ω :=
      ⟨(div_lt_iff₀ two_pi_pos).mp (by linarith [hx.1,small]),
        (lt_div_iff₀ two_pi_pos).mp hx.2⟩
    apply none u
    rwa [mul_div_cancel_right₀ _ two_pi_pos.ne']

theorem exterior_three {Ω γ σ τ : ℝ} (sg : |σ| = 1) (st : |τ| = 1)
    (hi : ∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 3)
    (lo : ∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 3) :
    ∃ᶠ ω in 𝓝 Ω, 0 < τ*(σ*(ω-Ω)) ∧ ω/(2*π) ∈ CoilControl.retained γ 3 := by
  have nz : τ*σ ≠ 0 := abs_pos.mp (by rw [abs_mul,sg,st]; norm_num)
  intro bad
  rcases nz.lt_or_gt with neg|pos
  · apply lo
    filter_upwards [bad.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω n lt
    exact fun m => n ⟨by rw [← mul_assoc]; exact mul_pos_of_neg_of_neg neg (sub_neg.mpr lt),m⟩
  · apply hi
    filter_upwards [bad.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ω n gt
    exact fun m => n ⟨by rw [← mul_assoc]; exact mul_pos pos (sub_pos.mpr gt),m⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
