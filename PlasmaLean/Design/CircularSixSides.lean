/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixConstruction

/-! # Accumulation of retained rotations on both sides -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open MeasureTheory

theorem six_sides {η Ω : ℝ} (pe : 0 < η) (le : η ≤ 1)
    (hf : Ω/(2*π) ∈ CoilControl.retained η 3) :
    ∃ γ : ℝ, 0 < γ ∧ (∃ᶠ ω in 𝓝[>] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) ∧
      (∃ᶠ ω in 𝓝[<] Ω, ω/(2*π) ∈ CoilControl.retained γ 6) := by
  have good := CoilControl.retained_sides pe (by linarith) hf (by decide : 3+2 ≤ 6)
  obtain ⟨r,pr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  refine ⟨η/2,half_pos pe,?_,?_⟩
  · intro bad
    obtain ⟨b,pb,none⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bad
    have gap := div_lt_div_of_pos_right pb two_pi_pos
    obtain ⟨h,ph,small⟩ := exists_between (lt_min pr (sub_pos.mpr gap))
    obtain ⟨x,hx,m⟩ := (sub (show h ∈ Ioo 0 r from ⟨ph,(lt_min_iff.mp small).1⟩)).1
    have u : x*(2*π) ∈ Ioo Ω b :=
      ⟨(div_lt_iff₀ two_pi_pos).mp hx.1,(lt_div_iff₀ two_pi_pos).mp
        (by linarith [hx.2,(lt_min_iff.mp small).2])⟩
    apply none u
    rwa [mul_div_cancel_right₀ _ two_pi_pos.ne']
  · intro bad
    obtain ⟨b,pb,none⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp bad
    have gap := div_lt_div_of_pos_right pb two_pi_pos
    obtain ⟨h,ph,small⟩ := exists_between (lt_min pr (sub_pos.mpr gap))
    obtain ⟨x,hx,m⟩ := (sub (show h ∈ Ioo 0 r from ⟨ph,(lt_min_iff.mp small).1⟩)).2
    have u : x*(2*π) ∈ Ioo b Ω :=
      ⟨(div_lt_iff₀ two_pi_pos).mp (by linarith [hx.1,(lt_min_iff.mp small).2]),
        (lt_div_iff₀ two_pi_pos).mp hx.2⟩
    apply none u
    rwa [mul_div_cancel_right₀ _ two_pi_pos.ne']

end PlasmaLean.Circular.Construction.Flow.Persist
