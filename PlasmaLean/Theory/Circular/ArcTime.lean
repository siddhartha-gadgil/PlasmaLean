/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.PhaseClock

/-! # Inverting a positive clock on one closed arc -/

public section
namespace PlasmaLean.Circular
open Set Filter Real

theorem arc_time {W : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ) (cw : ContinuousOn W (Icc 0 (2*π)))
    (pos : ∀ u ∈ Icc 0 (2*π), δ ≤ W u) :
    2*π*δ ≤ (∫ u in 0..2*π, W u) ∧
      ∃ U : ℝ → ℝ, U 0 = 0 ∧ U (∫ u in 0..2*π, W u) = 2*π ∧
        ∀ t ∈ Icc 0 (∫ u in 0..2*π, W u), U t ∈ Icc 0 (2*π) ∧ HasDerivAt U (W (U t))⁻¹ t := by
  let L := fun x : ℝ => max 0 (min x (2*π))
  have mem (x) : L x ∈ Icc 0 (2*π) :=
    ⟨le_max_left _ _,max_le two_pi_pos.le (min_le_right _ _)⟩
  let D := W ∘ L
  have cd : Continuous D := cw.comp_continuous (by unfold L; fun_prop) mem
  have de (x) (hx : x ∈ Icc 0 (2*π)) : D x = W x := by
    simp only [D,Function.comp_apply,L,min_eq_left hx.2,max_eq_right hx.1]
  have lb (x) : δ ≤ D x := pos _ (mem x)
  let F := fun x => ∫ y in (0:ℝ)..x, D y
  have df (x : ℝ) : HasDerivAt F (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
      (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have mf : StrictMono F := strictMono_of_deriv_pos fun x => (df x).deriv.symm ▸ hd.trans_le (lb x)
  have f0 : F 0 = 0 := by simp [F]
  have upper (x : ℝ) (hx : x ≤ 0) : F x ≤ x*δ := by
    have h := intervalIntegral.integral_mono hx (intervalIntegrable_const (c := δ))
      (cd.intervalIntegrable x 0 (μ := MeasureTheory.volume)) lb
    rw [intervalIntegral.integral_const,smul_eq_mul,zero_sub,neg_mul,
      intervalIntegral.integral_symm] at h
    exact neg_le_neg_iff.mp h
  have lower (x : ℝ) (hx : 0 ≤ x) : x*δ ≤ F x := by
    have h := intervalIntegral.integral_mono hx (intervalIntegrable_const (c := δ))
      (cd.intervalIntegrable 0 x (μ := MeasureTheory.volume)) lb
    simpa [smul_eq_mul,F] using h
  have surj : Function.Surjective F := by
    intro y
    have b : y ∈ Icc (F (min (y/δ) 0)) (F (max (y/δ) 0)) := by
      constructor
      · exact (upper _ (min_le_right _ _)).trans ((le_div_iff₀ hd).mp (min_le_left _ _))
      · exact ((div_le_iff₀ hd).mp (le_max_left _ _)).trans (lower _ (le_max_right _ _))
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc
      (mf.le_iff_le.mp (b.1.trans b.2)) cf.continuousOn b
    exact ⟨x,hx⟩
  have eq : F (2*π) = ∫ u in 0..2*π, W u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le two_pi_pos.le]
    exact de
  rw [← eq]
  let e := mf.orderIsoOfSurjective F surj
  have inv (x : ℝ) : F (e.symm x) = x := e.apply_symm_apply x
  refine ⟨lower _ two_pi_pos.le,e.symm,mf.injective ((inv 0).trans f0.symm),
    mf.injective (inv _),?_⟩
  intro t ht
  have h : e.symm t ∈ Icc 0 (2*π) := by
    constructor <;> apply mf.le_iff_le.mp
    · rw [f0,inv]; exact ht.1
    · rw [inv]; exact ht.2
  refine ⟨h,?_⟩
  rw [← de _ h]
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (df _)
    (hd.trans_le (lb _)).ne' (Eventually.of_forall inv)

end PlasmaLean.Circular
