/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarCurrent

/-! # Null flux bounds for planar Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

variable {T D N : ℝ} {E ρ : ℝ → ℝ}

theorem gauss_oscillation (i : IntegrableOn ρ (Ioc 0 D))
    (mass : (∫ x in Ioc 0 D, |ρ x|) ≤ N)
    (gauss : ∀ x ∈ Ioc 0 D, ∀ y ∈ Ioc 0 D, E x - E y = ∫ z in y..x, ρ z)
    {x y : ℝ} (hx : x ∈ Ioc 0 D) (hy : y ∈ Ioc 0 D) :
    |E x-E y| ≤ N := by
  have h (a b : ℝ) (ha : a ∈ Ioc 0 D) (hb : b ∈ Ioc 0 D) (e : a ≤ b) :
      |∫ z in a..b, ρ z| ≤ N := by
    rw [intervalIntegral.integral_of_le e,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_set i.norm (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun z hz => ?_)).trans ?_
    · exact ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
    simpa only [Real.norm_eq_abs] using mass
  rw [gauss x hx y hy]
  rcases le_total y x with e|e
  · exact h y x hy hx e
  rw [intervalIntegral.integral_symm,abs_neg]
  exact h x y hx hy e

theorem longitudinal (pt : 0 ≤ T) (pd : 0 < D)
    (ie : IntegrableOn E (Ioc 0 D)) (i : IntegrableOn ρ (Ioc 0 D))
    (mass : (∫ x in Ioc 0 D, |ρ x|) ≤ N)
    (gauss : ∀ x ∈ Ioc 0 D, ∀ y ∈ Ioc 0 D, E x - E y = ∫ z in y..x, ρ z)
    {J : ℝ → ℝ → ℝ}
    (mean : (∫ x in Ioc 0 D, E x) = -(∫ t in Ioc 0 T, ∫ x in Ioc 0 D, J t x))
    (count : ∀ᵐ t ∂volume.restrict (Ioc 0 T), (∫ x in Ioc 0 D, |J t x|) ≤ N)
    {x : ℝ} (hx : x ∈ Ioc 0 D) : |E x| ≤ N + N*T/D := by
  have jm : ‖∫ t in Ioc 0 T, ∫ y in Ioc 0 D, J t y‖ ≤ N*T := by
    have le : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖∫ y in Ioc 0 D, J t y‖ ≤ N := by
      filter_upwards [count] with t ht
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [Real.norm_eq_abs] using ht
    simpa [Measure.real,Real.volume_Ioc,pt] using norm_integral_le_of_norm_le_const le
  have im : ‖∫ y in Ioc 0 D, E x - E y‖ ≤ N*D := by
    have le : ∀ᵐ y ∂volume.restrict (Ioc 0 D), ‖E x - E y‖ ≤ N :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hy =>
        by rw [Real.norm_eq_abs]; exact gauss_oscillation i mass gauss hx hy
    simpa [Measure.real,Real.volume_Ioc,pd.le] using norm_integral_le_of_norm_le_const le
  rw [integral_sub (integrable_const _) ie,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left pd.le,smul_eq_mul,mean,sub_neg_eq_add] at im
  have l := norm_sub_le (D*E x+(∫ t in Ioc 0 T, ∫ y in Ioc 0 D, J t y))
    (∫ t in Ioc 0 T, ∫ y in Ioc 0 D, J t y)
  rw [add_sub_cancel_right,norm_mul,Real.norm_eq_abs,abs_of_pos pd,Real.norm_eq_abs] at l
  apply le_of_mul_le_mul_left _ pd
  rw [mul_add,mul_div_cancel₀ _ pd.ne']
  exact (l.trans (add_le_add im jm)).trans_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Planar
