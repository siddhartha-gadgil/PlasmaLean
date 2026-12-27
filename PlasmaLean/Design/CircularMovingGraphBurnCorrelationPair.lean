/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationCut
public import PlasmaLean.Design.CircularMovingGraphBurnHazardLaunch

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


open PlasmaLean.Circular.Construction.Flow.Persist.Burn

theorem squares_radial {K : Space → ℝ} (w : Cutoff standard K)
    {f : Space → ℝ} {m d : ℝ}
    (sf : Integrable (fun x => f x ^ 2) standard)
    (mean : ∫ x, f x ∂standard = m)
    (coeff : ∫ x, f x * centeredRadius x ∂standard = d*(3/2))
    (rad : ∃ F : ℝ → ℝ, ∀ x, f x = F ‖x‖)
    (c : ContDiff ℝ 4 (radialRest f m d))
    {C : ℝ} (bd : ∀ x, ‖iteratedFDeriv ℝ 4 (radialRest f m d) x‖ ≤ C)
    (second : (∫ x, f x ^ 2 ∂standard) ≤ 27)
    (v2 : (3/2)*d^2 ≤ (26*m)^2/337.5)
    {k : Space × Space → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : a^2+b^2=1) (pair : (a^2)^2+(b^2)^2 ≤ 0.522) (four : (a^2)^4+(b^2)^4 ≤ 0.16)
    (dom : ∀ x y, 0 ≤ k (x,y) ∧ k (x,y) ≤ f (a • x - b • y)) :
    squares w.law w.law k ≤
      1.000031 * (2*m^2+0.16*(27-m^2)+0.362*(26*m)^2/337.5) := by
  have mf : Measurable f := by
    have e : (fun x => radialRest f m d x + d * centeredRadius x + m) = f := by
      funext x; unfold radialRest; ring
    rw [← e]
    exact (c.continuous.measurable.add (measurable_const.mul centeredRadius_meas)).add measurable_const
  have h₁ := conditional_square w mf sf u hb.le dom
  have swapped : ∀ x y, 0 ≤ k (y,x) ∧ k (y,x) ≤ f (b • x - a • y) := by
    obtain ⟨F,hF⟩ := rad
    intro x y
    refine ⟨(dom y x).1,(dom y x).2.trans_eq ?_⟩
    rw [hF,hF,norm_sub_rev]
  have h₂ := conditional_square w (k := fun z => k z.swap) mf sf
    (show b^2+a^2=1 by linarith) ha.le swapped
  have cp := correlation_pair sf mean coeff rad c bd (sq_pos_of_pos ha) (sq_pos_of_pos hb) u pair four
  rw [correlation_one] at cp
  have step : correlation f (a^2) + correlation f (b^2) ≤
      2*m^2+0.16*(27-m^2)+0.362*(26*m)^2/337.5 := by
    rw [mul_div_assoc]
    exact cp.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub second le_rfl) (by norm_num))) (mul_le_mul_of_nonneg_left v2 (by norm_num)))
  have mass : (1:ℝ) / w.mass^3 ≤ 1.000031 := by
    rw [div_le_iff₀ (pow_pos w.positive _)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.99999) w.mass_bound.1 3]
  have ne : 0 ≤ correlation f (a^2) + correlation f (b^2) := by
    rw [correlation_square_mean mf sf (show a^2 ≤ 1 by nlinarith),
      correlation_square_mean mf sf (show b^2 ≤ 1 by nlinarith)]
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_div,div_eq_inv_mul,← one_div]
  exact mul_le_mul mass step ne (by norm_num)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
