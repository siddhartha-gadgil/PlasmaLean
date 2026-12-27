/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelKernelApprox

public import PlasmaLean.Design.CircularMovingGraphRelHazard

/-! # Two conditional squares for the cut relativistic channel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open Filter Topology
open scoped ContDiff

def major (θ : ℝ) (x : Space) := step upper (energyAt θ x)

theorem major_meas (θ : ℝ) : Measurable (major θ) :=
  (step_measurable _).comp (by unfold energyAt; fun_prop)

theorem major_data (θ : ℝ) :
    (∀ x, 0 ≤ major θ x) ∧ Integrable (major θ) standard ∧
      Integrable (fun x => major θ x ^ 2) standard := by
  have nn (x) : 0 ≤ major θ x := ((step_order _).1).trans (step_order _).2
  have b (x) : ‖major θ x‖ ≤ 16.8999999999 := by
    rw [Real.norm_of_nonneg (nn _)]
    exact step_peak _
  exact ⟨nn,Integrable.of_bound (major_meas θ).aestronglyMeasurable _ (ae_of_all _ b),
    Integrable.of_bound ((major_meas θ).pow_const 2).aestronglyMeasurable (16.8999999999^2)
      (ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (b x) _)⟩

theorem major_coef (ht : θ ∈ Icc (15:ℝ) 15.01) :
    (3/2)*(coef (major θ))^2 ≤ (26*(∫ x, major θ x ∂standard))^2/337.5 := by
  obtain ⟨nn,fi,sf⟩ := major_data θ
  have fq := (memLp_two_iff_integrable_sq (major_meas θ).aestronglyMeasurable).mpr sf
  have iq := fq.integrable_mul centeredRadius_lp
  let m := ∫ x, major θ x ∂standard
  let i := ∫ x, major θ x * centeredRadius x ∂standard
  have pm : 0 ≤ m := integral_nonneg nn
  have lo : 0 ≤ i+3/2*m := by
    unfold i m
    rw [← integral_const_mul]
    change 0 ≤ (∫ x, (major θ * centeredRadius) x ∂standard) + _
    rw [← integral_add iq (fi.const_mul _)]
    exact integral_nonneg fun x => by
      simp only [Pi.zero_apply,Pi.mul_apply,centeredRadius]
      nlinarith only [mul_nonneg (nn x) (sq_nonneg ‖x‖)]
  have hi : θ*i + (3/2*θ-48.5)*m < -3.97 := by
    have e := (averages ht).2.2.2.2
    rw [← energy_law] at e
    have q (x : Space) : step upper (energyAt θ x)*(energyAt θ x-48.5) =
        θ*(major θ * centeredRadius) x + (3/2*θ-48.5)*major θ x := by
      simp only [Pi.mul_apply,major,centeredRadius,energyAt]; ring
    simp_rw [q] at e
    rw [integral_add (iq.const_mul _) (fi.const_mul _),integral_const_mul,integral_const_mul] at e
    exact e
  have up : 15*(i+3/2*m) ≤ m*48.5 :=
    (mul_le_mul_of_nonneg_right ht.1 lo).trans (by linarith only [hi])
  change (3/2)*(i/(3/2))^2 ≤ (26*m)^2/337.5
  have bound := mul_nonneg (show 0 ≤ 26*m - 15*i by linarith)
    (show 0 ≤ 26*m+15*i by linarith)
  norm_num at bound ⊢
  linarith

theorem major_squares (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    squares (law ht) (law ht) (kernel c θ) ≤
      1.000031 * (2*2.607^2+0.16*(25.51-2.607^2)+0.362*(26*2.607)^2/337.5) := by
  let w := window_filter.cut ht
  let f := major θ
  let m := ∫ x, f x ∂standard
  let a := √(Bosch.Tm/(Bosch.D+Bosch.Tm))
  let b := √(Bosch.D/(Bosch.D+Bosch.Tm))
  have hd : 0 < Bosch.D := by norm_num [Bosch.D]
  have ht' : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  have pt : 0 < θ := by linarith [ht.1]
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have u : a^2+b^2=1 := by
    unfold a b
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨pair,four⟩ := share_powers u (by
    unfold a
    rw [sq_sqrt (by positivity)]
    norm_num [Bosch.D,Bosch.Tm])
  have mf := major_meas θ
  obtain ⟨nn,_,sf⟩ := major_data θ
  have v2 := major_coef ht
  have mm : m ≤ 2.607 :=
    (energy_law θ (step upper)).trans_le ((averages ht).2.1.le.trans (by norm_num))
  have pm : 0 ≤ m := integral_nonneg nn
  have second : (∫ x, f x ^ 2 ∂standard) ≤ 25.51 :=
    (energy_law θ (fun E => step upper E ^ 2)).trans_le (averages ht).2.2.1.le
  have dom (x y) : 0 ≤ kernel c θ (x,y) ∧ kernel c θ (x,y) ≤ f (a • x - b • y) := by
    obtain ⟨lo,up,_⟩ := sandwich hc pt (x,y)
    rw [E₀,physical_relative hd ht' pt] at up
    exact ⟨lo,up⟩
  have h₁ := conditional_square w mf sf u hb.le dom
  have swapped : ∀ x y, 0 ≤ kernel c θ (y,x) ∧ kernel c θ (y,x) ≤ f (b • x - a • y) := by
    intro x y
    refine ⟨(dom y x).1,(dom y x).2.trans_eq ?_⟩
    unfold f major energyAt
    rw [norm_sub_rev]
  have h₂ := conditional_square w (k := fun z => kernel c θ z.swap) mf sf
    (show b^2+a^2=1 by linarith) ha.le swapped
  have app : Approx (major θ) := approximate ht
  have cp := corr_pair_step app mf sf (sq_pos_of_pos ha) (sq_pos_of_pos hb) u pair four
  dsimp only at cp
  rw [correlation_one] at cp
  have e := pow_le_pow_left₀ pm mm 2
  have step : correlation f (a^2) + correlation f (b^2) ≤
      2*2.607^2+0.16*(25.51-2.607^2)+0.362*(26*2.607)^2/337.5 := by
    unfold m at e
    unfold f at e second ⊢
    linear_combination cp + 0.16 * second + 0.362 * v2 + (2 - 0.16 + 0.362 * 26^2 / 337.5) * e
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

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
