/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCut

/-! # A spectral estimate with a finite set of thin-layer tests -/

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

theorem thin_modes {ω C ε : ℝ} (irr : Irrational ω) (pc : 0 < C) (pe : 0 < ε) :
    ∃ (S : Finset (ℤ × ℤ)) (η : ℝ), 0 < η ∧
    ∀ (f : ℤ × ℤ → ℂ) (E D : ℝ), 0 ≤ E → HasSum (fun k => ‖f k‖^2) D →
      ModeTests (fun k => k.1 * f k) (C*(E+D)) →
      ModeTests (fun k => k.2 * f k) (C*(E+D)) →
      ‖f (0,0)‖^2 ≤ η*E → (∀ k ∈ S, ((k.1:ℝ)*ω+k.2)^2*‖f k‖^2 ≤ η*E) →
      D ≤ ε*E ∧ Summable (fun k => halfWeight k * ‖f k‖^2) ∧
      (∑' k, halfWeight k * ‖f k‖^2) ≤ (ε + 2*C*(1+ε))*E := by
  let R := 1+2*C+(2*C+1)/ε
  have pr : 0 < R := by unfold R; positivity
  obtain ⟨S,cut⟩ := finite_cut R
  obtain ⟨M,pm,bd⟩ := finite_modes irr S
  refine ⟨S,(R*M)⁻¹,by positivity,?_⟩
  intro f E D he d x y mean low
  have pd : 0 ≤ D := d.tsum_eq ▸ tsum_nonneg (fun k => sq_nonneg ‖f k‖)
  have pb : 0 ≤ C*(E+D) := by positivity
  have b := cut_bound pr pb d x y cut
  have le := b.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (bd f _ (by positivity) mean low) pr.le) _)
  rw [show R*(M*((R*M)⁻¹*E)) = E by field_simp] at le
  have small : D ≤ ε*E := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*C+1)/ε)
    rw [← mul_assoc,div_mul_cancel₀ _ pe.ne']
    unfold R at le
    linarith
  have all (T : Finset (ℤ × ℤ)) :
      ∑ k ∈ T, halfWeight k * ‖f k‖^2 ≤ (ε + 2*C*(1+ε))*E := by
    have v := d.summable.sum_le_tsum T (fun i _ => sq_nonneg _) |>.trans_eq d.tsum_eq
    linarith [half_control pb x y T,mul_le_mul_of_nonneg_left small pc.le]
  have nn (k : ℤ × ℤ) : 0 ≤ halfWeight k * ‖f k‖^2 :=
    mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)
  have sm := summable_of_sum_le nn all
  exact ⟨small,sm,le_of_tendsto sm.hasSum (Eventually.of_forall all)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
