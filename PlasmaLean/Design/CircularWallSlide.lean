/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDomainComparison

/-! # A monotone displacement supported on a radial collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


def ramp (d u r : ℝ) := r + max 0 (1-|r|/d)*u

theorem ramp_zero {d : ℝ} (_pd : 0 < d) (u : ℝ) : ramp d u 0 = u := by
  simp [ramp]

theorem ramp_off {d : ℝ} (pd : 0 < d) {r : ℝ} (h : d ≤ |r|) (u : ℝ) :
    ramp d u r = r := by
  simp [ramp,max_eq_left (sub_nonpos.mpr ((one_le_div pd).mpr h))]

theorem ramp_bound {d : ℝ} (pd : 0 < d) (u r : ℝ) : |ramp d u r-r| ≤ |u| := by
  rw [ramp,add_sub_cancel_left,abs_mul,abs_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) pd.le)))

theorem ramp_strict {d u : ℝ} (pd : 0 < d) (small : |u| < d) : StrictMono (ramp d u) := by
  intro x y xy
  have c : |max 0 (1-|x|/d) - max 0 (1-|y|/d)| ≤ (y-x)/d := by
    rw [max_comm 0, max_comm 0]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos pd]
    exact div_le_div_of_nonneg_right
      ((abs_abs_sub_abs_le y x).trans (abs_of_pos (sub_pos.mpr xy)).le) pd.le
  have a : |(max 0 (1-|x|/d) - max 0 (1-|y|/d))*u| < y-x := by
    rw [abs_mul]
    calc
      _ ≤ (y-x)/d * |u| := mul_le_mul_of_nonneg_right c (abs_nonneg _)
      _ < (y-x)/d * d := mul_lt_mul_of_pos_left small (div_pos (sub_pos.mpr xy) pd)
      _ = y-x := div_mul_cancel₀ _ pd.ne'
  unfold ramp
  linarith [(abs_lt.mp a).2]

theorem ramp_image {d a u : ℝ} (pd : 0 < d) (small : |u| < d) (da : d ≤ a) :
    ramp d u '' Icc (-a) a = Icc (-a) a := by
  have pa := pd.trans_le da
  have l := ramp_off pd (r := -a) (by rwa [abs_neg,abs_of_pos pa]) u
  have r := ramp_off pd (r := a) (by rwa [abs_of_pos pa]) u
  have m := (ramp_strict pd small).monotone
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨l.ge.trans (m hx.1),(m hx.2).trans r.le⟩
  · have c : Continuous (ramp d u) := by unfold ramp; fun_prop
    simpa only [l,r] using intermediate_value_Icc (neg_le_self pa.le) c.continuousOn

end PlasmaLean.Circular.Construction.Flow.Persist
