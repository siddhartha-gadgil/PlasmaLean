/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellEstimateCurrent
public import PlasmaLean.Design.CircularMovingGraphBathMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted L¹ error against the launched pressure profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

open Filter Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f m w : X → ℝ}

/-- Optimize the signed entropy test, including zero entropy. The factor b
permits a finite exponential moment at a smaller inverse temperature. -/
theorem weighted_bath {H C b : ℝ} (pH : 0 ≤ H) (sH : H ≤ 1) (pb : 0 < b)
    (pf : ∀ x, 0 ≤ f x) (pm : ∀ x, 0 < m x) (pw : ∀ x, 0 ≤ w x)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => Real.exp (b*w x) * (b*w x)^2 * m x) μ)
    (hd : AEStronglyMeasurable (fun x => w x * |f x - m x|) μ)
    (cost : (∫ x, entropy (f x) (m x) ∂μ) ≤ H)
    (ref : (∫ x, Real.exp (b*w x) * (b*w x)^2 * m x ∂μ) ≤ C) :
    Integrable (fun x => w x * |f x - m x|) μ ∧
    (∫ x, w x * |f x - m x| ∂μ) ≤ (1+C/2)/b * Real.sqrt H := by
  have pn (x : X) := mul_nonneg pb.le (pw x)
  have hd' : AEStronglyMeasurable (fun x => b*w x * |f x - m x|) μ := by
    simp_rw [mul_assoc]
    exact hd.const_mul _
  have hi : Integrable (fun x => b * (w x * |f x - m x|)) μ := by
    refine (he.add (hb.const_mul ((1:ℝ)^2/2))).mono_nonneg (hd.const_mul _) ?_ ?_
    · exact Eventually.of_forall (fun x => mul_nonneg pb.le
        (mul_nonneg (pw x) (abs_nonneg _)))
    · apply Eventually.of_forall
      intro x
      simpa only [Pi.add_apply,one_mul,mul_assoc] using
        moment_point (pf x) (pm x) (pn x) one_pos le_rfl
  have test (r : ℝ) (pr : 0 < r) (sr : r ≤ 1) :
      r*(b*(∫ x, w x * |f x - m x| ∂μ)) ≤ H + r^2/2*C := by
    have h := moment pf pm pn he hb hd' pr sr
    rw [← integral_const_mul]
    simp_rw [← mul_assoc b (w _)]
    exact h.trans (add_le_add cost (mul_le_mul_of_nonneg_left ref (by positivity)))
  constructor
  · simpa only [← mul_assoc,inv_mul_cancel₀ pb.ne',one_mul] using hi.const_mul b⁻¹
  rw [div_mul_eq_mul_div,le_div_iff₀' pb]
  rcases pH.eq_or_lt with e|p
  · subst H
    simp only [Real.sqrt_zero,mul_zero]
    have t : Tendsto (fun r : ℝ => r/2*C) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous (fun r : ℝ => r/2*C) := by fun_prop
      simpa using c.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r pr sr
    apply le_of_mul_le_mul_left _ (show 0 < r from pr)
    linarith only [test r pr sr.le]
  have h := test _ (Real.sqrt_pos.mpr p) (Real.sqrt_le_one.mpr sH)
  rw [Real.sq_sqrt pH] at h
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr p)
  rw [mul_left_comm _ (1+C/2), ← sq,Real.sq_sqrt pH]
  linarith

/-- The reference discrepancy in a cell, including one initially empty. -/
theorem launch_floor {p B r : ℝ} (pp : 0 ≤ p) (pn : 0 ≤ B) (pr : 0 ≤ r) :
    |max B r * p - B*p| ≤ r*p := by
  rw [← sub_mul, abs_mul,abs_of_nonneg pp,abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_right _ pp
  rcases le_total B r with h|h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h]; linarith

/-- Estimate (26) for the normalized phase measure, which can sum species.
Use w = 1 + kinetic energy, floor r = L⁻² and b small enough to integrate
the weighted Maxwellian. The same bound applies to all subregions. -/
theorem weighted_launch {H C b r P : ℝ} {f₀ p : X → ℝ}
    (pH : 0 ≤ H) (sH : H ≤ 1) (pb : 0 < b) (pr : 0 ≤ r)
    (pf : ∀ x, 0 ≤ f x) (pm : ∀ x, 0 < m x) (pw : ∀ x, 0 ≤ w x)
    (he : Integrable (fun x => entropy (f x) (m x)) μ)
    (hb : Integrable (fun x => Real.exp (b*w x) * (b*w x)^2 * m x) μ)
    (hd : AEStronglyMeasurable (fun x => w x * |f x - m x|) μ)
    (hd₀ : AEStronglyMeasurable (fun x => w x * |f x - f₀ x|) μ)
    (hp : Integrable (fun x => w x * p x) μ)
    (cost : (∫ x, entropy (f x) (m x) ∂μ) ≤ H)
    (ref : (∫ x, Real.exp (b*w x) * (b*w x)^2 * m x ∂μ) ≤ C)
    (launch : ∀ x, |m x - f₀ x| ≤ r*p x)
    (profile : (∫ x, w x * p x ∂μ) ≤ P) :
    Integrable (fun x => w x * |f x - f₀ x|) μ ∧
    ∀ A : Set X, (∫ x in A, w x * |f x - f₀ x| ∂μ) ≤
      (1+C/2)/b * Real.sqrt H + r*P := by
  obtain ⟨hi,h⟩ := weighted_bath pH sH pb pf pm pw he hb hd cost ref
  have nn : ∀ᵐ x ∂μ, 0 ≤ w x * |f x - f₀ x| :=
    Eventually.of_forall fun x => mul_nonneg (pw x) (abs_nonneg _)
  have dom : ∀ᵐ x ∂μ, w x * |f x - f₀ x| ≤ w x * |f x - m x| + r*(w x * p x) := by
    apply Eventually.of_forall
    intro x
    rw [mul_left_comm r, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pw x)
    exact (abs_sub_le _ (m x) _).trans (add_le_add le_rfl (launch x))
  have i := (hi.add (hp.const_mul r)).mono_nonneg hd₀ nn dom
  refine ⟨i,fun A => (setIntegral_le_integral i nn).trans ?_⟩
  apply (integral_mono_ae i (hi.add (hp.const_mul r)) dom).trans
  simp only [Pi.add_apply]
  rw [integral_add hi (hp.const_mul r),integral_const_mul]
  exact add_le_add h (mul_le_mul_of_nonneg_left profile pr)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
