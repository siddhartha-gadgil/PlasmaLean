/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRelativeJet

/-! # Logarithmic cooling with a smooth warm cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {a : E → ℝ} {s : ℝ}

def switch (s : ℝ) := 1 - Real.smoothTransition (4*s-1)
/-- Dividing the logarithm by 30 keeps the largest weight s / λ^5
bounded by one, without losing the sixth-order suppression at the edge. -/
def slow (s : ℝ) := 1 - (1 / 30 * switch s) * Real.log s
def cold (s : ℝ) := (slow s)⁻¹ ^ 6

theorem slow_range (h : s ∈ Icc (0:ℝ) 1) : slow s ∈ Icc 1 (1 - Real.log s) := by
  have p := Real.log_nonpos h.1 h.2
  have a : 0 ≤ 1 / 30 * switch s := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  have b : 1 / 30 * switch s ≤ 1 := (mul_le_of_le_one_left
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (by norm_num : (1:ℝ) / 30 ≤ 1)).trans
    (sub_le_self _ (Real.smoothTransition.nonneg _))
  exact ⟨by unfold slow; linarith [mul_nonpos_of_nonneg_of_nonpos a p],
    sub_le_sub_left (by simpa using mul_le_mul_of_nonpos_right b p) _⟩

theorem cold_range (h : s ∈ Icc (0:ℝ) 1) : cold s ∈ Ioc (0:ℝ) 1 := by
  have b := (slow_range h).1
  have p : 0 < slow s := zero_lt_one.trans_le b
  exact ⟨pow_pos (inv_pos.mpr p) _,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ b)⟩

theorem cold_high (h : 1/2 ≤ s) : cold s = 1 := by
  simp [cold,slow,switch,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*s-1 by linarith)]

theorem cold_low (h : s ≤ 1/4) : cold s = (1 - 1 / 30 * Real.log s)⁻¹ ^ 6 := by
  simp [cold,slow,switch,Real.smoothTransition.zero_of_nonpos (show 4*s-1 ≤ 0 by linarith)]

@[simp] theorem cold_zero : cold 0 = 1 := by simp [cold,slow]

theorem smooth_switch : ContDiff ℝ ∞ switch := by
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.sub (c.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem cooling (o : IsOpen Ω) (h : ContDiff ℝ ∞ a) (m : ∀ x ∈ Ω, a x ∈ Ioc (0:ℝ) 1)
    (r : Relative Ω a) (g : Growth Ω (fun x => Real.log (a x))) :
    Moderate Ω (fun x => cold (a x)) ∧ Moderate Ω (fun x => (cold (a x))⁻¹) := by
  have l := r.log o h (fun x hx => (m x hx).1.ne') g
  have b : Moderate Ω (fun x => slow (a x)) :=
    (Moderate.smooth contDiff_const).sub o ((Moderate.smooth
      (contDiff_const.mul (smooth_switch.comp h))).mul o l)
  have t (x : E) (hx : x ∈ Ω) := (slow_range (Ioc_subset_Icc_self (m x hx))).1
  have p (x : E) (hx : x ∈ Ω) := zero_lt_one.trans_le (t x hx)
  have e : Growth Ω (fun x => (slow (a x))⁻¹) := by
    apply Growth.bound (C:=1)
    intro x hx
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p x hx))]
    exact inv_le_one_of_one_le₀ (t x hx)
  refine ⟨(b.inv o (fun x hx => (p x hx).ne') e).pow o 6,?_⟩
  simp only [cold,← inv_pow,inv_inv]
  exact b.pow o 6

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
