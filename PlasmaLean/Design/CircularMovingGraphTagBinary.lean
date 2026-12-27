/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEntropyFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soft labels for a population killed on first exit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

/-- Two positive shares of the total whenever it is positive. -/
def tagU (f g : ℝ) := (f+g)/3
/-- The companion share of a soft label. -/
def tagW (f g : ℝ) := (2*f-g)/3
/-- Fraction in the first share, including the vacuum convention. -/
def tagP (f g : ℝ) := if f = 0 then 1/3 else tagU f g / f
/-- Entropy relative to the uniform two-point law. -/
def binaryCost (p : ℝ) :=
  p * Real.log (2*p) + (1-p) * Real.log (2*(1-p))
/-- Endpoint entropy per unit mass. -/
def tagBase := binaryCost (1/3)
/-- Cost per unit of discarded label. -/
def tagRate := Real.log 2 / 3
/-- Entropy of both shares in the reference split into halves. -/
def tagEntropy (f g m : ℝ) :=
  entropy (tagU f g) (m/2) + entropy (tagW f g) (m/2)

theorem tag_sum (f g : ℝ) : tagU f g + tagW f g = f := by
  unfold tagU tagW
  ring

theorem tag_selected (f g : ℝ) : 2*tagU f g - tagW f g = g := by
  unfold tagU tagW
  ring

theorem tag_fraction {f g : ℝ} (pg : 0 ≤ g) (le : g ≤ f) :
    tagP f g ∈ Icc (1/3) (2/3) ∧ f * tagP f g = tagU f g := by
  unfold tagP tagU
  rcases (pg.trans le).eq_or_lt with e|p
  · have h : g = 0 := by linarith
    subst g
    rw [← e]
    norm_num
  simp only [p.ne',↓reduceIte]
  exact ⟨⟨(le_div_iff₀ p).mpr (by linarith),(div_le_iff₀ p).mpr (by linarith)⟩,
    mul_div_cancel₀ _ p.ne'⟩

private theorem e_half (p : ℝ) :
    entropy p (1/2) = p*Real.log (2*p)-p+1/2 := by
  unfold entropy
  rw [show p/(1/2) = 2*p by ring]

private theorem tangent {p q : ℝ} (hp : p ∈ Icc (1/3) (2/3))
    (hq : q ∈ Icc (1/3) (2/3)) :
    binaryCost q + (p-q)*(Real.log (2*q)-Real.log (2*(1-q))) ≤ binaryCost p := by
  have a := dual (show 0 ≤ p by linarith [hp.1]) (show (0:ℝ) < 1/2 by norm_num)
    (Real.log (2*q))
  have b := dual (show 0 ≤ 1-p by linarith [hp.2]) (show (0:ℝ) < 1/2 by norm_num)
    (Real.log (2*(1-q)))
  rw [Real.exp_log (by linarith [hq.1]),e_half] at a
  rw [Real.exp_log (by linarith [hq.2]),e_half] at b
  unfold binaryCost
  linarith

theorem binary_flip (p : ℝ) : binaryCost (1-p) = binaryCost p := by
  unfold binaryCost
  rw [sub_sub_cancel,add_comm]

theorem binary_top : binaryCost (2/3) = tagBase := by
  unfold tagBase
  rw [show (2:ℝ)/3 = 1-1/3 by norm_num,binary_flip]

/-- Largest cost occurs at either endpoint. -/
theorem binary_bounds {p : ℝ} (hp : p ∈ Icc (1/3) (2/3)) :
    0 ≤ binaryCost p ∧ binaryCost p ≤ tagBase := by
  constructor
  · have h := tangent hp (show (1:ℝ)/2 ∈ Icc (1/3) (2/3) by constructor <;> norm_num)
    norm_num [binaryCost] at h ⊢
    exact h
  have lo := tangent (show (1:ℝ)/3 ∈ Icc (1/3) (2/3) by constructor <;> norm_num) hp
  have hi := tangent (show (2:ℝ)/3 ∈ Icc (1/3) (2/3) by constructor <;> norm_num) hp
  rw [binary_top] at hi
  rcases le_total 0 (Real.log (2*p)-Real.log (2*(1-p))) with h|h
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp.2) h)) hi
  exact le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hp.1) h)) lo

theorem tagRate_nonneg : 0 ≤ tagRate :=
  div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)

/-- Endpoint bounds with the sharp tangent coefficient. -/
theorem binary_deficit {p : ℝ} (hp : p ∈ Icc (1/3) (2/3)) :
    tagBase - binaryCost p ≤ Real.log 2 * (p-1/3) ∧
    tagBase - binaryCost p ≤ Real.log 2 * (2/3-p) := by
  have lo := tangent hp (show (1:ℝ)/3 ∈ Icc (1/3) (2/3) by constructor <;> norm_num)
  have hi := tangent hp (show (2:ℝ)/3 ∈ Icc (1/3) (2/3) by constructor <;> norm_num)
  have e : Real.log (2*(2/3))-Real.log (2*(1-2/3)) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [binary_top,e] at hi
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num] at lo
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num] at e
  unfold tagBase at *
  constructor <;> linarith [congrArg (fun x => (p-1/3)*x) e]

private theorem split_log {f p m : ℝ} (hf : 0 < f) (hp : 0 < p) (hm : 0 < m) :
    entropy (f*p) (m/2) =
      f*p*(Real.log (f/m) + Real.log (2*p)) - f*p + m/2 := by
  unfold entropy
  rw [show f*p/(m/2) = f/m*(2*p) by ring,Real.log_mul (by positivity) (by positivity)]

/-- T3, including vacuum. -/
theorem tag_formula {f g m : ℝ} (pg : 0 ≤ g) (le : g ≤ f) (hm : 0 < m) :
    tagEntropy f g m = entropy f m + f * binaryCost (tagP f g) := by
  rcases (pg.trans le).eq_or_lt with e|p
  · have h : g = 0 := by linarith
    subst g
    rw [← e]
    simp [tagEntropy,tagU,tagW,entropy]
  obtain ⟨a,b⟩ := tag_fraction pg le
  have c : tagW f g = f*(1-tagP f g) := by linarith [tag_sum f g]
  unfold tagEntropy
  rw [← b,c,split_log p (by linarith [a.1]) hm,split_log p (by linarith [a.2]) hm]
  unfold entropy binaryCost
  ring

theorem tag_zero {f m : ℝ} (pf : 0 ≤ f) (hm : 0 < m) :
    tagEntropy f 0 m = entropy f m + tagBase * f := by
  rw [tag_formula le_rfl pf hm]
  rcases pf.eq_or_lt with e|p
  · simp [← e]
  rw [show tagP f 0 = 1/3 by
    unfold tagP tagU
    simp only [p.ne',↓reduceIte]
    field_simp; ring, mul_comm f]
  rfl

/-- The cost relative to an endpoint is controlled simultaneously by the
selected and unselected densities. -/
theorem tag_deficit {f g m : ℝ} (pg : 0 ≤ g) (le : g ≤ f) (hm : 0 < m) :
    0 ≤ entropy f m + tagBase * f - tagEntropy f g m ∧
    entropy f m + tagBase * f - tagEntropy f g m ≤ tagRate * g ∧
    entropy f m + tagBase * f - tagEntropy f g m ≤ tagRate * (f-g) := by
  obtain ⟨a,b⟩ := tag_fraction pg le
  have p := pg.trans le
  rw [tag_formula pg le hm]
  have d := binary_deficit a
  have c := congrArg (Real.log 2 * ·) b
  unfold tagU at c
  unfold tagRate
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (binary_bounds a).2 p]
  · linarith [mul_le_mul_of_nonneg_left d.1 p]
  · linarith [mul_le_mul_of_nonneg_left d.2 p]

/-- Removing a label on first exit costs at most the removed density times
log 2 divided by three. -/
theorem tag_reset {f g m : ℝ} (pg : 0 ≤ g) (le : g ≤ f) (hm : 0 < m) :
    |tagEntropy f 0 m - tagEntropy f g m| ≤ tagRate * g := by
  have h := tag_deficit pg le hm
  rw [tag_zero (pg.trans le) hm,abs_of_nonneg h.1]
  exact h.2.1

theorem tag_full {f m : ℝ} (pf : 0 ≤ f) (hm : 0 < m) :
    tagEntropy f f m = entropy f m + tagBase * f := by
  have h := tag_deficit pf le_rfl hm
  linarith [h.1,h.2.2]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
