/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationDirection

/-! # Removing the momentum weight on active increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}

/-- Uniform reciprocal lower bound for both weights on the enlarged ball. -/
def loss (L : ℝ) := 1 + (outer L)^2

theorem loss_pos (L : ℝ) : 0 < loss L := by unfold loss; positivity

theorem Weight.lower (h : Weight ε v) (p : 0 < ε) (l : ε ≤ 1) {r : ℝ}
    (a : 0 ≤ r) (b : r ≤ outer L) : 1 ≤ loss L * v r := by
  rcases h with rfl|rfl
  · rw [w,Compensated.w,← div_eq_mul_inv,one_le_div (by positivity)]
    exact add_le_add (by nlinarith) (pow_le_pow_left₀ a b _)
  rw [loss,mul_one]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem one_weight (ε : ℝ) : Weight ε (fun _ => 1) := Or.inr rfl

namespace Slot

theorem increment_unweighted (f : Slot L M F) (h : Weight ε v)
    (p : 0 < ε) (l : ε ≤ 1) {s : Y} (d : ‖s‖ ≤ 1) (y : Y) :
    beta y.1 * |F (y+s)-F y| ≤ loss L * (base v y * |F (y+s)-F y|) := by
  rcases le_or_gt ‖y.2‖ (outer L) with a|a
  · calc
      _ = beta y.1 * 1 * |F (y+s)-F y| := by rw [mul_one]
      _ ≤ beta y.1 * (loss L * v ‖y.2‖) * |F (y+s)-F y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (h.lower p l (norm_nonneg _) a) (beta_pos _).le) (abs_nonneg _)
      _ = _ := by unfold base; ring
  unfold outer at a
  have n : ‖s.2‖ ≤ 1 := (norm_snd_le _).trans d
  have b : ‖y.2‖ ≤ ‖(y+s).2‖ + ‖s.2‖ := by
    simpa only [Prod.snd_add,add_sub_cancel_right] using norm_sub_le (y.2+s.2) s.2
  rw [f.off y (by linarith [le_abs_self L]),f.off (y+s) (by linarith [le_abs_self L]),
    sub_zero,abs_zero,mul_zero,mul_zero,mul_zero]

theorem unweighted_integrable (f : Slot L M F) {s : Y} (d : ‖s‖ ≤ 1) :
    Integrable (fun y : Y => beta y.1 * |F (y+s)-F y|) := by
  simpa only [base,mul_one] using (f.shift_int (one_weight 1) one_pos d).1

variable (f : Slot L M F) (h : Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
include f h p q l

theorem unweighted {s : Y} (d : ‖s‖ ≤ η) :
    (∫ y : Y, beta y.1 * |F (y+s)-F y|) ≤ loss L * (slope * η * A η v F) := by
  have g := d.trans (q.trans l)
  have c := ((f.shift_int h (p.trans_le q) g).1).const_mul (loss L)
  apply le_trans (integral_mono (f.unweighted_integrable g) c
    (f.increment_unweighted h (p.trans_le q) l g))
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (f.directional h p q l d) (loss_pos _).le

/-- The normal shift is measured in the cell's unweighted momentum norm. -/
theorem spatial {s : ℝ} (d : |s| ≤ η) :
    (∫ z, beta z * ∫ u : Space, |F (z+s,u)-F (z,u)|) ≤
      loss L * (slope * η * A η v F) := by
  have a : ‖(s,(0:Space))‖ ≤ η := by
    rw [Prod.norm_def,Real.norm_eq_abs,norm_zero]
    exact max_le d p.le
  have c := f.unweighted_integrable (a.trans (q.trans l))
  have b := f.unweighted h p q l a
  rw [Measure.volume_eq_prod,integral_prod _ c] at b
  simpa only [Prod.mk_add_mk,add_zero,integral_const_mul] using b

/-- A pure momentum translation in the same unweighted norm. -/
theorem momentum {s : Space} (d : ‖s‖ ≤ η) :
    (∫ z, beta z * ∫ u : Space, |F (z,u+s)-F (z,u)|) ≤
      loss L * (slope * η * A η v F) := by
  have a : ‖((0:ℝ),s)‖ ≤ η := by
    rw [Prod.norm_def,norm_zero]
    exact max_le p.le d
  have c := f.unweighted_integrable (a.trans (q.trans l))
  have b := f.unweighted h p q l a
  rw [Measure.volume_eq_prod,integral_prod _ c] at b
  simpa only [Prod.mk_add_mk,add_zero,integral_const_mul] using b

end Slot

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
