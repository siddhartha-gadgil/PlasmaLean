/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPaired
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointLine
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateScale

/-! # Weighted directional variation on a bounded momentum region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}

/-- Choose the weighted or the constant run at the same scale. -/
def Weight (ε : ℝ) (v : ℝ → ℝ) : Prop :=
  v = w ε ∨ v = fun _ => 1

/-- The normal coordinate runs over the whole line. Only momentum
support is needed for the control of the weighted mass. -/
structure Slot (L M : ℝ) (F : Y → ℝ) : Prop where
  meas : Measurable F
  bound : ∀ y, ‖F y‖ ≤ M
  off : ∀ y, L < ‖y.2‖ → F y = 0

def base (v : ℝ → ℝ) (y : Y) := beta y.1 * v ‖y.2‖

def pair (η : ℝ) (v : ℝ → ℝ) (F K : Y → ℝ) (x : Y × Y) :=
  base v x.1 * K (x.2-x.1) * |increment η F x|

def A (η : ℝ) (v : ℝ → ℝ) (F : Y → ℝ) :=
  ∫ x, pair η v F (rectangle η η) x

def factor := 3 * exp 1

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem Weight.nonneg (h : Weight ε v) (r : ℝ) : 0 ≤ v r := by
  rcases h with rfl|rfl
  · exact Compensated.wp _ _
  exact zero_le_one

theorem Weight.cont (h : Weight ε v) (p : 0 < ε) : Continuous v := by
  rcases h with rfl|rfl
  · exact weight_continuous p
  exact continuous_const

theorem Weight.base_nonneg (h : Weight ε v) (y : Y) : 0 ≤ base v y :=
  mul_nonneg (beta_pos _).le (h.nonneg _)

theorem Weight.base_cont (h : Weight ε v) (p : 0 < ε) : Continuous (base v) :=
  (beta_smooth.continuous.comp continuous_fst).mul ((h.cont p).comp continuous_snd.norm)

theorem Weight.radial (h : Weight ε v) (p : 0 < ε) {r s : ℝ} (j : |r-s| ≤ ε) :
    v r ≤ 3*v s := by
  rcases h with rfl|rfl
  · exact weight_shift p j
  norm_num

theorem Weight.shift (h : Weight ε v) (p : 0 < ε) (l : ε ≤ 1) (x s : Y)
    (d : ‖s‖ ≤ ε) : base v x ≤ factor * base v (x+s) := by
  have b := beta_move x.1 s.1 (show |s.1| ≤ 1 from by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le s).trans (d.trans l))
  have t : |‖x.2‖ - ‖(x+s).2‖| ≤ ε := by
    have m := abs_norm_sub_norm_le x.2 (x.2+s.2)
    rw [show x.2-(x.2+s.2) = -s.2 by abel,norm_neg] at m
    exact m.trans ((norm_snd_le s).trans d)
  refine (mul_le_mul b (h.radial p t) (h.nonneg _) (mul_nonneg (exp_pos _).le
    (beta_pos _).le)).trans_eq ?_
  rw [factor,base,Prod.fst_add]
  ring

theorem Weight.compare (h : Weight ε v) (p : 0 < ε) (l : ε ≤ 1) (x y : Y)
    (d : ‖y-x‖ ≤ ε) : base v x ≤ factor * base v y ∧ base v y ≤ factor * base v x := by
  have a := h.shift p l x (y-x) d
  have b := h.shift p l y (x-y) ((norm_sub_rev _ _).le.trans d)
  simpa only [add_sub_cancel] using And.intro a b

theorem Slot.nonneg (f : Slot L M F) : 0 ≤ M := (norm_nonneg _).trans (f.bound 0)

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
