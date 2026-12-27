/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierBudget
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialControl
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationSlot
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoLaw

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε P A C z L M : ℝ} {v u : ℝ → ℝ} {F : Y → ℝ}

theorem profile (w : Variation.Weight ε v) (e : 0 < ε) (b : ε ≤ 1) (p : 1 ≤ P) :
    ∃ u, Cost ε P u ∧ ∀ r : ℝ, 0 < r → v r = u r * r := by
  rcases w with rfl|rfl
  · exact ⟨_,singular_cost e b (zero_lt_one.trans_le p),
      fun r q => (div_mul_cancel₀ _ q.ne').symm⟩
  exact ⟨_,floor_cost e b (zero_lt_one.trans_le p),fun r q => (inv_mul_cancel₀ q.ne').symm⟩

def Slope (C : ℝ) := ∀ s : ℝ, 0 < s → ∀ t, |deriv (Radial.scaled s) t| ≤ C/s

theorem middle (h : 0 < η) (p : 1 ≤ P) (k : 1/η ≤ z)
    (c : 0 ≤ C) (a : Slope C) {x y : Y} (m : 4*η < ‖x.2‖) (l : ‖x.2‖ < P)
    (b : ‖y‖ ≤ A) :
    |fderiv ℝ (ringCut z P (2*η)) x y| ≤ C*η*A := by
  have zp := lt_of_lt_of_le (by positivity : 0 < 1/η) k
  have j : ringCut z P (2*η) =ᶠ[𝓝 x] Radial.line z := by
    filter_upwards [near (zero_lt_one.trans_le p) l, far (by positivity : 0 < 2*η)
      (show 2*(2*η) < ‖x.2‖ by linarith)] with u hu gu
    simp [ringCut,hu,gu]
  rw [j.fderiv_eq]
  refine (line_slope zp c (a _ zp) _ _).trans (mul_le_mul ?_ b (norm_nonneg _) (by positivity))
  rw [div_le_iff₀ zp,mul_assoc]
  exact le_mul_of_one_le_right c (by linarith [(div_le_iff₀ h).mp k])

theorem jump (f : Variation.Slot L M F) (h : 0 < η) (x : Y × Y) :
    |increment η F x| ≤ (M+M)/η := by
  rw [increment,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (f.bound _) (f.bound _))) h.le

theorem jump_zero (f : Variation.Slot L M F) (h : η < 1) (l : L + 1 ≤ P)
    {x : Y × Y} (q : ‖x.2-x.1‖ ≤ η) (j : P ≤ ‖x.1.2‖) :
    increment η F x = 0 := by
  have a := (norm_snd_le (x.2-x.1)).trans q
  change ‖x.2.2-x.1.2‖ ≤ η at a
  rw [norm_sub_rev] at a
  rw [increment,f.off _ (by linarith [norm_sub_norm_le x.1.2 x.2.2]),
    f.off _ (by linarith),sub_zero,zero_div]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
