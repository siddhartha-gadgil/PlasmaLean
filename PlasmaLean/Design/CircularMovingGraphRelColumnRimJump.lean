/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRimSlope

/-! # Spatial and radial cutoffs in the two-point entropy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption Radial

variable {η ε P A C z L M : ℝ} {v u : ℝ → ℝ} {F : Y → ℝ}

def extra (M P C A : ℝ) := 2*C*A*(4*(M+M)) + C*A*(2*P)*(M+M)

theorem extra_pos (m : 0 ≤ M) (p : 1 ≤ P) (c : 0 ≤ C) (a : 0 ≤ A) :
    0 ≤ extra M P C A := by unfold extra; positivity

theorem shifted (f : Variation.Slot L M F) (h : 0 < η) (s : η < 1)
    (p : 1 ≤ P) (wide : L+1 ≤ P) (k : 1/η ≤ z)
    (c : 0 ≤ C) (a : Slope C) (d : Cost ε P u) {x : Y × Y} (q : ‖x.2-x.1‖ ≤ η)
    (l : ‖x.1.2‖ ≤ 2*P) {y : Y} (b : ‖y‖ ≤ A) :
    (|fderiv ℝ (ringCut z P (2*η)) x.1 y| * u ‖x.1.2‖) *
      (‖x.1.2‖ * |increment η F x|) ≤ extra M P C A * cover P (2*η) u x.1.2 := by
  have m := f.nonneg
  have t := (norm_nonneg _).trans b
  have r : 1 ≤ z := ((one_le_div h).mpr s.le).trans k
  have H : 0 < 2*η := by positivity
  have e := cover_pos d H x.1.2
  have j := d.pos _ (norm_nonneg x.1.2)
  by_cases g : ‖x.1.2‖ ≤ 4*η
  · have i := (mul_le_mul g (jump f h x) (abs_nonneg _) (by positivity : 0 ≤ 4*η)).trans_eq
      (show 4*η*((M+M)/η) = 4*(M+M) by field_simp)
    refine (mul_le_mul (slope_cover d r p H c a t x.1 y b) i (by positivity) (by positivity)).trans ?_
    rw [extra,add_mul (2*C*A*_),mul_right_comm (2*C*A)]
    exact le_add_of_nonneg_right (by positivity)
  by_cases o : P ≤ ‖x.1.2‖
  · rw [jump_zero f s wide q o,abs_zero,mul_zero,mul_zero]
    exact mul_nonneg (extra_pos m p c t) e
  have i : u ‖x.1.2‖ ≤ cover P (2*η) u x.1.2 := by
    have n := cover_left d H x.1.2
    rwa [portion,indicator_of_mem (show x.1.2 ∈ ball (0:Space) (3*P) by
      rw [mem_ball_zero_iff]; linarith)] at n
  refine (mul_le_mul (mul_le_mul (middle h p k c a (lt_of_not_ge g) (lt_of_not_ge o) b) i j
    (by positivity)) (mul_le_mul l (jump f h x) (abs_nonneg _) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  rw [extra,add_mul (2*C*A*_)]
  refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
  field_simp

theorem phi_radial (α : ℝ) (h : 0 < η) (p : 1 ≤ P)
    {x : Y} (a : 2*η ≤ ‖x.2‖) (b : ‖x.2‖ ≤ 2*P) (D : ℝ) :
    ‖x.2‖ * phi (Multiplier.depth α η x) D ≤ ‖x.2‖ * |D| + (2*P+1) := by
  have r : 0 < ‖x.2‖ := lt_of_lt_of_le (by positivity) a
  apply (mul_le_mul_of_nonneg_left (phi_le _ _) r.le).trans
  rw [mul_add]
  apply add_le_add le_rfl
  unfold Multiplier.depth
  split
  · rw [inv_one,abs_one,mul_one]; linarith
  rw [radius_eq h (by linarith),abs_of_nonneg (by positivity),mul_inv_cancel₀ r.ne']
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Rim
