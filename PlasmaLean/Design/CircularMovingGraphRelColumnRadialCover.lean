/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDrift
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral
public import PlasmaLean.Design.CircularMovingGraphRelColumnRadialCost

/-! # Momentum majorants for the weighted transport cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Radial
open Change.Harmonic
open AngleTest

variable {ε Z P h A C : ℝ} {u : ℝ → ℝ}

def cover (P h : ℝ) (u : ℝ → ℝ) (x : Space) :=
  portion P u x + h⁻¹ * portion h u x

theorem portion_pos (d : Cost ε P u) (s : ℝ) (x : Space) :
    0 ≤ portion s u x :=
  indicator_nonneg (fun y _ => d.pos _ (norm_nonneg y)) _

theorem cover_left (d : Cost ε P u) (l : 0 < h) (x : Space) :
    portion P u x ≤ cover P h u x :=
  le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr l.le) (portion_pos d h x))

theorem cover_pos (d : Cost ε P u) (l : 0 < h) (x : Space) :
    0 ≤ cover P h u x := (portion_pos d P x).trans (cover_left d l x)

theorem cover_mass (d : Cost ε P u) (pe : 0 < ε) (le : ε ≤ 1) (l : 0 < h) (a : h ≤ ε^2) :
    Integrable (cover P h u) ∧ (∫ x, cover P h u x) ≤
      (outer P + surface * (9/2)) * (1 + log (1/ε)) := by
  have i := (d.fin h).const_mul h⁻¹
  refine ⟨(d.fin _).add i,?_⟩
  unfold cover
  rw [integral_add (d.fin _) i,integral_const_mul,add_mul]
  have g := log_nonneg ((one_le_div pe).mpr le)
  exact add_le_add d.total ((small d pe l a).trans (le_mul_of_one_le_right
    (mul_nonneg surface_nonneg (by norm_num)) (by linarith)))

theorem value_cover (d : Cost ε P u) (p : 1 ≤ P) (l : 0 < h) (Z : ℝ) (y : Y) :
    ringCut Z P h y * u ‖y.2‖ ≤ cover P h u y.2 := by
  have pp := zero_lt_one.trans_le p
  by_cases k : 2*P < ‖y.2‖
  · simpa [ringCut,(far pp k).eq_of_nhds] using cover_pos d l y.2
  apply le_trans _ (cover_left d l _)
  have j : y.2 ∈ ball (0:Space) (3*P) := by
    rw [mem_ball,dist_zero_right]
    linarith
  rw [portion,indicator_of_mem j]
  exact mul_le_of_le_one_left (d.pos _ (norm_nonneg _)) (unit_bound _ _ _ _).2

theorem slope_cover (d : Cost ε P u) (z : 1 ≤ Z) (p : 1 ≤ P) (l : 0 < h)
    (c : 0 ≤ C) (a : ∀ s : ℝ, 0 < s → ∀ t, |deriv (scaled s) t| ≤ C/s)
    (q : 0 ≤ A) (y v : Y) (k : ‖v‖ ≤ A) :
    |fderiv ℝ (ringCut Z P h) y v| * u ‖y.2‖ ≤ 2*C*A * cover P h u y.2 := by
  have pp := zero_lt_one.trans_le p
  by_cases j : 2*P < ‖y.2‖
  · have w : ringCut Z P h =ᶠ[𝓝 y] fun _ => 0 :=
      (far pp j).mono fun x hx => by simp [ringCut,hx]
    rw [w.fderiv_eq]
    simpa using mul_nonneg (show 0 ≤ 2*C*A by positivity) (cover_pos d l y.2)
  have m : y.2 ∈ ball (0:Space) (3*P) := by
    rw [mem_ball,dist_zero_right]
    linarith
  have t := d.pos _ (norm_nonneg y.2)
  apply (mul_le_mul_of_nonneg_right (slope z p l c a y v) t).trans
  unfold cover
  rw [add_mul,mul_add,add_comm,portion,indicator_of_mem m]
  apply add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left k (by positivity)) t)
  by_cases i : 2*h < ‖y.2‖
  · rw [(far l i).fderiv_eq]
    simpa using mul_nonneg (show 0 ≤ 2*C*A by positivity)
      (mul_nonneg (inv_nonneg.mpr l.le) (portion_pos d h y.2))
  have w : y.2 ∈ ball (0:Space) (3*h) := by
    rw [mem_ball,dist_zero_right]
    linarith
  rw [portion,indicator_of_mem w]
  apply (mul_le_mul_of_nonneg_right (radial_slope l c (a _ l) y v) t).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ t
  apply (mul_le_mul_of_nonneg_left k (show 0 ≤ C/h by positivity)).trans
  rw [div_eq_mul_inv]
  linarith only [show 0 ≤ C*h⁻¹*A by positivity]

end Radial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
