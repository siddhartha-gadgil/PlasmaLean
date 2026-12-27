/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionEquation

/-! # Smooth radial extension of an annular scattering rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {b : ℝ}

def softRadius (b : ℝ) (p : Space) :=
  √(‖p‖^2 + smoothTransition (1-‖p‖^2/b^2))

def softRate (α b : ℝ) (p : Space) := α / softRadius b p ^ 3

theorem softRate_eq (α : ℝ) (hb : 0 < b) {p : Space} (h : b ≤ ‖p‖) :
    softRate α b p = α / ‖p‖^3 := by
  have s : 1 - ‖p‖^2/b^2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (by positivity : 0 < b^2)).mpr
      (by simpa using pow_le_pow_left₀ hb.le h 2))
  rw [softRate,softRadius,smoothTransition.zero_of_nonpos s,add_zero,sqrt_sq (norm_nonneg _)]

theorem softRate_radial (α b : ℝ) (p q : Space) (h : ‖p‖ = ‖q‖) :
    softRate α b p = softRate α b q := by
  simp only [softRate,softRadius,h]

theorem softRate_smooth (α b : ℝ) : ContDiff ℝ ∞ (softRate α b) := by
  have a (p : Space) : 0 < ‖p‖^2 + smoothTransition (1-‖p‖^2/b^2) := by
    by_cases h : p = 0
    · simp [h]
    exact add_pos_of_pos_of_nonneg (by positivity) (smoothTransition.nonneg _)
  have d : ContDiff ℝ ∞ (fun p : Space => ‖p‖^2) := contDiff_id.norm_sq ℝ
  have k : ContDiff ℝ ∞ (softRadius b) :=
    (d.add ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).comp
      (contDiff_const.sub (d.div_const _)))).sqrt (fun p => (a p).ne')
  exact contDiff_const.div (k.pow 3) (fun p => pow_ne_zero _ (Real.sqrt_pos.mpr (a p)).ne')

theorem softRate_bound (α : ℝ) (hb : 0 < b) : Line.Bounded (softRate α b) := by
  have c := (softRate_smooth α b).continuous
  obtain ⟨U,u⟩ := (isCompact_closedBall (0:Space) b).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨V,v⟩ := (cube_restriction α hb).2
  refine ⟨c.measurable,max U V,fun p => ?_⟩
  rcases le_total b ‖p‖ with l|l
  · rw [softRate_eq α hb l]
    exact le_max_of_le_right (by simpa [max_eq_right l] using v p)
  exact le_max_of_le_left (u p (mem_closedBall_zero_iff.mpr l))

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
