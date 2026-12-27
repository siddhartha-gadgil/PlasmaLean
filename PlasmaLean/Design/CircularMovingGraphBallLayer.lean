/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVariationTime
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Surface-area layer estimate on three-dimensional observation balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Real Metric
open scoped ENNReal

private theorem ball_layer_sub (x : Space) {R t : ℝ} (hr : 0 ≤ R) :
    {y | y ∈ ball x R ∧ infDist y (ball x R)ᶜ ≤ t} ⊆ ball x R \ ball x (max 0 (R-t)) := by
  have ne : (ball x R)ᶜ.Nonempty := by
    obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := x)).mpr hr
    exact ⟨z,fun h => (mem_ball.mp h).ne (mem_sphere.mp hz)⟩
  intro y hy
  refine ⟨hy.1,?_⟩
  have low : R - dist y x ≤ infDist y (ball x R)ᶜ := by
    apply (le_infDist ne).mpr
    intro z hz
    have h : R ≤ dist z x := not_lt.mp (show z ∉ ball x R from hz)
    linarith [dist_triangle z y x,dist_comm z y]
  exact fun h => not_lt_of_ge (max_le dist_nonneg
    (by linarith [hy.2] : R-t ≤ dist y x)) (mem_ball.mp h)

/-- The inner layer of any thickness has volume at most the boundary area
times its thickness. This also covers empty balls and layers thicker than R. -/
theorem ball_layer (x : Space) (R : ℝ) : LinearLayer (ball x R) (4*π*R^2) := by
  intro t ht
  by_cases hr : 0 ≤ R
  · let r := max 0 (R-t)
    have pr : 0 ≤ r := le_max_left _ _
    have sr : r ≤ R := max_le hr (sub_le_self _ ht)
    have diff : R-r ≤ t := by linarith [show R-t ≤ r from le_max_right _ _]
    have cub : R^3-r^3 ≤ t*(3*R^2) := by
      calc
        _ = (R-r)*(R^2 + R*r + r^2) := by ring
        _ ≤ t*(R^2 + R*R + R^2) := by gcongr
        _ = _ := by ring
    refine (measure_mono (ball_layer_sub x hr)).trans ?_
    rw [measure_sdiff (ball_subset_ball sr) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,EuclideanSpace.volume_ball_fin_three,
      EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_pow pr,← ENNReal.ofReal_mul (by positivity : 0 ≤ R^3),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ r^3),
      ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ r^3 * (π*4/3))]
    apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_right cub pi_pos.le]
  · simp [ball_eq_empty.mpr (le_of_not_ge hr)]

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
