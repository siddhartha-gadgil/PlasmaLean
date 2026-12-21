/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.TrappedBirthBand
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Positive local coverage for a finite reference population -/

public section
namespace PlasmaLean.Circular
open Set Filter Topology MeasureTheory Contract Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [ν.IsOpenPosMeasure] {s U : Set X} {x : X}

/-- A ball of controlled launches gives a coverage fraction from its mass
and any upper bound on the reference mass. -/
theorem ball_coverage {r M : ℝ} (hs : MeasurableSet s) (fin : ν s ≠ ⊤)
    (hr : 0 < r) (sub : ball x r ⊆ s) (bound : ν.real s ≤ M) :
    BirthCoverage ν s (ball x r) (ν.real (ball x r) / M) := by
  have h := measureReal_mono sub fin
  have hp : 0 < ν.real (ball x r) :=
    ENNReal.toReal_pos (isOpen_ball.measure_ne_zero ν ⟨x,mem_ball_self hr⟩)
      (measure_ne_top_of_subset sub fin)
  have sp := hp.trans_le h
  have mp := sp.trans_le bound
  have pos := div_pos hp mp
  refine ⟨hs,isOpen_ball.measurableSet,sub,fin,sp,pos,(div_le_one mp).mpr (h.trans bound),?_⟩
  exact (mul_le_mul_of_nonneg_left bound pos.le).trans_eq (div_mul_cancel₀ _ mp.ne')

theorem local_coverage_bound {M : ℝ} (hs : MeasurableSet s) (fin : ν s ≠ ⊤)
    (hx : x ∈ interior s) (hU : U ∈ 𝓝 x) (bound : ν.real s ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧
      BirthCoverage ν s (ball x r) (ν.real (ball x r) / M) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem (mem_interior_iff_mem_nhds.mp hx) hU)
  exact ⟨r,hr,h.trans inter_subset_right,ball_coverage hs fin hr (h.trans inter_subset_left) bound⟩

theorem local_coverage (hs : MeasurableSet s) (fin : ν s ≠ ⊤)
    (hx : x ∈ interior s) (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ f : ℝ, BirthCoverage ν s V f := by
  obtain ⟨r,hr,h,c⟩ := local_coverage_bound hs fin hx hU le_rfl
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,h,_,c⟩

end PlasmaLean.Circular
