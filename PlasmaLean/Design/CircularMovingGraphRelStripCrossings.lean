/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripChange

/-! # The spatially uniform source creates no net boundary transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


open Bath Aperture

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L C h t : ℝ} {D : Set Space} (r : Regime m S R L)
include r

theorem fluence_close (ht : t ∈ Icc (0:ℝ) 10) (v z : Space) :
    |m.fluence (S 0) 0 t z v - (∫ s in (0:ℝ)..t, S s)| ≤ R*t := by
  have ci : Continuous (fun s => m.intensity (S 0) s z v) :=
    m.continuous_intensity _ continuous_const continuous_const continuous_id
  obtain ⟨g,d⟩ := r.speed
  have cs : ContinuousOn S (Icc (0:ℝ) t) :=
    fun u h => (d u ⟨h.1,h.2.trans ht.2⟩).1.continuousAt.continuousWithinAt
  rw [Medium.fluence,← intervalIntegral.integral_sub (ci.intervalIntegrable _ _)
      (cs.intervalIntegrable_of_Icc ht.1),← Real.norm_eq_abs]
  have k (s : ℝ) (h : s ∈ uIoc (0:ℝ) t) :
      ‖m.intensity (S 0) s z v-S s‖ ≤ R := by
    rw [uIoc_of_le ht.1] at h
    rw [Real.norm_eq_abs]
    exact (r.intensity_bound ⟨h.1.le,h.2.trans ht.2⟩ z v).2
  exact (intervalIntegral.norm_integral_le_of_norm_le_const k).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht.1])

theorem strip_crossing (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (ht : t ∈ Icc (0:ℝ) 10) (ph : 0 < h) (hs : 2*SI.light*h ≤ 1) (n : Direction) :
    |m.crossing D (S 0) 0 t h n| ≤ 4*R*t*C*SI.light*h := by
  have a : ‖h • velocity n‖ < 2*SI.light*h := by
    rw [norm_smul,velocity_norm,Real.norm_of_nonneg ph.le]
    linarith only [mul_pos light_pos ph]
  have c : Continuous (fun z => m.fluence (S 0) 0 t z (velocity n)) :=
    m.continuous_fluence _ _ _ continuous_id continuous_const
  rw [m.crossing_eq reg.op.measurableSet reg.bd]
  simp only [Medium.shifted,zero_smul,add_zero]
  exact (small_change reg pc k ⟨(norm_nonneg _).trans_lt a,hs⟩ a c
    (mul_nonneg r.radius ht.1) (r.fluence_close ht (velocity n))).trans_eq (by ring)

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
