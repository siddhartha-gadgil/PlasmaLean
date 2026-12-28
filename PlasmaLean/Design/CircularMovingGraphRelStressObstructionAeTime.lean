/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # A time averaging lemma for shrinking spatial tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

/-- If a bounded signal has nonpositive integral on every window then
the derivative of its antitone primitive recovers its sign a.e. -/
theorem ae_nonpos {f : ℝ → ℝ} (i : IntervalIntegrable f volume 0 10)
    (e : ∀ a ∈ Icc (0:ℝ) 10, ∀ b ∈ Icc (0:ℝ) 10, a < b →
      (∫ t in a..b, f t) ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), f t ≤ 0 := by
  have h {u v : ℝ} (a : u ∈ Icc (0:ℝ) 10) (b : v ∈ Icc (0:ℝ) 10) :
      IntervalIntegrable f volume u v := by
    apply i.mono_set
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact uIcc_subset_Icc a b
  have n : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have k : AntitoneOn (fun x => ∫ t in (0:ℝ)..x, f t) (Icc (0:ℝ) 10) := by
    intro a ha b hb ab
    rcases ab.eq_or_lt with rfl|lt
    · exact le_rfl
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (h n ha) (h ha hb)]
    exact add_le_of_nonpos_right (e a ha b hb lt)
  have d := i.ae_hasDerivAt_integral
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)] at d
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae d,ae_restrict_mem measurableSet_Ioo] with t ht a
  have u := ht (Ioo_subset_Icc_self a) _ n
  have q := k.derivWithin_nonpos (x:=t)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds a.1 a.2),u.deriv] at q
  exact q

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
