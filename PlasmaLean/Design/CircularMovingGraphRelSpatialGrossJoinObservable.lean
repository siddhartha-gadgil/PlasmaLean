/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinTheorem

/-! # Preservation of all nonnegative measurable segment tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

/-- On integrating over completed paths, summing a test over its
segments is the same as integrating against the original law. -/
theorem Joined.observe (j : Joined μ s e α β P) {f : Y → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ h, ∑ n ∈ Finset.range (length h), f (entry h n) ∂P) = ∫⁻ y, f y ∂μ := by
  let g (n : ℕ) := (available Z Y n).indicator
    (fun h : Trail Z Y => f (entry h n))
  have b (n : ℕ) : Measurable (g n) :=
    (m.comp (entry_meas n)).indicator (available_meas n)
  have u (h : Trail Z Y) : ∑' n, g n h = ∑ n ∈ Finset.range (length h), f (entry h n) := by
    rw [tsum_eq_sum (s:=Finset.range (length h)) (fun n hn =>
      indicator_of_notMem (show h ∉ available Z Y n from fun k =>
        hn (Finset.mem_range.mpr k)) _)]
    exact Finset.sum_congr rfl fun n hn => indicator_of_mem
      (show h ∈ available Z Y n from Finset.mem_range.mp hn) _
  simp_rw [← u]
  rw [lintegral_tsum (fun n => (b n).aemeasurable),
    ← j.intensity,visits,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [slot,lintegral_map m (entry_meas n)]
  exact lintegral_indicator (available_meas n) _

theorem Joined.expected_count (j : Joined μ s e α β P) :
    (∫⁻ h, (length h : ℝ≥0∞) ∂P) = μ univ := by
  simpa using j.observe (measurable_const (a:=(1:ℝ≥0∞)))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
