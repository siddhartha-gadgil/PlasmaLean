/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinObservable

/-! # The common excess is exactly the law of internal joins -/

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

/-- Each internal join is counted once at the right endpoint of
its incoming segment. -/
def inside (e : Y → Z) (f : Z → ℝ≥0∞) (h : Trail Z Y) :=
  ∑ n ∈ Finset.range (length h - 1), f (e (entry h n))

theorem inside_meas (b : Measurable e) {f : Z → ℝ≥0∞} (m : Measurable f) :
    Measurable (inside e f) := by
  have u : Measurable (fun p : Trail Z Y × ℕ =>
      ∑ n ∈ Finset.range (p.2 - 1), f (e (entry p.1 n))) :=
    measurable_from_prod_countable_left fun r =>
      Finset.measurable_sum (Finset.range (r-1)) (f:=fun n (h : Trail Z Y) => f (e (entry h n)))
        (fun n _ => m.comp (b.comp (entry_meas n)))
  exact u.comp (measurable_id.prodMk length_meas)

theorem Joined.interior (j : Joined μ s e α β P) (b : Measurable e) (r : μ.map e = β+χ)
    {f : Z → ℝ≥0∞} (m : Measurable f) (q : (∫⁻ z, f z ∂β) ≠ ∞) :
    (∫⁻ h, inside e f h ∂P) = ∫⁻ z, f z ∂χ := by
  apply (ENNReal.add_left_inj q).mp
  have u : (∫⁻ h, f h.1 ∂P) = ∫⁻ z, f z ∂β := by
    rw [← j.ends,Measure.fst,lintegral_map m measurable_fst]
  rw [← u,← lintegral_add_right (inside e f)
    (g:=fun h => f h.1) (m.comp measurable_fst),add_comm (∫⁻ z, f z ∂χ),
    u,← lintegral_add_measure,← r,lintegral_map m b]
  refine Eq.trans ?_ (j.observe (m.comp b))
  apply lintegral_congr_ae
  filter_upwards [j.positive,j.linked] with h hp hl
  have a : length h - 1 + 1 = length h := Nat.sub_add_cancel hp
  have c := hl.2 _ a
  rw [anchor] at c
  rw [inside,c]
  exact (Finset.sum_range_succ (fun n => f (e (entry h n))) (length h - 1)).symm.trans
    (congrArg (fun x => ∑ n ∈ Finset.range x, f (e (entry h n))) a)

theorem Joined.avoid (j : Joined μ s e α β P) (b : Measurable e) (r : μ.map e = β+χ)
    {U : Set Z} (m : MeasurableSet U) (a : χ U = 0) :
    ∀ᵐ h ∂P, ∀ n, n + 1 < length h → e (entry h n) ∉ U := by
  let := j.finite
  have : IsFiniteMeasure β := j.ends ▸ inferInstance
  have q : Measurable (U.indicator (1 : Z → ℝ≥0∞)) := measurable_const.indicator m
  have k := j.interior b r q ((lintegral_indicator_one m).trans_ne (measure_ne_top _ _))
  rw [lintegral_indicator_one m,a] at k
  filter_upwards [(lintegral_eq_zero_iff (inside_meas b q)).mp k] with h hh
  intro n hn hU
  have p := (Finset.sum_eq_zero_iff.mp (show inside e _ h = 0 from hh)) n
    (Finset.mem_range.mpr (Nat.lt_sub_of_add_lt hn))
  simp [hU] at p

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
