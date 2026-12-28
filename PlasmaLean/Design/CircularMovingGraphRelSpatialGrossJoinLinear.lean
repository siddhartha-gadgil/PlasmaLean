/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinStage

/-! # Countable additivity and order of the continuation operator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable [IsMarkovKernel K]

theorem measure_tail (a : ℕ → Measure Z) :
    Measure.sum a = a 0 + Measure.sum (fun n => a (n+1)) := by
  ext U h
  rw [add_apply,Measure.sum_apply _ h,Measure.sum_apply _ h]
  exact tsum_eq_zero_add' CompleteLattice.summable

theorem product_mono [SFinite ν] [SFinite σ] (p : ν ≤ σ) : ν ⊗ₘ K ≤ σ ⊗ₘ K := by
  apply Measure.le_iff.mpr
  intro U h
  rw [Measure.compProd_apply h,Measure.compProd_apply h]
  exact lintegral_mono' p le_rfl

theorem step_mono [SFinite ν] [SFinite σ] (b : Measurable e) (p : ν ≤ σ) :
    step e K ν ≤ step e K σ :=
  Measure.map_mono (Measure.fst_mono (Measure.restrict_mono_measure
    (Measure.snd_mono (product_mono p)) _)) b

instance finite_step [IsFiniteMeasure ν] : IsFiniteMeasure (step e K ν) := by
  unfold step
  infer_instance

omit [IsMarkovKernel K] in
theorem step_add [SFinite ν] [SFinite σ] (b : Measurable e) :
    step e K (ν+σ) = step e K ν + step e K σ := by
  rw [step,Measure.compProd_add_left,Measure.snd_add,Measure.restrict_add,
    Measure.fst_add,Measure.map_add _ _ b]
  rfl

omit [IsMarkovKernel K] in
theorem step_sum (b : Measurable e) (a : ℕ → Measure Z) [∀ n, SFinite (a n)] :
    step e K (Measure.sum a) = Measure.sum (fun n => step e K (a n)) := by
  rw [step,Measure.compProd_sum_left,Measure.snd_sum,Measure.restrict_sum _ measurable_more,
    Measure.fst_sum,Measure.map_sum b.aemeasurable]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
