/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinLinear

/-! # The residual of the renewal equation is stationary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable [IsMarkovKernel K]

def generation (e : Y → Z) (K : Kernel Z (Y × Bool)) (α : Measure Z) : ℕ → Measure Z
  | 0 => α
  | n+1 => step e K (generation e K α n)

instance finite_generation [IsFiniteMeasure α] (n : ℕ) :
    IsFiniteMeasure (generation e K α n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFiniteMeasure α)
  | succ n ih => rw [generation]; infer_instance

variable [IsFiniteMeasure α] [IsFiniteMeasure χ]

theorem Stage.balance (a : Stage μ s e α β χ K) (n : ℕ) :
    generation e K α n + generation e K (α+χ) (n+1) = generation e K (α+χ) n := by
  induction n with
  | zero => exact congrArg (α+·) a.returns
  | succ n ih =>
    change step e K (generation e K α n) + step e K (generation e K (α+χ) (n+1)) =
      step e K (generation e K (α+χ) n)
    rw [← step_add a.finish,ih]

theorem Stage.partial (a : Stage μ s e α β χ K) (n : ℕ) :
    (∑ j ∈ Finset.range n, generation e K α j) + generation e K (α+χ) n = α+χ := by
  induction n with
  | zero => simp [generation]
  | succ n ih => rw [Finset.sum_range_succ,add_assoc,a.balance,ih]

theorem Stage.total_le (a : Stage μ s e α β χ K) :
    Measure.sum (generation e K α) ≤ α+χ := by
  apply Measure.le_iff.mpr
  intro U h
  rw [Measure.sum_apply _ h,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have p := left_le _ (generation e K (α+χ) n) |>.trans_eq (a.partial n)
  rw [← sum_apply]
  exact p U

theorem Stage.stationary (a : Stage μ s e α β χ K) :
    step e K (α+χ - Measure.sum (generation e K α)) = α+χ - Measure.sum (generation e K α) := by
  let ω := Measure.sum (generation e K α)
  have : IsFiniteMeasure ω := isFiniteMeasure_of_le (α+χ) a.total_le
  have r : α + step e K ω = ω := by
    rw [show ω = Measure.sum _ from rfl,step_sum a.finish]
    exact (measure_tail (generation e K α)).symm
  apply (Measure.add_left_inj ω _ _).mp
  change step e K (α+χ-ω) + ω = α+χ-ω + ω
  have q : α+χ-ω + ω = α+χ := Measure.sub_add_cancel_of_le a.total_le
  calc
    _ = α + (step e K (α+χ-ω) + step e K ω) := by rw [add_left_comm,r]
    _ = α+χ := by rw [← step_add a.finish,q,a.returns]
    _ = _ := q.symm

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
