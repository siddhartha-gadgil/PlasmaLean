/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinAdvance

/-! # Summation over all unfinished histories -/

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

def round (y₀ : Y) (e : Y → Z) (K : Kernel Z (Y × Bool))
    (α : Measure Z) : ℕ → Measure (Trail Z Y)
  | 0 => α.map (seed y₀)
  | n+1 => advance e K (round y₀ e K α n)

def pool (y₀ : Y) (e : Y → Z) (K : Kernel Z (Y × Bool)) (α : Measure Z) :=
  Measure.sum (round y₀ e K α)

variable [IsMarkovKernel K] [IsFiniteMeasure α]

instance finite_round (n : ℕ) : IsFiniteMeasure (round y₀ e K α n) := by
  induction n with
  | zero => rw [round]; infer_instance
  | succ n ih => rw [round]; infer_instance

theorem round_current (m : Measurable e) (n : ℕ) :
    (round y₀ e K α n).fst = generation e K α n := by
  induction n with
  | zero =>
    rw [round,generation,Measure.fst,Measure.map_map measurable_fst (seed_meas y₀)]
    exact Measure.map_id
  | succ n ih => rw [round,generation,advance_current m,ih]

theorem pool_unfold (m : Measurable e) :
    pool y₀ e K α = α.map (seed y₀) + advance e K (pool y₀ e K α) := by
  rw [pool,advance_sum m]
  exact measure_tail _

variable [IsFiniteMeasure χ]

theorem Stage.pool_current (a : Stage μ s e α β χ K) (y₀ : Y)
    {T : Z → ℝ} (t : Measurable T) (l : ∀ᵐ y ∂μ, T (s y) < T (e y)) :
    (pool y₀ e K α).fst = α + χ := by
  rw [pool,Measure.fst_sum]
  simp only [round_current a.finish]
  exact a.exhaust t l

theorem Stage.pool_finite (a : Stage μ s e α β χ K) (y₀ : Y)
    {T : Z → ℝ} (t : Measurable T) (l : ∀ᵐ y ∂μ, T (s y) < T (e y)) :
    IsFiniteMeasure (pool y₀ e K α) := by
  constructor
  rw [← Measure.fst_univ,a.pool_current y₀ t l]
  exact measure_lt_top _ _

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
