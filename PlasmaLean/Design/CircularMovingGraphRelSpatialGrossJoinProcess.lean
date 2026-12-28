/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRounds

/-! # The finite measure on attempted extensions -/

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

structure Process (μ : Measure Y) (s e : Y → Z) (α β χ : Measure Z)
    (y₀ : Y) (K : Kernel Z (Y × Bool)) (P : Measure (Trail Z Y)) : Prop
    extends Stage μ s e α β χ K where
  finite : IsFiniteMeasure P
  current : P.fst = α+χ
  generated : P = pool y₀ e K α

theorem process [Nonempty Y] [StandardBorelSpace Y] [MeasurableEq Z]
    [IsFiniteMeasure μ] (a : Measurable s) (b : Measurable e)
    (l : μ.map s = α + χ) (r : μ.map e = β + χ)
    {T : Z → ℝ} (t : Measurable T) (k : ∀ᵐ y ∂μ, T (s y) < T (e y)) (u : Y) :
    ∃ (K : Kernel Z (Y × Bool)) (P : Measure (Trail Z Y)),
      IsMarkovKernel K ∧ Process μ s e α β χ u K P := by
  obtain ⟨K,w,q⟩ := stage a b l r
  have : IsFiniteMeasure (α+χ) := l ▸ inferInstance
  have : IsFiniteMeasure α := isFiniteMeasure_of_le (α+χ) (left_le _ _)
  have : IsFiniteMeasure χ := isFiniteMeasure_of_le (α+χ) (right_le _ _)
  exact ⟨K,_,w,q,q.pool_finite u t k,q.pool_current u t k,rfl⟩

theorem Process.initial_finite (p : Process μ s e α β χ y₀ K P) : IsFiniteMeasure α := by
  let := p.finite
  exact isFiniteMeasure_of_le P.fst ((left_le α χ).trans_eq p.current.symm)

variable [IsMarkovKernel K]

theorem Process.unfold (p : Process μ s e α β χ y₀ K P) :
    P = α.map (seed y₀) + advance e K P := by
  let := p.initial_finite
  rw [p.generated]
  exact pool_unfold p.finish

theorem Process.balance (p : Process μ s e α β χ y₀ K P) :
    P + done e K P = α.map (seed y₀) + (draw K P).map (extend e) := by
  rw [← extend_split p.finish,← add_assoc,← p.unfold]

theorem Process.last (p : Process μ s e α β χ y₀ K P) :
    (done e K P).fst = β := by
  let := p.finite
  rw [done_current p.finish,p.current,p.ends]

theorem Process.uses (p : Process μ s e α β χ y₀ K P) : (draw K P).snd.fst = μ := by
  let := p.finite
  rw [draw_segment,p.current,p.projects]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
