/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCausal

/-! # A finite conditional kernel for occupied states indexed by the input law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

open ProbabilityTheory
open scoped ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A B M : Measure X} {P Q : Measure (X × X)}

/-- A measure dominated by a constant multiple of another has a Borel
density bounded everywhere by the same constant. -/
theorem bounded_density [IsFiniteMeasure A] [IsFiniteMeasure B]
    {c : ℝ≥0∞} (u : c ≠ ⊤) (h : B ≤ c • A) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ c) ∧ A.withDensity f = B := by
  have : IsFiniteMeasure (c • A) :=
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top u.lt_top (measure_lt_top A _)⟩
  let k : X → ℝ≥0∞ := fun x => min (B.rnDeriv (c • A) x) 1
  have b : Measurable k := (Measure.measurable_rnDeriv _ _).min measurable_const
  have j : k =ᵐ[c • A] B.rnDeriv (c • A) :=
    (Measure.rnDeriv_le_one_of_le h).mono fun x a => min_eq_left a
  refine ⟨c • k,measurable_const.mul b,fun x => ?_,?_⟩
  · change c * min _ 1 ≤ c
    exact mul_le_of_le_one_right zero_le (min_le_right _ _)
  rw [withDensity_smul c b,← withDensity_smul_measure,withDensity_congr_ae j]
  exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)

/-- Conditional occupancy can be expressed as a finite kernel against the
input law even when some inputs have zero expected duration. -/
theorem disintegrate [Nonempty Y] [StandardBorelSpace Y] [IsFiniteMeasure A]
    {N : Measure (X × Y)} [IsFiniteMeasure N] {c : ℝ≥0∞}
    (u : c ≠ ⊤) (h : N.map Prod.fst ≤ c • A) :
    ∃ K : Kernel X Y, IsFiniteKernel K ∧ (∀ x, K x univ ≤ c) ∧ A ⊗ₘ K = N := by
  obtain ⟨f,m,a,b⟩ := bounded_density u h
  let g : X → Y → ℝ≥0∞ := fun x _ => f x
  have j : Measurable (Function.uncurry g) := m.comp measurable_fst
  have k := Kernel.isFiniteKernel_withDensity_of_bounded (f:=g) N.condKernel u
    (fun x _ => a x)
  refine ⟨N.condKernel.withDensity g,k,?_,?_⟩
  · intro x
    rw [Kernel.withDensity_apply _ j]
    change ((N.condKernel x).withDensity (fun _ => f x)) univ ≤ c
    rw [withDensity_const,smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact a x
  rw [Measure.compProd_withDensity j]
  change (A ⊗ₘ N.condKernel).withDensity (fun p => f p.1) = N
  rw [← Measure.withDensity_compProd m,b]
  exact Measure.disintegrate N N.condKernel

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
